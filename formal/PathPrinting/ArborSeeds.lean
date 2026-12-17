module

public import PathPrinting.ArborLift

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Scribe

variable {V : Type} [Fintype V] {b : Setup V} {c : V → ℕ} {a : ℕ}

def coin : Op b c a → ℕ
  | .draw => 1
  | _ => 0

def stock : StreamState V a → ℕ
  | none => attempts (Fintype.card V) (a+2)
  | some ⟨_,x⟩ => x.1.val

def left : Turn V a → ℕ
  | some (.inr (_,x)) => stock x
  | _ => 0

/-- Every reply path fits its draw allowance and leaves enough for its result. -/
def Allows {A : Type} : Micro b c a A → ℕ → (A → ℕ) → Prop
  | .stop x,j,g => g x ≤ j
  | .ask i k,j,g => coin i ≤ j ∧ ∀ x, Allows (k x) (j-coin i) g

private def callCoin : Call V a → ℕ
  | .draw => 1
  | _ => 0

private def CallAllows {A : Type} : Script V a A → ℕ → (A → ℕ) → Prop
  | .stop x,j,g => g x ≤ j
  | .ask i k,j,g => callCoin i ≤ j ∧ ∀ x, CallAllows (k x) (j-callCoin i) g

private theorem coin_zero {i : Op b c a} (h : i ≠ .draw) : coin i = 0 := by
  cases i <;> first | exact rfl | exact (h rfl).elim

private theorem callCoin_zero {i : Call V a} (h : i ≠ .draw) : callCoin i = 0 := by
  cases i <;> first | exact rfl | exact (h rfl).elim

private theorem cold_post_allows {A B : Type} {t : Script V a A}
    (h : t.Uses cold) (k : A → B) (j : ℕ) (g : B → ℕ)
    (hk : ∀ x, g (k x) ≤ j) : CallAllows (t.post k) j g := by
  induction t with
  | stop x => exact hk x
  | ask i next ih =>
    have hz := callCoin_zero h.1.2
    change callCoin i ≤ j ∧ ∀ x, CallAllows ((next x).post k) (j-callCoin i) g
    rw [hz,Nat.sub_zero]
    exact ⟨Nat.zero_le _,fun x => ih x (h.2 x)⟩

private theorem post_twice {A B C : Type} (t : Script V a A) (f : A → B) (g : B → C) :
    (t.post f).post g = t.post (fun x => g (f x)) := by
  induction t with
  | stop => rfl
  | ask i next ih => exact congrArg (Dialogue.ask i) (funext ih)

private def deskLeft (i : ScaleSlot (Fintype.card V)) (t : Tick V (Desk V i.val (a+2))) : ℕ :=
  left (some (liftTick (fun y => some ⟨i,y⟩) t) : Turn V a)

private theorem desk_finish (b : Setup V) (i : ScaleSlot (Fintype.card V))
    (j : ℕ) (z : Symbol V (a+2)) (write ok : Bool) :
    deskLeft (a := a) i ((relay b i.val (a+2)).skeleton.finish j z write ok) ≤ j := by
  cases write <;> cases ok <;>
    simp [Retry.finish,Retry.busy,Retry.draw,counter,deskLeft,liftTick,left,stock]

private theorem desk_advance (b : Setup V) (i : ScaleSlot (Fintype.card V))
    (j : ℕ) (z : Symbol V (a+2)) (write : Bool) (n : ℕ)
    (t : Tick V (WorkCell V i.val (a+2))) :
    deskLeft (a := a) i ((relay b i.val (a+2)).skeleton.advance j z write n t) ≤ j := by
  rcases t with ok | ⟨v,s⟩
  · exact desk_finish b i j z write ok
  · simp [Retry.advance,Retry.busy,counter,deskLeft,liftTick,left,stock]

private theorem desk_begin (b : Setup V) (i : ScaleSlot (Fintype.card V))
    (j : ℕ) (z : Symbol V (a+2)) (live : Bool) :
    deskLeft (a := a) i ((relay b i.val (a+2)).skeleton.beginPass j z live) ≤ j := by
  cases live <;> simp [Retry.beginPass,Retry.busy,Retry.draw,counter,deskLeft,liftTick,left,stock]

private theorem program_allows (b : Setup V) (a : ℕ) (x : StreamState V a) :
    CallAllows (program b a x) (stock x) (fun t => left (some t)) := by
  rcases x with _ | ⟨i,⟨j,_ | ⟨z,w,k,s⟩⟩⟩
  · simp [program,ask,Dialogue.request,Dialogue.post,Dialogue.bind,CallAllows,callCoin,
      left,stock,counter]
  · cases hj : j.val with
    | zero =>
      simp [program,Relay.step,hj,Dialogue.post,Dialogue.bind,CallAllows,liftTick,left,stock]
    | succ n =>
      simp only [program,Relay.step,hj,relay,ask,Dialogue.request,Dialogue.post,Dialogue.bind,
        CallAllows,callCoin,stock,Nat.add_sub_cancel,Nat.sub_zero]
      refine ⟨by omega,fun z => ⟨Nat.zero_le _,fun live => ?_⟩⟩
      exact desk_begin b i n z live
  · cases hk : k.val with
    | zero =>
      simp only [program,Relay.step,hk,Dialogue.post,Dialogue.bind,CallAllows,stock]
      exact desk_finish b i j.val z w false
    | succ n =>
      simp only [program,Relay.step,hk,stock]
      have hT : SizeOK V i.val := ⟨Nat.le_of_lt_succ i.isLt,i.dyadic⟩
      have ht := tick_ok b z hT _ _ w s
      erw [post_twice]
      exact cold_post_allows ht _ _ _ (desk_advance b i j.val z w n)

private theorem dry_bind_allows {A B : Type} {t : Micro b c a A} (ht : t.Uses dry)
    {k : A → Micro b c a B} {j : ℕ} {g : B → ℕ} (hk : ∀ x, Allows (k x) j g) :
    Allows (t.bind k) j g := by
  induction t with
  | stop x => exact hk x
  | ask i next ih =>
    have hz := coin_zero ht.1.2
    change coin i ≤ j ∧ ∀ x, Allows ((next x).bind k) (j-coin i) g
    rw [hz,Nat.sub_zero]
    exact ⟨Nat.zero_le _,fun x => ih x (ht.2 x)⟩

private theorem replace_allows {A : Type} (b : Setup V) (c : V → ℕ)
    (t : Script V a A) (ht : t.Uses callOK) (j : ℕ) (g : A → ℕ)
    (h : CallAllows t j g) : Allows (t.replaceCalls (lower b c)) j g := by
  induction t generalizing j with
  | stop x => exact h
  | ask i k ih =>
    rw [Dialogue.replaceCalls]
    by_cases hd : i = .draw
    · subst i
      exact ⟨h.1,fun x => ih x (ht.2 x) _ (h.2 x)⟩
    · apply dry_bind_allows (lower_dry b c i ht.1 hd)
      intro x
      apply ih x (ht.2 x)
      simpa only [callCoin_zero hd,Nat.sub_zero] using h.2 x

private theorem trim_allows {A : Type} {t : Micro b c a A} (j : ℕ) (g : Option A → ℕ)
    (hg : g none = 0) (h : Allows t j (fun x => g (some x))) (m : ℕ) :
    Allows (trim t m) j g := by
  induction t generalizing j m with
  | stop x => exact h
  | ask i k ih =>
    rw [trim]
    split
    · exact ⟨h.1,fun x => ih x _ (h.2 x) _⟩
    · simp [Allows,coin,hg]

theorem schedule_allows (b : Setup V) (c : V → ℕ) (a : ℕ) (x : StreamState V a) (m : ℕ) :
    Allows (schedule b c a x m) (stock x) left := by
  exact trim_allows _ _ rfl
    (replace_allows b c (program b a x) (program_ok b a x) _ _ (program_allows b a x)) m

end PathPrinting.Forest.Arbor
