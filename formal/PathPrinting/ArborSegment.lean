module

public import PathPrinting.ArborNestedStep

@[expose] public section
namespace PathPrinting.Dialogue
variable {Ω Ψ A B C S T : Type} {q : Menu Ω} {r : Menu Ψ}
  {t : Dialogue q A} {P : q.Index → Prop}

theorem bind_join (v : Dialogue q A) (f : A → Dialogue q B) (g : B → Dialogue q C) :
    (v.bind f).bind g = v.bind fun x => (f x).bind g := by
  induction v with
  | stop => rfl
  | ask i k ih => exact congrArg (Dialogue.ask i) (funext ih)

theorem Starts.bind_right (v : Dialogue q A) {f : A → Dialogue q B}
    (h : ∀ x, Starts (f x)) : Starts (v.bind f) := by
  cases v with
  | stop x => exact h x
  | ask => trivial

theorem Starts.bind_left (h : Starts t) (f : A → Dialogue q B) : Starts (t.bind f) := by
  cases t with
  | stop => exact False.elim h
  | ask => trivial

namespace Stepper

variable (p : Stepper q A S) (f : ∀ i, Stepper r (q.Answer i) T) (idle : r.Index)
  (w : ℕ → r.Index) (slack : ∀ i, q.Answer i → ℕ)
  {read : ∀ i, Dialogue r (q.Answer i)}

def replace : Stepper r A (Nested S Unit T) :=
  p.nest f (fun _ _ _ => ()) (fun _ _ => none) idle ()

private theorem chain_replace (read : ∀ i, Dialogue r (q.Answer i)) (t : Dialogue q A) :
    chain read (fun _ _ _ => ()) (fun _ _ => none) t () = t.replaceCalls read := by
  induction t with
  | stop => rfl
  | ask i k ih =>
    rw [chain,replaceCalls]
    exact congrArg (Dialogue.bind (read i)) (funext ih)

variable {p f}

theorem Realizes.replace (h : p.Realizes t) (ht : t.Uses P)
    (hf : ∀ i, P i → (f i).Realizes (read i)) (hp : ∀ i, P i → Starts (read i)) :
    (p.replace f idle).Realizes (t.replaceCalls read) := by
  rw [← chain_replace]
  exact h.nestOn _ _ _ _ ht hf hp

def mark (j : r.Index) (x : B) : Stepper r B Bool :=
  ⟨false,fun b => if b then .halt x else .ask j (fun _ => true)⟩

theorem mark_realizes (j : r.Index) (x : B) :
    (mark (r := r) j x).Realizes (.ask j (fun _ => .stop x)) :=
  .ask (next := fun _ => true) rfl fun _ => .halt rfl

def expand (p : Stepper q A S) (f : ∀ i, Stepper r (q.Answer i) T) :
    Stepper r A (Nested S Unit (T × Option Bool)) :=
  p.replace (fun i => (f i).bind fun x => mark (w (slack i x)) x) (w 0)

theorem Realizes.expand (h : p.Realizes t) (hf : ∀ i, (f i).Realizes (read i)) :
    (expand w slack p f).Realizes
      (t.expand (fun n => .ask (w n) (fun _ => .stop ())) read slack) := by
  let g := fun i => (read i).bind fun x =>
    Dialogue.ask (q := r) (w (slack i x)) (fun _ => .stop x)
  have hg (v : Dialogue q A) :
      v.expand (fun n => .ask (w n) (fun _ => .stop ())) read slack = v.replaceCalls g := by
    induction v with
    | stop => rfl
    | ask i k ih =>
      rw [Dialogue.expand,replaceCalls]
      unfold g
      rw [bind_join]
      exact congrArg (Dialogue.bind (read i)) (funext fun x =>
        congrArg (Dialogue.ask _) (funext fun _ => ih x))
  rw [hg]
  exact h.replace _ (uses_true _) (fun i _ => (hf i).bind fun _ => mark_realizes _ _)
    (fun i _ => Starts.bind_right (read i) fun _ => trivial)

variable (K : ℕ) (price : A → ℕ)

def accrue (s : Fin (K+1)) (i : q.Index) (_ : q.Answer i) : Fin (K+1) :=
  ⟨min (s.val + q.price i) K,Nat.lt_succ_of_le (min_le_right _ _)⟩

def settle (p : Stepper q A S) (f : ∀ i, Stepper r (q.Answer i) T) :
    Stepper r A (Nested S (Fin (K+1)) T) :=
  p.nest f (accrue K) (fun s a => some (w (price a - s.val))) (w 0) 0

theorem Realizes.settle (h : p.Realizes t) (hf : ∀ i, (f i).Realizes (read i))
    (hp : ∀ i, Starts (read i)) (hb : ∀ a, price a ≤ K) :
    (settle w K price p f).Realizes
      (t.settle (fun n => .ask (w n) (fun _ => .stop ())) read price 0) := by
  let pay := fun n => Dialogue.ask (q := r) (w n) (fun _ => .stop ())
  have he (v : Dialogue q A) (s : Fin (K+1)) :
      chain read (accrue K) (fun u x => some (w (price x - u.val))) v s =
        v.settle pay read price s.val := by
    induction v generalizing s with
    | stop => rfl
    | ask i k ih =>
      rw [chain,Dialogue.settle]
      exact congrArg (Dialogue.bind (read i)) (funext fun x =>
        (ih x _).trans (settle_saturates pay read price hb (k x) _))
  exact (he t 0) ▸ h.nest (accrue K) (fun u x => some (w (price x - u.val))) (w 0) 0 hf hp

end Stepper
end PathPrinting.Dialogue
