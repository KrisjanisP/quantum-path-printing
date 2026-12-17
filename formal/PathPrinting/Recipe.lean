module

public import PathPrinting.OneWrite
public import PathPrinting.Timeout

@[expose] public section
noncomputable section
namespace PathPrinting

abbrev Pricing := (X : Type) → PMF X → ℕ → Prop

/-- Every random request identifies its law and price before the reply.
`reserve` accounts for slack in a reported upper bound. -/
inductive Recipe (P : Pricing) (A : Type) : Type 1 where
  | stop (a : A)
  | reserve (w : ℕ) (next : Recipe P A)
  | ask {X : Type} (p : PMF X) (w : ℕ) (ok : P X p w) (next : X → Recipe P A)

def ticket {X : Type} (p : PMF X) (w : ℕ) : Paid X := p.map (fun x => (x,w))

namespace Recipe
variable {A B X : Type} {P : Pricing}

def law : Recipe P A → Paid A
  | .stop a => Paid.ret a
  | .reserve w t => Paid.seq (PMF.pure ((),w)) fun _ => t.law
  | .ask p w _ t => Paid.seq (ticket p w) fun x => (t x).law

def follow (g : A → Recipe P B) : Recipe P A → Recipe P B
  | .stop a => g a
  | .reserve w t => .reserve w (t.follow g)
  | .ask p w ok t => .ask p w ok (fun x => (t x).follow g)

theorem law_follow (g : A → Recipe P B) (t : Recipe P A) :
    (t.follow g).law = t.law.seq (fun a => (g a).law) := by
  induction t with
  | stop a => simp only [follow,law,Paid.ret_seq]
  | reserve w t ih => simp only [follow,law,ih,Paid.seq_assoc]
  | ask p w ok t ih => simp only [follow,law,ih,Paid.seq_assoc]

theorem bill (a : A) (w : ℕ) :
    (reserve (P := P) w (stop a)).law = PMF.pure (a,w) := by
  simp [law,Paid.seq,Paid.ret,PMF.pure_map]

end Recipe

def Builds (P : Pricing) {A : Type} (p : Paid A) : Prop :=
  ∃ t : Recipe P A, t.law = p

namespace Builds
variable {P : Pricing} {A B X : Type} {p : Paid A} {f : A → Paid B}

theorem ret (P : Pricing) (a : A) : Builds P (Paid.ret a) := ⟨.stop a,rfl⟩

theorem pure (P : Pricing) (a : A) (w : ℕ) : Builds P (PMF.pure (a,w)) :=
  ⟨.reserve w (.stop a),Recipe.bill a w⟩

theorem ask {p : PMF X} {w : ℕ} (ok : P X p w) : Builds P (ticket p w) := by
  refine ⟨.ask p w ok (fun x => .stop x),?_⟩
  exact Paid.seq_ret _

theorem seq (hp : Builds P p) (hf : ∀ a, Builds P (f a)) : Builds P (p.seq f) := by
  obtain ⟨t,rfl⟩ := hp
  unfold Builds at hf
  choose g hg using hf
  exact ⟨t.follow g,by simp only [Recipe.law_follow,hg]⟩

theorem send (hp : Builds P p) (g : A → B) : Builds P (p.send g) := by
  have he : p.send g = p.seq (fun x => Paid.ret (g x)) := by
    rw [← Paid.seq_ret (p.send g),Paid.seq_send]
  rw [he]
  exact hp.seq (fun _ => ret _ _)

end Builds
end PathPrinting
