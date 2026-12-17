module

public import PathPrinting.ContestChoose

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid

theorem firstPass_map {A B : Type} (f : A → B) (n : ℕ)
    (d : Fin n → Option A) :
    firstPass n (fun i => (d i).map f) = (firstPass n d).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : d 0 <;> simp [firstPass, prefer, h, ih]

theorem playNext_map {A B : Type} (f : A → B)
    {cmp : A → A → Paid A} {cmp' : B → B → Paid B}
    (hc : ∀ a b, cmp' (f a) (f b) = (cmp a b).send f)
    (s t : Option A) :
    playNext cmp' (s.map f) (t.map f) =
      (playNext cmp s t).send (Option.map f) := by
  cases s <;> cases t <;> simp [playNext, send_ret, hc, send_send]

theorem playFresh_map {A B : Type} (f : A → B)
    {cmp : A → A → Paid A} {cmp' : B → B → Paid B}
    (hc : ∀ a b, cmp' (f a) (f b) = (cmp a b).send f)
    (p : Paid (Option A)) (n : ℕ) (s : Option A) :
    playFresh cmp' (p.send (Option.map f)) n (s.map f) =
      (playFresh cmp p n s).send (Option.map f) := by
  induction n generalizing s with
  | zero => simp [playFresh, send_ret]
  | succ n ih =>
    simp only [playFresh, seq_send, send_seq]
    congr 1
    funext v
    rw [playNext_map f hc, seq_send]
    congr 1
    funext t
    exact ih t

/-- Keep the payload of the actual winning occurrence. -/
abbrev Badged {V : Type} (D : SimpleGraph V) (I : Type) := Contender D × I

def badgeDuel {V I : Type} [Fintype V] {D : SimpleGraph V}
    (call : Backup D) (a b : Badged D I) : Paid (Badged D I) :=
  (call a.1.1 b.1.1 a.1.1).seq fun s =>
    (call a.1.1 b.1.1 b.1.1).send fun t =>
      match shorter s t with
      | none => a
      | some r => if r.left then a else if r.right then b else a

theorem badgeDuel_map {V I : Type} [Fintype V] {D : SimpleGraph V}
    (call : Backup D) (f : Contender D → I) (a b : Contender D) :
    badgeDuel call (a, f a) (b, f b) =
      (duel call a b).send (fun z => (z, f z)) := by
  rw [duel, send_seq]
  simp only [badgeDuel, send_send]
  congr 1
  funext s
  congr 1
  funext t
  unfold winner
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

end PathPrinting.Electrical
