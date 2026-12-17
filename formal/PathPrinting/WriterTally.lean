module

public import PathPrinting.BallWorkLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Observer

variable {V S : Type} {P : Pricing} (D : Observer P) (t : Scribe.Timed P V S)
  (cost : S → ℕ)

abbrev Census (A : Type) := Paid ((A × ℕ × ℕ) × ℕ × ℕ)

def tally : ℕ → S → ℕ → Census (Option Bool × List V)
  | 0, _, _ => Paid.ret (((some false,[]),0,0),0,0)
  | k+1, x, m => (D.watch (t x m)).bind fun z =>
      match z.1.1 with
      | none => PMF.pure ((((none,[]),z.1.2.1,z.1.2.2),1,cost x),m)
      | some (.inl b) => PMF.pure ((((some b,[]),z.1.2.1,z.1.2.2),1,cost x),z.2)
      | some (.inr (v,y)) =>
        (tally k y (m-z.2)).map (fun w =>
          (((Scribe.keep v w.1.1.1,z.1.2.1+w.1.1.2.1,
              z.1.2.2+w.1.1.2.2),1+w.1.2.1,cost x+w.1.2.2),z.2+w.2))

theorem tally_law (k : ℕ) (x : S) (m : ℕ) :
    (D.tally t cost k x m).send Prod.fst = D.execute t k x m := by
  induction k generalizing x m with
  | zero => simp [tally, execute, Paid.send, Paid.ret, PMF.pure_map]
  | succ k ih =>
    rw [tally, execute, Paid.send, PMF.map_bind]
    congr 1
    funext z
    rcases z with ⟨⟨q,c⟩,u⟩
    cases q with
    | none => simp [PMF.pure_map]
    | some q =>
      cases q with
      | inl b => simp [PMF.pure_map]
      | inr p =>
        rcases p with ⟨v,y⟩
        simp only [PMF.map_comp, Function.comp_def, add]
        have hh := ih y (m-u)
        simp only [Paid.send] at hh
        rw [← hh, PMF.map_comp]
        rfl

theorem tally_bound {L : ℕ} (hc : ∀ x, cost x ≤ L) (k : ℕ) (x : S) (m : ℕ) :
    ∀ z ∈ (D.tally t cost k x m).support,
      z.1.2.1 ≤ k ∧ z.1.2.2 ≤ z.1.2.1*L := by
  induction k generalizing x m with
  | zero =>
    intro z hz
    obtain rfl : z = ((((some false,[]),0,0),0,0),0) := by
      simpa [tally,Paid.ret] using hz
    simp
  | succ k ih =>
    intro z hz
    rw [tally] at hz
    obtain ⟨a,ha,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rcases a with ⟨⟨q,c⟩,u⟩
    cases q with
    | none =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      simp [hc x]
    | some q =>
      cases q with
      | inl b =>
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
        simp [hc x]
      | inr p =>
        rcases p with ⟨v,y⟩
        obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        have h := ih y (m-u) r hr
        simp only
        constructor
        · omega
        · nlinarith [hc x, h.2]

end PathPrinting.Observer
