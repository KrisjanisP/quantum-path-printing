module

public import PathPrinting.InspectRow

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Gauge
open SimpleGraph Kruskal Paid

/-- Support-wise charge cap, including branches with incorrect probes. -/
def hard (B C : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (B+1)*((B+1)*C+hard B C j)

private theorem seq_runs {A B : Type} {Q : Pricing} {M N : ℕ}
    {p : Paid A} {f : A → Paid B} (hp : Builds Q p ∧ Bound p M)
    (hf : ∀ a, Builds Q (f a) ∧ Bound (f a) N) :
    Builds Q (p.seq f) ∧ Bound (p.seq f) (M+N) :=
  ⟨hp.1.seq fun a => (hf a).1,hp.2.seq fun a => (hf a).2⟩

variable {V : Type} [DecidableEq V]

private theorem row_runs {g : Gauge V} {Q : Pricing} {C D j : ℕ}
    {down : V → V → Paid (Reply V)}
    (hs : ∀ a b, Builds Q (g.step j a b) ∧ Bound (g.step j a b) C)
    (ht : ∀ a b e, Builds Q (g.test j a b e) ∧ Bound (g.test j a b e) C)
    (hd : ∀ a b, Builds Q (down a b) ∧ Bound (down a b) D)
    (f : ℕ) (a b : V) (t : ℕ) :
    Builds Q (g.row down j f a b t) ∧
      Bound (g.row down j f a b t) ((f+1)*((g.budget+1)*C+D)) := by
  induction f generalizing a b t with
  | zero =>
    rw [row,Nat.zero_add,Nat.one_mul]
    exact ⟨(hd a b).1.send _,((hd a b).2.send _).weaken (by omega)⟩
  | succ f ih =>
    have hcap : (f+1+1)*((g.budget+1)*C+D) =
        g.budget*C+(C+(D+(f+1)*((g.budget+1)*C+D))) := by
      rw [Nat.succ_mul (f+1)]
      have h : (g.budget+1)*C = g.budget*C+C := Nat.succ_mul _ _
      omega
    rw [row,hcap]
    have hl : Builds Q (g.locate j a b) ∧ Bound (g.locate j a b) (g.budget*C) :=
      find_runs (key := g.key) (k := g.cut j) (fun x y => (hs x y).1)
        (fun x y => (hs x y).2) g.budget a b
    refine seq_runs hl ?_
    rintro (_ | ⟨u,v⟩)
    · exact ⟨(hd a b).1.send _,((hd a b).2.send _).weaken (by omega)⟩
    · refine seq_runs (ht a b s(u,v)) ?_
      intro yes
      split
      · exact ⟨Builds.ret _ _,ret_bound _ _⟩
      · refine seq_runs (hd a u) ?_
        rintro (e | i)
        · exact ⟨Builds.ret _ _,ret_bound _ _⟩
        · exact ih v b (t+i+1)

theorem scan_runs {g : Gauge V} {Q : Pricing} {C : ℕ}
    (hs : ∀ i a b, Builds Q (g.step i a b) ∧ Bound (g.step i a b) C)
    (ht : ∀ i a b e, Builds Q (g.test i a b e) ∧ Bound (g.test i a b e) C) :
    ∀ j a b, Builds Q (g.scan j a b) ∧ Bound (g.scan j a b) (hard g.budget C j) := by
  intro j
  induction j with
  | zero =>
    intro a b
    rw [scan,hard]
    exact ⟨Builds.ret _ _,ret_bound _ _⟩
  | succ j ih =>
    intro a b
    rw [scan,hard]
    exact row_runs (hs j) (ht j) ih g.budget a b 0

end PathPrinting.Blocks.Inspection.Gauge
