module

public import PathPrinting.ContestWin
public import PathPrinting.ContestLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {R : Rules} {ζ Z B δ : ℝ} {a b : Contender D} {n m : ℕ}

/-- Two edges to look for, then the edge to delete. -/
abbrev Backup (D : SimpleGraph V) := D.edgeSet → D.edgeSet → D.edgeSet → Paid (Option Slip)

def Checks (D : SimpleGraph V) (x y : V) (ζ B δ : ℝ) (call : Backup D) :=
  ∀ e f k, NearEdge D x y ζ k → Meets (call e f k) (Checked D x y e f k) B δ

def duel (call : Backup D) (a b : Contender D) :=
  (call a.1 b.1 a.1).seq fun s =>
    (call a.1 b.1 b.1).send (winner a b s)

def tournament (call : Backup D) (d : Fin n → Option (Contender D)) :=
  (playRow (duel call) n d none).send (Option.map (direction D))

def Chosen (D : SimpleGraph V) (x y : V) (R : Rules) (s : Option (V × V)) :=
  ∃ w, s = some w ∧ Split D x y R w

variable {call : Backup D}

theorem Checks.duel_meets (h : Checks D x y ζ B δ call)
    (hz : ζ < 1) (hZ : IsResistance D x y Z) (hg : Significant D x y ζ Z)
    (hδ : 0 ≤ δ) (ha : Eligible D x y R ζ a) (hb : Eligible D x y R ζ b) :
    Meets (duel call a b) (fun u => Eligible D x y R ζ u ∧
      (OnOptimum D x y a.1 ∨ OnOptimum D x y b.1 → OnOptimum D x y u.1))
      (B+B) (δ+δ) := by
  apply (h a.1 b.1 a.1 ha.1).seq hδ
  intro s hs
  exact (h a.1 b.1 b.1 hb.1).send (fun _ ht => winner_ok hz hZ hg ha hb hs ht)

/-- A bound for the whole adaptive scan. The check on the next pair
is used only after a correct prefix, without conditioning on a future
winner. Nulls and repeated entries are allowed. -/
theorem tournament_meets (h : Checks D x y ζ B δ call)
    (hz : ζ < 1) (hZ : IsResistance D x y Z) (hg : Significant D x y ζ Z)
    (ht : 0 ≤ B) (hδ : 0 ≤ δ) {d : Fin n → Option (Contender D)}
    (hd : Roster D x y R ζ d) :
    Meets (tournament call d) (Chosen D x y R) (n*(B+B)) (n*(δ+δ)) := by
  apply (playRow_meets (cmp := duel call) (ok := Eligible D x y R ζ)
    (good := fun a => OnOptimum D x y a.1) (add_nonneg ht ht) (add_nonneg hδ hδ)
    (fun _ _ => h.duel_meets hz hZ hg hδ) d hd.1 none (by simp [Allowed])).send
  rintro s ⟨hok,hw⟩
  obtain ⟨a,rfl,ha⟩ := hw (Or.inr hd.2)
  exact ⟨_,rfl,(hok a rfl).2 ha⟩

omit [Fintype V] in
theorem playRow_bound {A : Type} {cmp : A → A → Paid A}
    (h : ∀ a b, Bound (cmp a b) m) (d : Fin n → Option A) (s : Option A) :
    Bound (playRow cmp n d s) (n*m) := by
  induction n generalizing s with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [playRow,Nat.succ_mul,add_comm (n*m) m]
    apply Bound.seq _ (fun t => ih (fun i => d i.succ) t)
    cases s with
    | none => exact ret_bound _ _
    | some a =>
      cases d 0 with
      | none => exact ret_bound _ _
      | some b => exact (h a b).send _

omit [Fintype V] in
theorem tournament_bound (h : ∀ e f k, Bound (call e f k) m)
    (d : Fin n → Option (Contender D)) :
    Bound (tournament call d) (n*(m+m)) := by
  have hd : ∀ a b, Bound (duel call a b) (m+m) :=
    fun a b => (h _ _ _).seq (fun _ => (h _ _ _).send _)
  exact (playRow_bound hd d none).send _

end PathPrinting.Electrical
