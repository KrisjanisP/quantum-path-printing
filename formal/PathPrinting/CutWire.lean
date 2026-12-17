module

public import PathPrinting.CutDevice
public import PathPrinting.CutList

@[expose] public section
namespace PathPrinting.Electrical.Cuts
open Physical CutSweep

variable {V : Type} {G D : SimpleGraph V} {u : ℕ} (a : Cuts G D) (label : V ↪ Word u)

def pair : V × V ↪ Word (u+u) where
  toFun z := SeedWalk.joinDigits u u (label z.1,label z.2)
  inj' := by
    intro x y he
    have h := (SeedWalk.joinDigits u u).injective he
    exact Prod.ext (label.injective (congrArg Prod.fst h)) (label.injective (congrArg Prod.snd h))

/-- Use the two orientations as separate constants. Even a repeated pair
must block the requested edge rather than toggle it back on. -/
def table := a.edges.flatMap fun z => [pair label z,pair label z.swap]

theorem table_length : (a.table label).length = 2*a.edges.length := by
  unfold table
  induction a.edges with
  | nil => rfl
  | cons z l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp; omega

theorem table_absent (x y : V) :
    (∀ i, pair label (x,y) ≠ (a.table label).get i) ↔
      ∀ z ∈ a.edges, s(x,y) ≠ s(z.1,z.2) := by
  have hg : (∀ i, pair label (x,y) ≠ (a.table label).get i) ↔
      pair label (x,y) ∉ a.table label := by
    simp only [List.mem_iff_get,not_exists,ne_eq,eq_comm]
  rw [hg]
  simp only [table,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    (pair label).injective.eq_iff,not_exists,not_and]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  exact not_congr (Sym2.mk_eq_mk_iff (p := (x,y)) (q := z)).symm

def circuit := program (a.table label).get

theorem circuit_length : (a.circuit label).length = (16*u+12)*a.edges.length+2 := by
  rw [circuit,program_length,table_length]
  ring

theorem circuit_card :
    Fintype.card (Work (u+u) (a.table label).length) = 2^(2*u+4*a.edges.length+3) := by
  rw [work_card,table_length]
  congr 1
  omega

def execute (x y : V) (t : Bool) :=
  run (a.circuit label) (pair label (x,y)) (clean _ _ (zero _) t)

theorem execute_eq [DecidableEq V] (x y : V) (t : Bool) :
    a.execute label x y t = clean _ _ (zero _) (t ^^ a.keep x y) := by
  rw [execute,circuit,program_run]
  have he : decide (∀ i, pair label (x,y) ≠ (a.table label).get i) = a.keep x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,a.table_absent label,keep,List.all_eq_true]
  rw [he]

/-- The retained bit uses only binary endpoint labels and deletion data. -/
def wire (x y : V) : Bool := (a.execute label x y false).2.2.2

theorem wire_keeps : Adapter.Keeps G D (a.wire label) := by
  classical
  have he : a.wire label = a.keep := by
    funext x y
    simp [wire,execute_eq,CutSweep.clean]
  rw [he]
  exact a.keeps

end PathPrinting.Electrical.Cuts
