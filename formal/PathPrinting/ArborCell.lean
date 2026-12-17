module

public import PathPrinting.ArborView

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open SimpleGraph CutPlan

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

abbrev Raw (s : V) (T a : ℕ) := (shape s T a).Control (names V) (tags V a)

def lift (p : G.Walk s t) {T a : ℕ} (u : Raw s T a) :
    (scheme p T (a+3)).Control (names V) (tags V a) :=
  ⟨u.phase,u.frames,u.stamps,u.pin⟩

theorem lift_unpack (p : G.Walk s t) (T a : ℕ) (lim : Limits) (B : ℕ)
    (z : Option (Cell V lim B)) :
    unpack (scheme p T (a+3)) (names V) (tags V a) z =
      (unpack (shape s T a) (names V) (tags V a) z).map (fun d => (lift p d.1,d.2)) := by
  cases z with
  | none => rfl
  | some z =>
    rcases z with ⟨phase,x,depth,bits,m⟩
    cases h : Frame.read (names V) (tags V a) lim.frame depth.val
        (getArray lim.stamp (shape s T a).L bits.bytes).2 with
    | none =>
      have h' : Frame.read (names V) (tags V a) lim.frame depth.val
          (getArray lim.stamp (scheme p T (a+3)).L bits.bytes).2 = none := h
      simp [unpack,h,h']
    | some d =>
      rcases d with ⟨frames,tail⟩
      have h' : Frame.read (names V) (tags V a) lim.frame depth.val
          (getArray lim.stamp (scheme p T (a+3)).L bits.bytes).2 = some (frames,tail) := h
      cases phase <;> simp [unpack,h,h',lift] <;> rfl

theorem lift_store (p : G.Walk s t) {T a : ℕ} (u : Raw s T a) (lim : Limits) (B n : ℕ) :
    (lift p u).store lim B n = u.store lim B n := by
  rfl

theorem lift_visit (p : G.Walk s t) {T a : ℕ} (u : Raw s T a) :
    (lift p u).visit = u.visit := by
  rcases u with ⟨phase,frames,stamps,pin⟩
  cases phase <;> rfl

theorem lift_charge (p : G.Walk s t) {T a : ℕ} (u : Raw s T a) :
    Calls.charge (scheme p T (a+3)) (lift p u).visit = Calls.charge (shape s T a) u.visit := by
  rw [lift_visit]
  rfl

end PathPrinting.Forest.Arbor
