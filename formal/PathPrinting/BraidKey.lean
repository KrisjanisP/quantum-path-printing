module

public import PathPrinting.BraidCut

@[expose] public section
namespace PathPrinting.Hidden.Braid
open Kind Seam
abbrev Arms (r : ℕ) := Fin r × Fin r
abbrev Pick (r m : ℕ) := Arms r × Draw m
abbrev Lane (r : ℕ) := Bool × Parity.Row r
abbrev Cell (r : ℕ) := Lane r × ℕ
abbrev Address (r : ℕ) := Cell r × Cell r

variable {r m : ℕ}

def home (hr : 0 < r) : Parity.Row r := (false,⟨0,hr⟩)

def lane (hr : 0 < r) (a : Arms r) : Kind → Lane r
  | beam => (false,home hr)
  | west => (false,true,a.1)
  | east => (true,true,a.2)

theorem lane_inj (hr : 0 < r) (a : Arms r) : Function.Injective (lane hr a) := by
  intro t t' h
  cases t <;> cases t' <;> simp [lane,home] at *

def inverse (p : Pick r m) : Pick r m := (p.1,p.2.swap)

theorem inverse_twice (p : Pick r m) : inverse (inverse p) = p := rfl

def encode (hr : 0 < r) (a : Arms r) (u : Kind × ℕ) : Cell r := (lane hr a u.1,u.2)

def removal (hr : 0 < r) (e : ℕ) (p : Pick r m) (t : Kind) (s : Seam) : Address r :=
  let k := cut e p.2 t s
  ((lane hr p.1 t,k-1),(lane hr p.1 t,k))

def insertion (hr : 0 < r) (e : ℕ) (p : Pick r m) (t : Kind) (s : Seam) : Address r :=
  let z := splice e p.2 t s
  (encode hr p.1 z.1,encode hr p.1 z.2)

theorem insertion_draw (hr : 0 < r) (e : ℕ) {p q : Pick r m} {t : Kind} {s : Seam}
    (h : insertion hr e p t s = insertion hr e q t s) : p.2 = q.2 :=
  splice_injective e t s (congrArg (fun z : Address r => (z.1.2,z.2.2)) h)

theorem insertion_beam (hr : 0 < r) (e : ℕ) (s : Seam) :
    Function.Injective (fun p : Pick r m => insertion hr e p beam s) := by
  intro p q h
  refine Prod.ext (Prod.ext ?_ ?_) (insertion_draw hr e h)
  all_goals cases s <;> simp [insertion,encode,splice,lane] at h <;> tauto

/-- Insertion into an arm leaves only one of the two leaf choices free. -/
theorem insertion_arm (hr : 0 < r) (e : ℕ) (t : Kind) (s : Seam) (ht : t ≠ beam) :
    ∃ f : Pick r m → Fin r, Function.Injective (fun p => (insertion hr e p t s,f p)) := by
  cases t <;> cases s
  all_goals try contradiction
  all_goals
    first
    | exact ⟨fun p => p.1.1, fun p q h => by
        obtain ⟨h,h'⟩ := Prod.mk.inj h
        refine Prod.ext (Prod.ext h' ?_) (insertion_draw hr e h)
        simp [insertion,encode,splice,lane] at h
        tauto⟩
    | exact ⟨fun p => p.1.2, fun p q h => by
        obtain ⟨h,h'⟩ := Prod.mk.inj h
        refine Prod.ext (Prod.ext ?_ h') (insertion_draw hr e h)
        simp [insertion,encode,splice,lane] at h
        tauto⟩

theorem removal_beam (hr : 0 < r) (e : ℕ) (s : Seam) :
    ∃ f : Pick r m → Arms r × Fin m,
      Function.Injective (fun p => (removal hr e p beam s,f p)) := by
  obtain ⟨g,hg⟩ := cut_fiber (m := m) e beam s
  refine ⟨fun p => (p.1,g p.2),fun p q h => ?_⟩
  obtain ⟨he,hg'⟩ := Prod.mk.inj h
  exact Prod.ext (Prod.mk.inj hg').1
    (hg (Prod.ext (congrArg (fun z : Address r => z.2.2) he) (Prod.mk.inj hg').2))

theorem removal_arm (hr : 0 < r) (e : ℕ) (t : Kind) (s : Seam) (ht : t ≠ beam) :
    ∃ f : Pick r m → Fin r × Fin m, Function.Injective (fun p => (removal hr e p t s,f p)) := by
  obtain ⟨g,hg⟩ := cut_fiber (m := m) e t s
  refine ⟨fun p => (if t = west then p.1.2 else p.1.1,g p.2),fun p q h => ?_⟩
  obtain ⟨he,hg'⟩ := Prod.mk.inj h
  refine Prod.ext ?_ (hg (Prod.ext (congrArg (fun z : Address r => z.2.2) he) (Prod.mk.inj hg').2))
  have hl := congrArg (fun z : Address r => z.2.1) he
  cases t <;> simp [removal,lane] at hl hg' ht <;> exact Prod.ext (by tauto) (by tauto)

end PathPrinting.Hidden.Braid
