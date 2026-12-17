module

public import PathPrinting.SortCarry
public import PathPrinting.SortLive

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
open Balls.Table
variable {E : Type} {n : ℕ}

/-- The two tallies are comparisons and cell visits. A visit can shift
a displaced value or fill a vacancy without making a comparison. -/
abbrev Register (n : ℕ) := Buffer n × Fin (n*n+1) × Fin (n*n+1)

def load (cmp : ℕ → ℕ → Bool) (x : Fin n) (r : Register n) : Register n :=
  let z := insert cmp x r.1
  (z.1,capNat (n*n) (r.2.1.val+z.2.1.val),capNat (n*n) (r.2.2.val+z.2.2.val))

/-- Traverse the input in reverse. No list of live occurrences is needed. -/
def loop (ω : ℕ → Option E) (cmp : ℕ → ℕ → Bool) :
    (k : ℕ) → k ≤ n → Register n → Register n
  | 0, _, r => r
  | k+1, h, r =>
    let s := if (ω k).isSome then load cmp ⟨k,h⟩ r else r
    loop ω cmp k (by omega) s

def run (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) : Register n :=
  loop ω cmp n le_rfl (Vector.replicate n none,0,0)

def Holds (cmp : ℕ → ℕ → Bool) (r : Register n) (l : List ℕ) :=
  Matches r.1 (sort cmp l).1 ∧ r.2.1.val = (sort cmp l).2 ∧
    2*r.2.2.val = l.length*(l.length+1)

variable {cmp : ℕ → ℕ → Bool} {r : Register n}

theorem Holds.load {l : List ℕ} (h : Holds cmp r l) (x : Fin n)
    (hl : l.length < n) (hv : ∀ y ∈ l, y < n) :
    Holds cmp (Slide.load cmp x r) (x.val :: l) := by
  have hp := sort_perm cmp l
  obtain ⟨hb,hc,hw⟩ := insert_spec cmp x r.1 (sort cmp l).1 h.1
    (hp.length_eq.trans_lt hl) (fun y hy => hv y (hp.mem_iff.mp hy))
  rw [hp.length_eq] at hw
  have hcmp : r.2.1.val+(insert cmp x r.1).2.1.val = (sort cmp (x.val::l)).2 := by
    rw [h.2.1,hc,sort]
  have hsteps : 2*(r.2.2.val+(insert cmp x r.1).2.2.val) =
      (x.val::l).length*((x.val::l).length+1) := by
    rw [Nat.mul_add,h.2.2,hw,List.length_cons]
    ring
  have hlen : (x.val::l).length ≤ n := hl
  have hcount := (sort_cost cmp (x.val::l)).trans
    (Nat.mul_le_mul hlen ((Nat.sub_le _ _).trans hlen))
  have hvisit := hsteps.trans_le (Nat.mul_le_mul hlen (Nat.succ_le_succ hlen))
  have hsq : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_succ] at hvisit
  refine ⟨hb,?_,?_⟩
  · change min _ (n*n) = _
    rw [hcmp,Nat.min_eq_left (by omega)]
  · change 2*min _ (n*n) = _
    rw [Nat.min_eq_left (by omega),hsteps]

def suffix (ω : ℕ → Option E) (n k : ℕ) :=
  (List.range' k (n-k)).filter fun i => (ω i).isSome

theorem loop_spec (ω : ℕ → Option E) (k : ℕ) (hk : k ≤ n)
    (h : Holds cmp r (suffix ω n k)) :
    Holds cmp (loop ω cmp k hk r) (indices ω n) := by
  induction k generalizing r with
  | zero =>
    simpa only [loop,suffix,indices,Nat.sub_zero,List.range_eq_range'] using h
  | succ k ih =>
    rw [loop]
    apply ih
    have he : suffix ω n k =
        if (ω k).isSome then k :: suffix ω n (k+1) else suffix ω n (k+1) := by
      unfold suffix
      rw [show n-k = n-(k+1)+1 by omega,List.range'_succ,List.filter_cons]
    rw [he]
    split
    · apply h.load
      · apply lt_of_le_of_lt (List.length_filter_le _ _)
        rw [List.length_range']
        omega
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hy).1
        rw [one_mul]
        omega
    · exact h

theorem run_spec (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    Holds cmp (run ω n cmp) (indices ω n) := by
  apply loop_spec
  simp [Holds,Matches,suffix,sort]

/-- Include the visit to the first vacancy at the end of each insertion. -/
theorem visits (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    let z := run ω n cmp
    let b := (live ω n).card
    2*z.2.2.val = b*(b+1) ∧ 2*z.2.1.val ≤ b*(b-1) := by
  obtain ⟨_,hc,hv⟩ := run_spec ω n cmp
  dsimp only
  rw [← indices_length,hc]
  exact ⟨hv,sort_cost _ _⟩

end PathPrinting.Electrical.Board.Slide
