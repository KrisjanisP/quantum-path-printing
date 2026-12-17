module

public import PathPrinting.BitAdder
public import PathPrinting.BitAssembly
public import PathPrinting.TimerShift

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w : ℕ}

/-- Subtract now from the deadline into word 2, add the operand to
now into a spare word, then compare the deadline with that sum. All
three scans reuse word 1 for the ripple bit. -/
def scans (d w : ℕ) :=
  ripple (slots d) w 4 3 2 1 true ++
  ripple (slots d) w 3 0 (temp d) 1 false ++
  ripple (slots d) w 4 (temp d) (temp d+1) 1 true

private theorem staged_cells (op : Op) (s : File d w) :
    (staged op s).saved = s.saved := by cases op <;> rfl

private theorem untouched (op : Op) (s : File d w) {j : ℕ}
    (hj : j < temp d) (h1 : j ≠ 1) (h2 : j ≠ 2) :
    chunk (pattern s) j = chunk (pattern (staged op s)) j := by
  by_cases h : j < 5
  · obtain ⟨q0,_,_,q3,q4⟩ := header s
    obtain ⟨v0,_,_,v3,v4⟩ := header (staged op s)
    rcases (show j = 0 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl
    · rw [q0,v0]; cases op <;> rfl
    · rw [q3,v3]; cases op <;> rfl
    · rw [q4,v4]; cases op <;> rfl
  by_cases ht : j < ties d
  · let i : Fin (d+1) := ⟨j-5,by unfold ties at ht; omega⟩
    rw [show j = 5+i.val by dsimp [i]; omega,saved_word,saved_word,staged_cells]
  · let i : Fin (d+1) := ⟨j-ties d,by unfold temp at hj; omega⟩
    rw [show j = ties d+i.val by dsimp [i]; omega,saved_tie,saved_tie,staged_cells]

theorem scans_run (hw : 0 < w) {op : Op} (hp : op ≠ .pop) (s : File d w) :
    Ready op s (Program.run (scans d w) (pattern s)) := by
  have hl : 5 ≤ temp d := by unfold temp ties; omega
  have hu : temp d+1 < slots d := by unfold slots temp ties; omega
  let a := (ripple (slots d) w 4 3 2 1 true).run (pattern s)
  let b := (ripple (slots d) w 3 0 (temp d) 1 false).run a
  let f := (ripple (slots d) w 4 (temp d) (temp d+1) 1 true).run b
  obtain ⟨ha,_,ka⟩ := ripple_run (x := 4) (y := 3) (dst := 2) (carry := 1) hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) true (pattern s)
  obtain ⟨hb,_,kb⟩ := ripple_run (x := 3) (y := 0) (dst := temp d) (carry := 1) hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) false a
  obtain ⟨_,hf,kf⟩ := ripple_run (x := 4) (y := temp d) (dst := temp d+1) (carry := 1) hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) true b
  obtain ⟨q0,_,_,q3,q4⟩ := header s
  have hroom : chunk a 2 = s.limit - s.now := by rw [ha,q4,q3]; rfl
  have hsum : chunk b (temp d) = s.reach := by
    rw [hb,ka 3 (by omega) (by decide) (by decide),ka 0 (by omega) (by decide) (by decide),q3,q0]
    rfl
  have hflag : chunk f 1 = oneBit w s.fits := by
    rw [hf,hsum,kb 4 (by omega) (by omega) (by decide),ka 4 (by omega) (by decide) (by decide),q4]
    rfl
  rw [scans,Program.run_append,Program.run_append]
  change Ready op s f
  constructor
  · intro j hj
    by_cases h1 : j = 1
    · subst j
      rw [hflag,(header _).2.1,staged,ite_eq_right hp]
    rw [kf j (by omega) (by omega) h1,kb j (by omega) (by omega) h1]
    by_cases h2 : j = 2
    · subst j
      rw [hroom,(header _).2.2.1,staged,ite_eq_right hp]
    rw [ka j (by omega) h2 h1]
    exact untouched op s hj h1 h2
  · intro _
    rw [kf _ (by omega) (by omega) (by omega),hsum]

def program (d w : ℕ) (op : Op) : Program (slots d) w :=
  (if op = .pop then [] else scans d w) ++ [finish d w op]

theorem program_length (d w : ℕ) (op : Op) : (program d w op).length ≤ layers w := by
  unfold program
  split <;> simp only [scans,List.length_append,List.length_cons,List.length_nil,
    ripple_length,layers] <;> omega

theorem program_run (hw : 0 < w) (op : Op) (s : File d w) :
    (program d w op).run (pattern s) = pattern (step op s) := by
  rw [program,Program.run_append]
  apply finish_run
  split
  · subst op
    exact ⟨fun _ _ => rfl,fun h => False.elim (h rfl)⟩
  · exact scans_run hw ‹_› s

end PathPrinting.Timer.Chip
