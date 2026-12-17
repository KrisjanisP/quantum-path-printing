module

public import PathPrinting.RaceStack

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Race
open Spool Balls.Table

abbrev Header (V I : Type) (n d : ℕ) :=
  Option (V × V) × Fin (Script.fuel d+2) × Fin (d+1) × Verifier.Bank V n × Panel n × Duel V I n
abbrev Mark (V I : Type) (n d : ℕ) := Header V I n d ⊕ FrameCode V I
abbrev Strip (V I : Type) (n d : ℕ) := Fin d → Option (Mark V I n d)

variable {V I : Type} {n d : ℕ}

/-- Top first, with one header and only the occupied frame cells per parent. -/
def encode (l : List (Shelf V I n d)) : List (Mark V I n d) :=
  match l with
  | [] => []
  | u :: l =>
    .inl (((restore u.1).map State.active).getD none, u.2) ::
      ((frames u).map (fun f => .inr (frameCode f)) ++ encode l)

theorem encode_length (l : List (Shelf V I n d)) : (encode l).length = expense l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [encode, List.length_cons, List.length_append, List.length_map, ih]
    change (frames u).length + expense l + 1 = ((frames u).length + 1) + expense l
    omega

def compress (l : List (Shelf V I n d)) : Strip V I n d :=
  packList d id (encode l)

/-- Read from right to left; a header consumes the pending frame suffix. -/
def decode : List (Mark V I n d) → List (Spool.Frame V I) × List (Shelf V I n d)
  | [] => ([], [])
  | .inr w :: l =>
    let r := decode l
    (frameRead w :: r.1, r.2)
  | .inl h :: l =>
    let r := decode l
    ([], (some (h.1, packList d frameCode r.1), h.2) :: r.2)

def expand (m : Strip V I n d) : List (Shelf V I n d) :=
  (decode (readList id m)).2

private theorem decode_frames (fs : List (Spool.Frame V I)) (xs : List (Mark V I n d)) :
    decode (fs.map (fun f => .inr (frameCode f)) ++ xs) =
      (fs ++ (decode xs).1, (decode xs).2) := by
  induction fs with
  | nil => exact (Prod.eta _).symm
  | cons f fs ih =>
    simp only [List.map_cons, List.cons_append, decode, ih]
    rfl

variable [DecidableEq V] {j : ℕ} {G D : SimpleGraph V} {a f : Fetch V I}
  {l : List (Shelf V I n d)}

private theorem decode_encode (h : Trail G a n d j D f l) : decode (encode l) = ([], l) := by
  induction h with
  | root => rfl
  | enter _ hj s _ i b p z phase ih =>
    have hr : restore (shelve hj s i b p z phase).1 = some (widen hj s) :=
      restore_pack (some (widen hj s))
    simp only [encode, decode, decode_frames, ih, List.append_nil, frames_shelve, hr]
    rfl

theorem Trail.expand_compress (h : Trail G a n d j D f l) : expand (compress l) = l := by
  obtain ⟨_, hd, _⟩ := h.depth
  have hl : (encode l).length ≤ d := by rw [encode_length]; omega
  have hr : readList id (compress l) = encode l := readList_pack hl (fun _ _ => rfl)
  rw [expand, hr, decode_encode h]

end PathPrinting.Electrical.Race
