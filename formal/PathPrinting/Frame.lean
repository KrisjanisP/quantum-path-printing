module

public import PathPrinting.TagCodec

@[expose] public section

namespace PathPrinting.Forest

open Direction

structure Frame (r L : ℕ) where
  remaining : ℕ
  tag : Option (Code r L)

namespace Frame

variable {r L : ℕ}

def Fits (w : ℕ) (a : Frame r L) :=
  a.remaining < 2^w ∧ ∀ t, a.tag = some t → t.index < 2^r

def pack (w : ℕ) (a : Frame r L) : List Bool :=
  put w a.remaining ++ match a.tag with
    | none => [false]
    | some t => true :: store t

def pop (r L w : ℕ) (xs : List Bool) : Option (Frame r L × List Bool) :=
  let (remaining, xs) := get w xs
  match xs with
  | [] => none
  | false :: xs => some (⟨remaining, none⟩, xs)
  | true :: xs =>
    match load r L xs with
    | none => none
    | some (tag, xs) => some (⟨remaining, some tag⟩, xs)

theorem pop_pack (w : ℕ) (a : Frame r L) (ha : Fits w a) (xs : List Bool) :
    pop r L w (pack w a ++ xs) = some (a, xs) := by
  rcases a with ⟨remaining, tag⟩
  cases tag with
  | none => simp [pack, pop, List.append_assoc, get_put _ _ ha.1]
  | some t =>
    have ht : t.index < 2^r := ha.2 t rfl
    simp [pack, pop, List.append_assoc, get_put _ _ ha.1, load_store t ht]

def bits (w : ℕ) (s : List (Frame r L)) := s.flatMap (pack w)

def read (r L w : ℕ) : ℕ → List Bool → Option (List (Frame r L) × List Bool)
  | 0, xs => some ([], xs)
  | n+1, xs =>
    match pop r L w xs with
    | none => none
    | some (a, xs) =>
      match read r L w n xs with
      | none => none
      | some (s, xs) => some (a :: s, xs)

theorem read_bits (w : ℕ) (s : List (Frame r L))
    (hs : ∀ a ∈ s, Fits w a) (xs : List Bool) :
    read r L w s.length (bits w s ++ xs) = some (s, xs) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha : Fits w a := hs a (by simp)
    have ht : ∀ b ∈ s, Fits w b := fun b hb => hs b (by simp [hb])
    simp only [bits, List.flatMap_cons, List.length_cons, List.append_assoc, read,
      pop_pack w a ha]
    simpa [bits] using congrArg (fun z => match z with
      | none => none
      | some (s, xs) => some (a :: s, xs)) (ih ht)

theorem pack_length (w : ℕ) (a : Frame r L) :
    (pack w a).length ≤ w+1+metaBits r L +
      (a.tag.elim 0 (fun t => t.index.size)) := by
  cases h : a.tag with
  | none => simp [pack, h, put_length]
  | some t =>
    simp [pack, h, put_length, store_length]
    omega

end Frame
end PathPrinting.Forest
