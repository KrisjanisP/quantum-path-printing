module

public import PathPrinting.BitTape

@[expose] public section
namespace PathPrinting.Bits

variable {S : Type} {w d t : ℕ} {A B : Bank S w}

abbrev Pos (d w : ℕ) := Fin d × Fin w
abbrev Buffer (d w : ℕ) := Pos d w → Bool

def encode (d : ℕ) (A : Bank S w) (s : S) : Buffer d w :=
  fun (j, i) => if h : j.val < A.length then (A[j.val] s).getLsbD i.val else false

theorem encode_at {j : ℕ} (hj : j < d) (ha : j < A.length) (i : Fin w) (s : S) :
    encode d A s (⟨j,hj⟩,i) = (A[j] s).getLsbD i.val := by
  simp [encode, ha]

inductive Tap (d w : ℕ)
  | const (a : Bool)
  | read (p : Pos d w)

def Tap.eval (a : Tap d w) (b : Buffer d w) : Bool :=
  match a with
  | .const v => v
  | .read p => b p

structure Cell (d w : ℕ) where
  a : Tap d w
  b : Tap d w
  c : Tap d w
  f : Bool → Bool → Bool → Bool

def Cell.eval (c : Cell d w) (b : Buffer d w) : Bool :=
  c.f (c.a.eval b) (c.b.eval b) (c.c.eval b)

abbrev Line (d w : ℕ) := Pos d w → Cell d w
def Line.eval (l : Line d w) (b : Buffer d w) : Buffer d w :=
  fun i => (l i).eval b

abbrev Program (d w : ℕ) := List (Line d w)
def Program.run (p : Program d w) (b : Buffer d w) : Buffer d w :=
  p.foldl (fun x l => Line.eval l x) b

private theorem Wire.tap (h : Wire A u) (ha : A.length ≤ d) :
    ∃ a : Tap d w, ∀ s, a.eval (encode d A s) = u s := by
  cases h with
  | const a => exact ⟨.const a, fun _ => rfl⟩
  | read x hx i hi =>
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
    refine ⟨.read (⟨j, Nat.lt_of_lt_of_le hj ha⟩, ⟨i, hi⟩), ?_⟩
    intro s
    simpa [Tap.eval, he] using (encode_at (A := A) (Nat.lt_of_lt_of_le hj ha) hj ⟨i,hi⟩ s)

private theorem Gate.cell (h : Gate A u) (ha : A.length ≤ d) :
    ∃ c : Cell d w, ∀ s, c.eval (encode d A s) = u s := by
  cases h with
  | tri hu hv hz f =>
    obtain ⟨a, ha'⟩ := hu.tap ha
    obtain ⟨b, hb'⟩ := hv.tap ha
    obtain ⟨c, hc'⟩ := hz.tap ha
    exact ⟨⟨a,b,c,f⟩, fun s => by simp [Cell.eval, ha', hb', hc']⟩

private theorem Layer.line (h : Layer A B) (ha : A.length ≤ d) :
    ∃ l : Line d w, ∀ s, l.eval (encode d A s) = encode d B s := by
  classical
  have hc : ∀ p : Pos d w, ∃ c : Cell d w,
      ∀ s, c.eval (encode d A s) = encode d B s p := by
    intro ⟨j, i⟩
    by_cases hj : j.val < B.length
    · have hm : B[j.val] ∈ B := List.getElem_mem hj
      obtain ⟨c, hc⟩ := (h _ hm i.val i.isLt).cell ha
      exact ⟨c, fun s => by simpa [encode, hj] using hc s⟩
    · exact ⟨⟨.const false, .const false, .const false, fun _ _ _ => false⟩,
        fun s => by simp [Cell.eval, encode, hj]⟩
  choose l hl using hc
  exact ⟨l, fun s => funext (fun p => hl p s)⟩

theorem Net.compile (h : Net d t A B) :
    ∃ p : Program d w, p.length ≤ t ∧
      ∀ s, Program.run p (encode d A s) = encode d B s := by
  induction h with
  | pass ha => exact ⟨[], by simp [Program.run]⟩
  | layer ha hb h =>
    obtain ⟨l, hl⟩ := h.line ha
    exact ⟨[l], by simp, fun s => by simpa [Program.run] using hl s⟩
  | seq p q ih jh =>
    obtain ⟨a, ha, hpa⟩ := ih
    obtain ⟨b, hb, hpb⟩ := jh
    refine ⟨a ++ b, by simp; omega, ?_⟩
    intro s
    change (a ++ b).foldl _ _ = _
    rw [List.foldl_append]
    change Program.run b (Program.run a (encode d _ s)) = _
    rw [hpa s, hpb s]
  | more p h ih =>
    obtain ⟨a, ha, hp⟩ := ih
    exact ⟨a, ha.trans h, hp⟩

end PathPrinting.Bits
