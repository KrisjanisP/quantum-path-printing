module

public import PathPrinting.ArborCellGate

@[expose] public section
namespace PathPrinting.Physical.LocalBit

/-- In a larger bank the local inputs may be constants, external
controls or cells outside the part modified by the subcircuit. -/
structure Place (I J K L : Type) where
  put : J → L
  inj : Function.Injective put
  view : I → Source K L
  sep : ∀ i j, view i ≠ .work (put j)

variable {I J K L : Type}

def Place.wire (p : Place I J K L) : Source I J → Source K L
  | .low => .low
  | .input i => p.view i
  | .work j => .work (p.put j)

def Probe.mount (p : Place I J K L) (s : Probe I J) : Probe K L :=
  ⟨p.wire ∘ s.tap,s.table⟩

def Gate.mount (p : Place I J K L) (g : Gate I J) : Gate K L where
  dst := p.put g.dst
  probe := g.probe.mount p
  safe k := by
    change p.wire (g.probe.tap k) ≠ _
    have h := g.safe k
    cases e : g.probe.tap k with
    | low => exact fun h => nomatch h
    | input i => exact p.sep i g.dst
    | work j =>
      exact fun he => h (e.trans (congrArg Source.work (p.inj (Source.work.inj he))))

def glue (z : Bits J) (w : Bits L) : Bits (J ⊕ L)
  | .inl j => z j
  | .inr l => w l

def Place.Fits (p : Place I J K L) (x : Bits I) (y : Bits K)
    (pack : Bits J → Bits L) : Prop :=
  (∀ i z, (p.view i).get y (pack z) = x i) ∧ (∀ z j, pack z (p.put j) = z j) ∧
    ∀ z z' l, (∀ j, p.put j ≠ l) → pack z l = pack z' l

variable {p : Place I J K L} {x : Bits I} {y : Bits K} {pack : Bits J → Bits L}

theorem Place.Fits.source (h : p.Fits x y pack) (z : Bits J) (s : Source I J) :
    (p.wire s).get y (pack z) = s.get x z := by
  cases s with
  | low => rfl
  | input i => exact h.1 i z
  | work j => exact h.2.1 z j

theorem Place.Fits.probe (h : p.Fits x y pack) (z : Bits J) (t : Probe I J) :
    (t.mount p).value y (pack z) = t.value x z :=
  congrArg t.table (funext fun k => h.source z (t.tap k))

theorem Place.Fits.act [DecidableEq J] [DecidableEq L] (h : p.Fits x y pack)
    (g : Gate I J) (z : Bits J) :
    (g.mount p).act y (pack z) = pack (g.act x z) := by
  funext l
  change Function.update (pack z) (p.put g.dst)
    (pack z (p.put g.dst) ^^ (g.probe.mount p).value y (pack z)) l = _
  rw [h.probe,h.2.1]
  by_cases e : ∃ j, p.put j = l
  · obtain ⟨j,rfl⟩ := e
    rw [h.2.1]
    by_cases hj : j = g.dst
    · subst j; simp [Gate.act]
    · rw [Function.update_of_ne (p.inj.ne hj),Gate.act,Function.update_of_ne hj,h.2.1]
  · have hl : ∀ j, p.put j ≠ l := not_exists.mp e
    rw [Function.update_of_ne (hl g.dst).symm]
    exact h.2.2 _ _ _ hl

def left (I J L : Type) : Place I J I (J ⊕ L) :=
  ⟨Sum.inl,Sum.inl_injective,Source.input,by intros; simp⟩

def right (I J L : Type) : Place I L I (J ⊕ L) :=
  ⟨Sum.inr,Sum.inr_injective,Source.input,by intros; simp⟩

theorem left_fits (x : Bits I) (w : Bits L) :
    (left I J L).Fits x x (fun z => glue z w) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro z z' (j|l) h
  · exact False.elim (h j rfl)
  · rfl

theorem right_fits (x : Bits I) (z : Bits J) :
    (right I J L).Fits x x (fun w => glue z w) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro w w' (j|l) h
  · rfl
  · exact False.elim (h l rfl)

def feed (J : Type) (v : I → Option K) : Place I J K J :=
  ⟨id,Function.injective_id,fun i => (v i).elim .low .input,by
    intro i j
    cases v i <;> simp⟩

theorem feed_fits (v : I → Option K) (x : Bits I) (y : Bits K)
    (h : ∀ i, ((v i).map y).getD false = x i) : (feed J v).Fits x y id := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ j e => False.elim (e j rfl)⟩
  intro i z
  rw [← h i]
  dsimp only [feed]
  cases v i <;> rfl

end PathPrinting.Physical.LocalBit
