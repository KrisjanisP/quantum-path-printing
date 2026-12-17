module

public import PathPrinting.ArborTeam

@[expose] public section
namespace PathPrinting.Forest.Arbor

structure EntryBox (n a : ℕ) where
  bits : SavedWord n a
  tag : Unit

@[noinline] def wordEntryBox {n a : ℕ} (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ)
    (x : StreamState (Fin n) a) (m : Balance (Fin n)) : EntryBox n a :=
  let d := recordCodec s ha
  let r := (numericCode s t ha D).initial x m
  ⟨d.put r, ()⟩

@[macro_inline] def wordEnterRuntime {n a : ℕ} (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ)
    (x : StreamState (Fin n) a) (m : Balance (Fin n)) : SavedWord n a :=
  (wordEntryBox s t ha D x m).bits

@[csimp] theorem wordEnter_runtime : @wordEnter = @wordEnterRuntime := rfl

end PathPrinting.Forest.Arbor
