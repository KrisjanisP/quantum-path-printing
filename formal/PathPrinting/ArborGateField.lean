module

public import PathPrinting.ArborGateRipple

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I J : Type} {w b : ℕ}

/-- An indexed Boolean register file, with an explicit target address.
The updated value is stored once rather than replayed at every read. -/
def bitsAt (e : J ↪ Fin w) (v : Vector Bool w) : Bits J :=
  fun j => v[(e j).val]'(e j).isLt

def writeAt (e : J ↪ Fin w) (x : Bits I) (v : Vector Bool w) (g : Gate I J) : Vector Bool w :=
  let z := bitsAt e v
  let i := e g.dst
  v.set i.val (z g.dst ^^ g.probe.value x z) i.isLt

theorem writeAt_eq [DecidableEq J] (e : J ↪ Fin w) (x : Bits I) (v : Vector Bool w)
    (g : Gate I J) : bitsAt e (writeAt e x v g) = g.act x (bitsAt e v) := by
  funext j
  by_cases h : j = g.dst
  · subst j
    rw [Gate.act,Function.update_self]
    simp only [bitsAt,writeAt,Vector.getElem_set_self]
  · rw [Gate.act,Function.update_of_ne h]
    exact Vector.getElem_set_ne (e g.dst).isLt (e j).isLt
      (fun he => h (e.injective (Fin.ext he.symm)))

def fileRun (e : J ↪ Fin w) (x : Bits I) (c : List (Gate I J)) (v : Vector Bool w) :=
  c.foldl (writeAt e x) v

theorem fileRun_eq [DecidableEq J] (e : J ↪ Fin w) (x : Bits I)
    (c : List (Gate I J)) (v : Vector Bool w) :
    bitsAt e (fileRun e x c v) = run x c (bitsAt e v) := by
  induction c generalizing v with
  | nil => rfl
  | cons g c ih =>
    change bitsAt e (fileRun e x c (writeAt e x v g)) = run x c (g.act x (bitsAt e v))
    rw [ih,writeAt_eq]

def extendFile (e : J ↪ Fin w) : (J ⊕ Unit) ↪ Fin (w+1) where
  toFun := Sum.elim (fun j => (e j).castSucc) (fun _ => Fin.last w)
  inj' := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp at h ⊢
    · exact h
    · exact (Fin.castSucc_ne_last _ h.symm).elim

def signalFile (b : ℕ) : (Rail b ⊕ Unit) ↪ Fin (b+3) :=
  extendFile (extendFile (Function.Embedding.refl _))

variable {X G : Type} {f : Halo.Test X G (Blocks.Triad.Hear b)} {input : X → Bits I}

def Circuit.signal (c : Circuit f input (rail b)) (x : X) : Bool :=
  let e := signalFile b
  bitsAt e (fileRun e (input x) c.code (Vector.replicate _ false)) (.inr ())

theorem Circuit.signal_eq (c : Circuit f input (rail b))
    (h : f.seed = Blocks.Triad.quiet false) (x : X) : c.signal x = f.bit x := by
  have hv : bitsAt (signalFile b) (Vector.replicate _ false) =
      join (rail b) single (f.seed,false) := by
    rw [h]
    funext j
    rw [bitsAt,Vector.getElem_replicate]
    rcases j with (i | ⟨⟩) | ⟨⟩ <;> rfl
  rw [signal,fileRun_eq,hv,c.capture]
  rfl

theorem zeroSignal_eq (b : ℕ) (x : Fin (2^b)) :
    (zeroCircuit b).signal x = (Halo.empty b).bit x :=
  Circuit.signal_eq _ rfl x

theorem rangeSignal_eq (b k : ℕ) (x : Fin (2^b)) :
    (rangeCircuit b k).signal x = (Halo.below b k).bit x :=
  Circuit.signal_eq _ rfl x

end PathPrinting.Physical.LocalBit
