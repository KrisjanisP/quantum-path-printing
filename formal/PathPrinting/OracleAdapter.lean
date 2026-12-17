module

public import PathPrinting.AnswerTape
public import PathPrinting.OracleWord
public import PathPrinting.PhysicalWalk

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

abbrev Request (V : Type) (p : ℕ) := V × Fin (2^p)

/-- Addresses and local postprocessing are fixed before the raw function
is supplied. One lead query may control the other addresses in the batch. -/
structure Adapter (V A : Type) (p r l : ℕ) where
  first : Request V p → A
  rest : Request V p → Word r → Fin l → A
  decode : Request V p → Replies r l → Option (Request V p)

variable {V A : Type} {G F : SimpleGraph V} {p r l d q u : ℕ}

namespace Adapter

def fetch (B : Adapter V A p r l) (O : A → Word r) (x : Request V p) :=
  let w := O (B.first x)
  B.decode x (w,fun i => O (B.rest x w i))

def Supplies (B : Adapter V A p r l) (O : A → Word r) (P : Ports G p) :=
  ∀ x, B.fetch O x = P.ask x.1 x.2

def direct (label : V ↪ Word u) (p : ℕ) :
    Adapter V (Request V p) p (1+(u+p)) 0 :=
  ⟨id,fun _ _ i => i.elim0,fun _ y => unpack (joined label p) y.1⟩

theorem direct_supplies (label : V ↪ Word u) (P : Ports G p) :
    (direct label p).Supplies (P.raw label) P := by
  intro x
  exact unpack_flagged _ _

def parse (enc : V × Loc p q ↪ Word d) (x : Word d) :=
  Function.extend enc some (fun _ => none) x

def redirect (enc : V × Loc p q ↪ Word d) (fallback : V) (x : Word d) : Request V p :=
  match parse enc x with
  | some (v,.inl i) => (v,i)
  | _ => (fallback,0)

/-- `retain` is only used on a pair returned by the slot oracle. It may
test a deletion predicate without testing adjacency all over again. -/
def deliver (enc : V × Loc p q ↪ Word d) (retain : V → V → Bool)
    (x : Word d) (y : Option (Request V p)) : Word d :=
  match parse enc x, y with
  | some (v,.inl _), some (w,j) => if retain v w then enc (w,.inl j) else x
  | _, _ => x

def batch (B : Adapter V A p r l) (enc : V × Loc p q ↪ Word d)
    (fallback : V) (retain : V → V → Bool) (on : Bool) : Batch A (Word d) r l d :=
  let req := redirect enc fallback
  ⟨fun x => B.first (req x),fun x => B.rest (req x),
    fun x ys => if on then deliver enc retain x (B.decode (req x) ys) else zero d⟩

def Keeps (G F : SimpleGraph V) (retain : V → V → Bool) :=
  ∀ x y, G.Adj x y → (retain x y = true ↔ F.Adj x y)

def mask (F : SimpleGraph V) (x y : V) : Bool := by
  classical
  exact decide (F.Adj x y)

theorem mask_keeps (G F : SimpleGraph V) : Keeps G F (mask F) := by
  intro x y _
  simp [mask]

variable {B : Adapter V A p r l} {O : A → Word r} {P : Ports G p}
  {retain : V → V → Bool}

/-- The off-image extension is the identity even though a valid dummy
query is performed there. Inactive controls still issue the raw queries. -/
theorem Supplies.answer (h : B.Supplies O P) (hk : Keeps G F retain)
    (enc : V × Loc p q ↪ Word d) (fallback : V) (on : Bool) (x : Word d) :
    (B.batch enc fallback retain on).answer O x =
      if on then P.reciprocal F enc x else zero d := by
  classical
  cases on
  · rfl
  change deliver enc retain x (B.fetch O (redirect enc fallback x)) = P.reciprocal F enc x
  rw [h]
  by_cases hx : ∃ z, enc z = x
  · obtain ⟨⟨v,i | j⟩,rfl⟩ := hx
    · simp only [deliver,redirect,parse,Ports.reciprocal,enc.injective.extend_apply,
        Function.comp_apply,Ports.route]
      cases he : P.ask v i with
      | none => rfl
      | some y =>
        rcases y with ⟨w,j⟩
        have he' := hk v w ((P.spec _ _ _ _).mp he).1
        by_cases hw : F.Adj v w <;> simp [he',hw]
    · simp [deliver,parse,Ports.reciprocal,enc.injective.extend_apply,Ports.route]
  · simp [deliver,parse,Ports.reciprocal,Function.extend_apply' _ _ _ hx]

end Adapter
end PathPrinting.Physical
