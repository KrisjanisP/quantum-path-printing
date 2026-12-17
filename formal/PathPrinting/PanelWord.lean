module

public import PathPrinting.IndexWiring
public import PathPrinting.RawWalk

@[expose] public section
namespace PathPrinting.Physical
open Forest

/-- The two optional pin owners and an active bit suffice once the
address width is specified. The height exponent follows from the width. -/
inductive Panel (n u p : ℕ) : ℕ → Type where
  | idle {d} : Panel n u p d
  | live (q : ℕ) (pins : Fin 2 → Option (Fin n)) : Panel n u p (u+1+(p+q))

namespace Panel
variable {n u p d : ℕ} (h : n ≤ 2^u)

def pinCodec (hn : 0 < n) :
    FieldCodec (Option (Fin 2 → Option (Fin n))) (1+2*(1+u)) :=
  (((FieldCodec.bounded n u hn h).opt).many 2).opt

def fields : Panel n u p d → Option (Fin 2 → Option (Fin n))
  | .idle => none
  | .live _ pins => some pins

def activate (p d q : ℕ) (pins : Fin 2 → Option (Fin n)) : Panel n u p d :=
  if hd : u+1+(p+q) = d then hd ▸ (Panel.live (u := u) (p := p) q pins)
  else .idle

def restore (p d : ℕ) (w : Option (Fin 2 → Option (Fin n))) : Panel n u p d :=
  match w with
  | none => .idle
  | some pins => activate p d (d - (u+1+p)) pins

theorem restore_fields (R : Panel n u p d) : restore p d R.fields = R := by
  cases R with
  | idle => rfl
  | live q pins =>
    simp only [fields,restore,show u+1+(p+q)-(u+1+p) = q by omega]
    simp [activate]

def codec (hn : 0 < n) (p d : ℕ) : FieldCodec (Panel n u p d) (1+2*(1+u)) where
  put R := (pinCodec h hn).put R.fields
  get w := restore p d ((pinCodec h hn).get w)
  get_put R := by rw [FieldCodec.get_put,restore_fields]

def face (keep : Fin n → Fin n → Bool) (mark : Fin n → Bool) :
    Panel n u p d → Head (Fin n) p d
  | .idle => .idle
  | .live q pins =>
    .live (bus (indexLabel h) p q) {x | mark x = true} (busPin h p q pins) keep

def finish : Panel n u p d → Word d → Word d → Option (Sym2 (Fin n))
  | .idle => fun _ _ => none
  | .live q _ => busEndpoints h p q

end Panel
end PathPrinting.Physical
