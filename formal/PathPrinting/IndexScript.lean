module

public import PathPrinting.NumericRoute
public import PathPrinting.PanelWord
public import PathPrinting.QueryTurn

@[expose] public section
namespace PathPrinting.Physical
variable {A : Type} [DecidableEq A] {n u p r l d : ℕ} (h : n ≤ 2^u)
  (B : Adapter (Fin n) A p r l) (s : Fin n)
  (keep : Fin n → Fin n → Bool) (mark : Fin n → Bool)

/-- Every field of the batch uses numeric splitting and range checks,
including on invalid words and nonblank reply registers. -/
def Adapter.busScript (q : ℕ) :
    Script A (Word (u+1+(p+q))) r l (u+1+(p+q)) :=
  let req := busRequest h p q s
  Batch.routedScript (B.first (s,0)) (fun x => B.first (req x)) (fun x => B.rest (req x))
    (fun on x ys => if on then busDeliver h p q keep x (B.decode (req x) ys) else zero _)

theorem Adapter.busScript_eq (q : ℕ) :
    B.busScript h s keep q =
      B.batchScript (bus (indexLabel h) p q) s keep (B.first (s,0)) := by
  unfold busScript
  simp only [Batch.routedScript_eq,busRequest_eq,busDeliver_eq]
  rfl

namespace Panel

def reader : Panel n u p d → Reader A d r l
  | .idle => ⟨B.first (s,0),[],[]⟩
  | .live q _ =>
    let b := B.busScript h s keep q
    ⟨B.first (s,0),b ++ Script.free (cross _ r l) ++ b,b⟩

theorem reader_eq (R : Panel n u p d) :
    R.reader h B s keep = Reader.build (R.face h keep mark) B s := by
  cases R with
  | idle => rfl
  | live q pins =>
    simp only [reader,Adapter.busScript_eq]
    rfl

omit [DecidableEq A] in
theorem finish_eq (R : Panel n u p d) :
    R.finish h = (R.face h keep mark).finish := by
  cases R with
  | idle => rfl
  | live q pins => exact funext fun x => funext (busEndpoints_eq h p q x)

def decode (R : Panel n u p d) (O : A → Word r) :
    Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  let f := R.reader h B s keep
  let t := Script.run f.read O
  ((t.1,t.2.1),fun x =>
    let y := t.2.2 true (ready d r l (x,zero d),f.home)
    R.finish h x y.1.1.2)

theorem decode_eq (R : Panel n u p d) (O : A → Word r) :
    R.decode h B s keep O = (Reader.build (R.face h keep mark) B s).decode (R.face h keep mark) O := by
  unfold decode
  rw [reader_eq h B s keep mark,finish_eq h keep mark]
  rfl

end Panel
end PathPrinting.Physical
