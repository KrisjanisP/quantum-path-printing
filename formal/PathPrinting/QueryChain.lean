module

public import PathPrinting.QueryTurn
public import PathPrinting.WireTape

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader
open Ripple Bits
variable {V A : Type} {d r l p b k W : ℕ}
  (R : Reader A d r l) (H : Head V p d) (O : A → Word r)

abbrev Slice (b d r l : ℕ) := Label b → Field d r l

/-- Every spectator slice goes through the same list. Even a disabled
stage runs the XOR gates, with only the local maps controlled. -/
def series (b : ℕ) : ℕ → Counts × (Bool → Slice b d r l → Slice b d r l)
  | 0 => (0,fun _ => id)
  | i+1 =>
    let t := series b i
    let g := R.turn H O
    (t.1 + g.1,fun e x y => g.2 (e && y.2.2) (t.2 e x y))

def enter (k : ℕ) (g : Stage b) :
    Counts × (Bank b (k+1) (Field d r l) → Bool → Bool → Bank b k (Field d r l)) :=
  let t := R.series H O b g.turns
  (t.1,fun x e q a f =>
    let v := x e (Fin.cons (a ^^ (e && !q)) f)
    if e then fun z => mark g.tag (fun w =>
      rotate g.rotations (g.test.wave (t.2 true
        (g.test.wave (rotate g.rotations (v (Fin.cons w z))))))) q
    else fun z => t.2 false (v (Fin.cons q z)))

/-- Each scheduled turn runs one instrumented script. The pair counts
ordinary XORs and register-wide local permutations, without retaining a
log or multiplying by the number of coherent control sectors. -/
def chain (h : width b ≤ W) : {k : ℕ} → Chain b k → Duo 7 W →
    Duo 7 W × Counts × (Bank b k (Field d r l) → Bank b k (Field d r l))
  | _, .nil, m => (m,0,id)
  | i+1, .next q p, m =>
    let m' := (q.code.wide h).run m
    let a := (wordAt (view h m' q.out) 1).toNat
    let g := R.enter H O i (stage b a i)
    let t := chain h p m'
    (t.1,g.1 + t.2.1,fun x => leave (fun e l => t.2.2 (g.2 x e l)))

def drive (D : Driver b k) (h : width b ≤ W) (m : Duo 7 W) :=
  R.chain H O h D.phases ((D.load.wide h).run m)

variable {R H} {B : Adapter V A p r l} {s : V} (hr : R.Fits H B s)
include hr

theorem Fits.series (b i : ℕ) :
    (R.series H O b i).1 = i • shiftCost H l ∧
      ∀ e x, (R.series H O b i).2 e x =
        if e then Ripple.pulses (H.step B O s) i x else x := by
  induction i with
  | zero =>
    refine ⟨by simp [Reader.series],?_⟩
    intro e x
    cases e <;> rfl
  | succ i ih =>
    refine ⟨by simp only [Reader.series,ih.1,(hr.costs O).1,succ_nsmul],?_⟩
    intro e x
    funext y
    cases e <;> simp only [Reader.series,hr.turn O,ih.2,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,↓reduceIte,pulses,Ripple.control]

theorem Fits.enter (k : ℕ) (g : Stage b) :
    (R.enter H O k g).1 = g.turns • shiftCost H l ∧
      (R.enter H O k g).2 = g.enter (H.step B O s) := by
  obtain ⟨hc,he⟩ := hr.series O b g.turns
  refine ⟨hc,?_⟩
  funext x e q a f
  cases e <;> simp only [Reader.enter,he,Stage.enter,Bool.false_eq_true,↓reduceIte]
  rfl

theorem Fits.chain (h : width b ≤ W) (p : Chain b k) (m : Duo 7 W) :
    let t := R.chain H O h p m
    let y := p.wired h (H.step B O s) m
    t.1 = y.1 ∧ t.2.1 = y.2.1.turns • shiftCost H l ∧ t.2.2 = y.2.2 := by
  induction p generalizing m with
  | nil => simp [Reader.chain,Chain.wired,Ripple.total]
  | @next i q p ih =>
    let m' := (q.code.wide h).run m
    let a := (wordAt (view h m' q.out) 1).toNat
    obtain ⟨hc,he⟩ := hr.enter O i (stage b a i)
    obtain ⟨hm,ht,hg⟩ := ih m'
    dsimp only [a,m'] at hc he hm ht hg
    simp only [Reader.chain,Chain.wired,hm,hc,ht,hg,he,Stage.bill,add_nsmul,
      and_self]

theorem Fits.drive (D : Driver b k) (h : width b ≤ W) (m : Duo 7 W) :
    let t := R.drive H O D h m
    let y := D.wired h (H.step B O s) m
    t.1 = y.1 ∧ t.2.1 = y.2.1.turns • shiftCost H l ∧ t.2.2 = y.2.2 :=
  hr.chain O h D.phases ((D.load.wide h).run m)

end PathPrinting.Physical.Reader
