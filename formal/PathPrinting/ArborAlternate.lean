module

public import PathPrinting.ArborGuarded

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader
open Ripple Bits

abbrev Pulse (d r l : ℕ) := Counts × (Bool → Field d r l → Field d r l)

variable {d r l b k W : ℕ} (t : Pulse d r l)

def Pulse.series (b : ℕ) : ℕ → Counts × (Bool → Slice b d r l → Slice b d r l)
  | 0 => (0,fun _ => id)
  | i+1 =>
    let u := series b i
    (u.1 + t.1,fun e x y => t.2 (e && y.2.2) (u.2 e x y))

def Pulse.enter (k : ℕ) (g : Stage b) :
    Counts × (Bank b (k+1) (Field d r l) → Bool → Bool → Bank b k (Field d r l)) :=
  let u := t.series b g.turns
  (u.1,fun x e q a f =>
    let v := x e (Fin.cons (a ^^ (e && !q)) f)
    if e then fun z => mark g.tag (fun w =>
      rotate g.rotations (g.test.wave (u.2 true
        (g.test.wave (rotate g.rotations (v (Fin.cons w z))))))) q
    else fun z => u.2 false (v (Fin.cons q z)))

def Pulse.chain (h : width b ≤ W) : {k : ℕ} → Chain b k → Duo 7 W →
    Duo 7 W × Counts × (Bank b k (Field d r l) → Bank b k (Field d r l))
  | _, .nil, m => (m,0,id)
  | i+1, .next q p, m =>
    let m' := (q.code.wide h).run m
    let a := (wordAt (view h m' q.out) 1).toNat
    let g := t.enter i (stage b a i)
    let u := chain h p m'
    (u.1,g.1 + u.2.1,fun x => leave (fun e l => u.2.2 (g.2 x e l)))

def Pulse.drive (D : Driver b k) (h : width b ≤ W) (m : Duo 7 W) :=
  t.chain h D.phases ((D.load.wide h).run m)

variable {p : ℕ} {A V : Type} (R : Reader A d r l) (H : Head V p d) (O : A → Word r)

private theorem Pulse.series_eq (b i : ℕ) :
    Pulse.series (R.turn H O) b i = R.series H O b i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Pulse.series,Reader.series,ih]

private theorem Pulse.enter_eq (k : ℕ) (g : Stage b) :
    Pulse.enter (R.turn H O) k g = R.enter H O k g := by
  simp only [Pulse.enter,Reader.enter,Pulse.series_eq]

private theorem Pulse.chain_eq (h : width b ≤ W) (c : Chain b k) (m : Duo 7 W) :
    Pulse.chain (R.turn H O) h c m = R.chain H O h c m := by
  induction c generalizing m with
  | nil => rfl
  | next q rest ih => simp only [Pulse.chain,Reader.chain,Pulse.enter_eq,ih]

theorem Pulse.drive_eq {d r l p b k W : ℕ} {A V : Type}
    (R : Reader A d r l) (H : Head V p d) (O : A → Word r)
    (D : Bits.Driver b k) (h : Bits.width b ≤ W) (m : Bits.Duo 7 W) :
    Pulse.drive (R.turn H O) D h m = R.drive H O D h m :=
  Pulse.chain_eq R H O h D.phases ((D.load.wide h).run m)

end PathPrinting.Physical.Reader
