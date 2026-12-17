module

public import PathPrinting.BraidMap

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Braid.Setup
open Rail
variable {r q m n : ℕ} (c : Setup r q m)

def place (v : Cell r) (h : v.2 < q+1) : Point r q n :=
  spot c.x (home c.hr) v.1.1 v.1.2 ⟨v.2,h⟩

def read : Point r q n → Cell r
  | .inr (.inl k) =>
    let z := (tracks c.x (home c.hr)).symm k
    ((z.1,z.2.1),z.2.2.val)
  | _ => ((false,home c.hr),0)

theorem read_place (v : Cell r) (h : v.2 < q+1) :
    c.read (c.place (n := n) v h) = v := by simp [place,spot,read]

/-- Track the location of an old vertex in the new labelling. -/
def carry (p : Pick r m) : Point r q n → Point r q n
  | .inl (s,i) => hub s ((c.heap p.1 s).node i)
  | .inr (.inl k) =>
    let z := (tracks c.x (home c.hr)).symm k
    c.place (c.shift p (z.1,z.2.1) z.2.2.val) (c.shift_lt _ _ _ z.2.2.isLt)
  | .inr (.inr u) => .inr (.inr u)

theorem carry_place (p : Pick r m) (v : Cell r) (h : v.2 < q+1) :
    c.carry p (c.place (n := n) v h) =
      c.place (c.shift p v.1 v.2) (c.shift_lt _ _ _ h) := by
  simp [carry,place,spot]

theorem carry_back (p : Pick r m) (u : Point r q n) :
    c.carry (inverse p) (c.carry p u) = u := by
  rcases u with ⟨s,i⟩|k|u
  · exact congrArg (hub s) ((c.heap p.1 s).node_twice i)
  · obtain ⟨⟨s,i,j⟩,rfl⟩ := (tracks c.x (home c.hr)).surjective k
    let v : Cell r := ((s,i),j.val)
    change c.carry (inverse p) (c.carry p (c.place v j.isLt)) = c.place v j.isLt
    simp only [c.carry_place,c.shift_back p v.1 v.2 j.isLt]
  · rfl

theorem carry_root (p : Pick r m) (s : Bool) :
    c.carry (n := n) p (root c.hr s) = root c.hr s :=
  congrArg (hub s) (Fin.ext (c.heap p.1 s).fixed)

def perm (p : Pick r m) : Equiv.Perm (Point r q n) :=
  ⟨c.carry p,c.carry (inverse p),c.carry_back p,c.carry_back (inverse p)⟩

end PathPrinting.Hidden.Braid.Setup
