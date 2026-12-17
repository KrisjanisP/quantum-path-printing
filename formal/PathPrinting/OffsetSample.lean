module

public import PathPrinting.OffsetSignal
public import PathPrinting.OffsetJack

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Schedule
open scoped GraphFlow

variable {V A X : Type} [Fintype V] {G : SimpleGraph V} {p l r u w : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} {μ : PMF X}

abbrev Menu (P : Ports G p) (z : Bounds) := stock (Socket.ports P) (fun _ => 2^p) z
abbrev measure (P : Ports G p) := Mounted.observer (Socket.ports P) (fun _ => 2^p)

namespace Bench
variable (b : Bench P B O u) {z : Bounds}

/-- Case analysis is on operation data, even when two operands have
identical ticket prices and reply distributions. -/
def issue : {X : Type} → {μ : PMF X} → {w : ℕ} →
    (Menu P z).Item X μ w → DriverMeter × PMF X
  | _,_,_,.inl ⟨.probe C D _ x y q i,t⟩ =>
    b.read t.cuts (tick_ge _) (probe_law P D q x y C i)
  | _,_,_,.inl ⟨.edge C D _ x y q i,t⟩ =>
    b.read t.cuts (tick_ge _) (edge_law P D q x y C i)
  | _,_,_,.inl ⟨.flip,_⟩ => (⟨0,1,0,0,0,0⟩,Forest.uniformSymbol Bool)
  | _,_,_,.inr (.sample _ C hc x y _ q t) =>
    b.read t.cuts (tick_ge _) (sample_law P t.cuts.le q x y C hc)
  | _,_,_,.inr (.verify x i) =>
    let t := jack b.label B O x i
    (⟨0,0,0,t.1.1,t.1.2,1⟩,PMF.pure t.2)

theorem issue_eq (op : (Menu P z).Item X μ w) :
    (b.issue op).2 = μ ∧ ((b.issue op).1.turns,(b.issue op).1.units) = Shot.counters w := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  · simp [issue,read_eq,Shot.walk_counters (tick_ge _),DriverMeter.units]
  · simp [issue,read_eq,Shot.walk_counters (tick_ge _),DriverMeter.units]
  · exact ⟨rfl,rfl⟩
  · simp [issue,read_eq,Shot.walk_counters (tick_ge _),DriverMeter.units]
  · rw [issue,jack_eq _ b.supplied]
    exact ⟨rfl,rfl⟩

theorem issue_valid (op : (Menu P z).Item X μ w) : DriverMeter.Valid l (b.issue op).1 := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  · exact b.read_valid t.cuts (tick_ge _) (probe_law P D q x y C i)
  · exact b.read_valid t.cuts (tick_ge _) (edge_law P D q x y C i)
  · simp [DriverMeter.Valid,issue]
  · exact b.read_valid t.cuts (tick_ge _) (sample_law P t.cuts.le q x y C hc)
  · simp [DriverMeter.Valid,issue,jack_eq _ b.supplied]

def kit (z : Bounds) : DriverKit (Menu P z) (measure P) l where
  run := b.issue
  exact_read op := by
    rw [(b.issue_eq op).1,(b.issue_eq op).2]
    rfl
  valid := b.issue_valid

end Bench
end PathPrinting.Electrical.Beam
