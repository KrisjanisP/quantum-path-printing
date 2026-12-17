module

public import PathPrinting.PortWave
public import PathPrinting.AddressBus

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical

variable {V A : Type} {G : SimpleGraph V} {u p r l : ℕ}

def jack (label : V ↪ Word u) (B : Adapter V A p r l) (O : A → Word r)
    (x : V) (i : Fin (2^p)) : (ℕ × ℕ) × Option V :=
  let enc := bus label p 0
  let t := B.scanPorts O enc x (fun _ _ => true) (B.first (x,0))
  (t.1,(t.2 (enc (x,.inl i))).map (fun z => z.2.1))

theorem jack_eq (label : V ↪ Word u) {B : Adapter V A p r l} {O : A → Word r}
    {P : Ports G p} (hb : B.Supplies O P) (x : V) (i : Fin (2^p)) :
    jack label B O x i = ((2*(l+1),4*(l+1)+1),slotFetch P x i) := by
  classical
  let enc := bus label p 0
  let t := B.scanPorts O enc x (fun _ _ => true) (B.first (x,0))
  change (t.1,(t.2 (enc (x,.inl i))).map (fun z => z.2.1)) = _
  dsimp only [t]
  rw [Adapter.scanPorts_eq]
  apply congrArg ((2*(l+1),4*(l+1)+1), ·)
  have hk : Adapter.Keeps G G (fun _ _ => true) := by
    intro _ _ ha
    simp [ha]
  change (packet enc (enc (x,.inl i))
    ((B.batch enc x (fun _ _ => true) true).run O
      (ready _ r l (enc (x,.inl i),zero _))).1.2).map
    (fun z => z.2.1) = slotFetch P x i
  rw [hb.query enc x hk]
  change (packet enc (enc (x,.inl i))
    (xorWord (zero _) (P.reciprocal G enc (enc (x,.inl i))))).map
    (fun z => z.2.1) = slotFetch P x i
  rw [xor_empty, Ports.reciprocal, enc.injective.extend_apply]
  cases he : P.ask x i with
  | none => simp [Ports.route, he, packet, slotFetch]
  | some z =>
    rcases z with ⟨y,j⟩
    have ha := ((P.spec x i y j).mp he).1
    have hn : enc (x,.inl i) ≠ enc (y,.inl j) :=
      fun h => ha.ne (congrArg Prod.fst (enc.injective h))
    simp [Ports.route, he, ha, packet, hn, Adapter.parse, enc.injective.extend_apply,
      slotFetch]

end PathPrinting.Electrical.Beam
