module

public import PathPrinting.LongPort
public import PathPrinting.LongDegree

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Physical Forest

variable {n K m b p D : ℕ} {G : SimpleGraph (Fin n)}

def Packed (L : Lists G p) : Prop :=
  ∀ u i, (L.neighbor u i).isSome = true ↔ i.val < ports G u

def Padded (P : Ports G p) (D : ℕ) : Prop :=
  ∀ u i, D ≤ i.val → P.ask u i = none

theorem packed_of_lt (L : Lists G p) (h : ∀ u v, G.Adj u v → (L.atPort u v).val < ports G u) :
    Packed L := by
  classical
  intro u i
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨ha,rfl⟩ := (L.spec u i v).mp hv
    exact h u v ha
  · intro hi
    let f : G.neighborSet u → Fin (ports G u) :=
      fun v => ⟨(L.atPort u v).val,h u v v.property⟩
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun v w e => Subtype.ext (L.ports.unique v.property w.property
        (Fin.ext (congrArg (Fin.val (n := ports G u)) e))),?_⟩
      rw [SimpleGraph.card_neighborSet_eq_degree,Fintype.card_fin,ports_eq_degree]
    obtain ⟨v,hv⟩ := hf.2 ⟨i.val,hi⟩
    exact ⟨v,(L.spec u i v).mpr ⟨v.property,Fin.ext
      (congrArg (Fin.val (n := ports G u)) hv.symm)⟩⟩

variable (hk : K < n) (hm : 4*m ≤ K) (hK : 0 < K)

include hK in
theorem packed (x : Tape m 1) :
    Packed (wiring hk hm (by decide : 0 < 1) (by decide : 1 < 2^2) x).lists := by
  apply packed_of_lt
  intro u v ha
  change slot K x u v < ports (graph hk hm x) u
  rw [graph_degree hk hm hK]
  have hu := (graph_adj.mp ha).1
  have h₀ : oddLink u.val v.val → u.val ≠ 0 := by
    intro he hu'
    have := ha.ne
    apply this
    apply Fin.ext
    unfold oddLink at he
    omega
  unfold slot deg
  split
  · next ho => have := h₀ ho; split_ifs <;> omega
  · split_ifs <;> omega

theorem padded (x : Tape m b) (hb : 0 < b) (hw : b < 2^p) (hd : b < D) :
    Padded (wiring hk hm hb hw x) D :=
  fun u i hi => wiring_pad hk hm hb hw x u i (hd.trans_le hi)

/-- In both models the degree is available at its own address. In the
reciprocal model the unpadded capacity D is public and the answer includes
the reverse slot. The padded tail is part of the address space. -/
abbrev Request (n p : ℕ) := Fin n ⊕ Fin n × Fin (2^p)
abbrev Reply (n p : ℕ) := ℕ ⊕ Option (Fin n × Fin (2^p))
abbrev Neighbor (n : ℕ) := ℕ ⊕ Option (Fin n)

def slots (P : Ports G p) : Request n p → Reply n p
  | .inl u => .inl (ports G u)
  | .inr (u,i) => .inr (P.ask u i)

def lists (L : Lists G p) : Request n p → Neighbor n
  | .inl u => .inl (ports G u)
  | .inr (u,i) => .inr (L.neighbor u i)

def slots_local (hb : 0 < b) (hw : b < 2^p) :
    Local (fun x : Tape m b => slots (wiring hk hm hb hw x)) where
  site
    | .inl _ => none
    | .inr (u,i) => address m b u.val i.val
  agree := by
    rintro x y (u|⟨u,i⟩) he
    · simp only [slots,graph_degree hk hm hK]
    · exact congrArg Sum.inr (wiring_local hk hm hb hw u i x y he)

def lists_local (hb : 0 < b) (hw : b < 2^p) :
    Local (fun x : Tape m b => lists (wiring hk hm hb hw x).lists) where
  site := (slots_local hk hm hK hb hw).site
  agree := by
    intro x y r he
    have h := (slots_local hk hm hK hb hw).agree x y r he
    cases r with
    | inl u => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr a => exact congrArg Sum.inr (congrArg (Option.map Prod.fst) (Sum.inr.inj h))

def Instance (G : SimpleGraph (Fin n)) (s t : Fin n) (K : ℕ) : Prop :=
  G.IsAcyclic ∧ (∀ u, ports G u ≤ 3) ∧ s ≠ t ∧ G.Reachable s t ∧ G.dist s t = K

include hK in
theorem instance_graph (x : Tape m b) : Instance (graph hk hm x) (first hk) (last hk) K := by
  let f := order (hm.trans hk.le) x
  have hs : (f (first hk)).val = 0 := pos_first x
  have ht : (f (last hk)).val = K := pos_tail x hm
  obtain ⟨p,_⟩ := chain_path f hs ht
  refine ⟨chain_acyclic K f,fun u => ?_,fun e => ?_,p.reachable,chain_dist f hs ht⟩
  · rw [graph_degree hk hm hK]
    unfold deg
    split_ifs <;> decide
  · rw [e,ht] at hs
    omega

end PathPrinting.Hidden
