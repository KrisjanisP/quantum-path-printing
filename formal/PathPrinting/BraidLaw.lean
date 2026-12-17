module

public import PathPrinting.BraidPath
public import PathPrinting.BraidCost
public import PathPrinting.BraidScale

@[expose] public section
namespace PathPrinting.Hidden
open Physical Adversary
variable {n K r q m T : ℕ} {hk : K < n}
    {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

namespace Braid

theorem setup (b : Rail.Chart hk r q) (hq : 0 < q) {e : ℕ} (he : q+1 = 12*m+e) :
    Nonempty (Setup r q m) := by
  obtain ⟨x,hx⟩ := Parity.blank_exists r hq (by decide : 0 < 1)
  let w := home b.hr
  exact ⟨⟨b.hr,e,he,fun j => Classical.choice (shuffle_exists b.hr b.depth j),
    Parity.plant x w ⟨0,hq⟩,Parity.plant_full hx w _⟩⟩

theorem Setup.quantum (c : Setup r q m) (b : Rail.Chart hk r q) (hm : 0 < m)
    (d : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)))
    (h : PrintsMatrix hk (d.Wins T)) : (r:ℝ)*m*Real.sqrt m ≤ 1296*T := by
  have hr := c.hr
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Names hk c.hr q) := ⟨⟨b.f,b.start,b.finish⟩⟩
  obtain ⟨a,hw,hne⟩ := c.answer b h
  have ht := tariff_bound (c.tariff hk) (by positivity) a hne d hw
  simp only [Pick,Arms,Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul_self (by positivity)] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)*r*m)
  linarith only [ht]

end Braid

/-- Equal-length arms give a regular pairing on labelled forests.
The choices are two leaf labels and two independent cut parameters. -/
theorem short_matrix_quantum (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)
    (hn : 64*K ≤ n) (d : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)))
    (h : PrintsMatrix hk (d.Wins T)) : (n:ℝ)*Real.sqrt K ≤ 6967296*T := by
  obtain ⟨r,q,l,m,e,hr,hq,hm,hl,hlen,hsize,he,hnr,hkm⟩ := Braid.dimensions hK hlog hn
  obtain ⟨b⟩ := Rail.chart_exists hk hr hl hlen hsize
  obtain ⟨c⟩ := Braid.setup b hq he
  exact Braid.scale hnr hkm (c.quantum b hm d h)

end PathPrinting.Hidden
