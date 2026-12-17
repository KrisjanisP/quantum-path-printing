module

public import PathPrinting.ParityCost
public import PathPrinting.ParityPair

@[expose] public section
namespace PathPrinting.Hidden.Parity
open Adversary
variable {r q b T : ℕ} {I A R : Type} {O : Board r q b → I → A}

theorem Access.tariff (p : Access O) :
    Tariff (fun x : Input r q b => O x.val.1) (rival r q b)
      (fun z i => charge z.1.val.2 (p.site i) z.2) (2*r*(q*b)*b) (r*b) := by
  refine ⟨fun _ _ => charge_nonneg _ _ _,fun x i => charge_sum x.val.2 (p.site i),?_⟩
  intro z i h
  obtain ⟨⟨w,k⟩,hs,hh⟩ := different_site p h
  rw [hs]
  change peek (z.1.val.1 w) k ≠ peek ((rival r q b z).1.val.1 w) k at hh
  by_cases hw : w = z.1.val.2
  · subst w
    rw [rival_at] at hh
    exact charge_product _ _ _ _ _ _ _ hh
  by_cases hv : w = other z.1.val.2 z.2.1
  · subst w
    rw [rival_other] at hh
    have he := (direct_site q b).product (z.1.val.1 (other z.1.val.2 z.2.1), z.2.2.2) k hh
    change (b:ℝ) ≤ rate z.2.2.2 (some k) *
      rate (old (z.1.val.1 (other z.1.val.2 z.2.1),z.2.2.2)) (some k) at he
    change _ ≤ charge z.1.val.2 _ z.2 * charge (other z.1.val.2 z.2.1) _
      (z.1.val.2.2,old (z.1.val.1 (other z.1.val.2 z.2.1),z.2.2.2),old (z.1.val.1 z.1.val.2,z.2.2.1))
    simp only [charge,Option.map_some,Option.some.injEq,other_ne,eq_self,↓reduceIte,Nat.cast_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  exact (hh (by rw [rival_else z w hw hv])).elim

theorem quantum {H J : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (p : Access O) (hr : 0 < r) (hq : 0 < q) (hb : 0 < b)
    {answer : Board r q b → R} (ha : Reveals answer) (c : Circuit I A H J R)
    (h : ∀ x w, Full x w → c.Wins T (O x) (answer x)) :
    (q:ℝ)*Real.sqrt ((r*b:ℕ):ℝ) ≤ 72*T := by
  have : Nonempty (Input r q b) := inhabited hr hq hb
  have : Nonempty (Draw r q b) := ⟨⟨⟨0,hr⟩,(⟨0,hq⟩,⟨0,hb⟩),⟨0,hq⟩,⟨0,hb⟩⟩⟩
  have ht := tariff_bound p.tariff (Nat.mul_pos hr hb) (fun x => answer x.val.1)
    (fun z => ha _ _ _ _ z.1.property (rival r q b z).1.property (other_ne _ _).symm)
    c (fun x => h _ _ x.property)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)*(q*b)*b)
  linarith

end PathPrinting.Hidden.Parity
