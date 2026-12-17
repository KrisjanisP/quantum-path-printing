module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PathPrinting.Hash

open scoped BigOperators

abbrev Bits (r : ℕ) := Fin r → ZMod 2
abbrev Seed (r : ℕ) := Bits (2*r-1) × Bits r

def toeplitz {r : ℕ} (a : Bits (2*r-1)) (x : Bits r) : Bits r :=
  fun i => ∑ j : Fin r, a ⟨i.val + (r-1-j.val), by omega⟩ * x j

def hash {r : ℕ} (s : Seed r) (x : Bits r) : Bits r :=
  s.2 + toeplitz s.1 x

def embed {r : ℕ} (j₀ : Fin r) (u : Bits r) : Bits (2*r-1) :=
  fun k => if h : r-1-j₀.val ≤ k.val ∧ k.val < (r-1-j₀.val)+r then
    u ⟨k.val - (r-1-j₀.val), by omega⟩ else 0

lemma toeplitz_add_left {r : ℕ} (a b : Bits (2*r-1)) (x : Bits r) :
    toeplitz (a+b) x = toeplitz a x + toeplitz b x := by
  funext i
  simp [toeplitz, add_mul, Finset.sum_add_distrib]

lemma toeplitz_sub_right {r : ℕ} (a : Bits (2*r-1)) (x y : Bits r) :
    toeplitz a (x-y) = toeplitz a x - toeplitz a y := by
  funext i
  simp [toeplitz, mul_sub, Finset.sum_sub_distrib]

lemma embed_toeplitz_injective {r : ℕ} (d : Bits r) (j₀ : Fin r)
    (hp : d j₀ ≠ 0) (hfirst : ∀ j : Fin r, j.val < j₀.val → d j = 0) :
    Function.Injective (fun u : Bits r => toeplitz (embed j₀ u) d) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro u v huv
  have hi : ∀ n : ℕ, ∀ i : Fin r, i.val = n → u i = v i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hin
      have hs : (∑ j : Fin r,
          (embed j₀ u ⟨i.val + (r-1-j.val), by omega⟩ -
           embed j₀ v ⟨i.val + (r-1-j.val), by omega⟩) * d j) = 0 := by
        rw [Finset.sum_congr rfl (fun j _ => sub_mul _ _ _), Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (congrFun huv i)
      have hz : ∀ j : Fin r, j ≠ j₀ →
          (embed j₀ u ⟨i.val + (r-1-j.val), by omega⟩ -
           embed j₀ v ⟨i.val + (r-1-j.val), by omega⟩) * d j = 0 := by
        intro j hj
        by_cases hjlt : j.val < j₀.val
        · simp [hfirst j hjlt]
        · have hjgt : j₀.val < j.val := by
            have : j.val ≠ j₀.val := by intro h; apply hj; exact Fin.ext h
            omega
          unfold embed
          split <;> rename_i hh
          · simp only at hh
            have hk : i.val + (r - 1 - j.val) - (r - 1 - j₀.val) < n := by omega
            have he := ih _ hk ⟨i.val + (r-1-j.val) - (r-1-j₀.val), by omega⟩ rfl
            simp only [he, sub_self, zero_mul]
          · simp
      rw [Finset.sum_eq_single j₀] at hs
      · have ho : r-1-j₀.val ≤ i.val+(r-1-j₀.val) ∧
            i.val+(r-1-j₀.val) < (r-1-j₀.val)+r := by omega
        simp only [embed, dite_eq_left ho] at hs
        have he : (⟨i.val + (r-1-j₀.val) - (r-1-j₀.val), by omega⟩ : Fin r) = i := by
          apply Fin.ext; simp
        rw [he] at hs
        exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hp)
      · intro j _ hj; exact hz j hj
      · simp
  funext i
  exact hi i.val i rfl

theorem toeplitz_surjective {r : ℕ} (d : Bits r) (hd : d ≠ 0) :
    Function.Surjective (fun a : Bits (2*r-1) => toeplitz a d) := by
  classical
  have hex : ∃ n : ℕ, ∃ h : n < r, d ⟨n, h⟩ ≠ 0 := by
    by_contra hn
    apply hd
    funext i
    by_contra h
    exact hn ⟨i.val, i.isLt, h⟩
  let j₀ : Fin r := ⟨Nat.find hex, (Nat.find_spec hex).choose⟩
  have hp : d j₀ ≠ 0 := (Nat.find_spec hex).choose_spec
  have hf : ∀ j : Fin r, j.val < j₀.val → d j = 0 := by
    intro j hj
    by_contra h
    exact (Nat.find_min hex hj) ⟨j.isLt, h⟩
  have hinj := embed_toeplitz_injective d j₀ hp hf
  have hsurj := (Finite.injective_iff_surjective).mp hinj
  intro z
  obtain ⟨u, hu⟩ := hsurj z
  exact ⟨embed j₀ u, hu⟩

theorem hash_pair_surjective {r : ℕ} (x y : Bits r) (hxy : x ≠ y) :
    Function.Surjective (fun s : Seed r => (hash s x, hash s y)) := by
  intro ⟨a, b⟩
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨t, ht⟩ := toeplitz_surjective (x-y) hd (a-b)
  refine ⟨(t, a - toeplitz t x), ?_⟩
  have ht' : toeplitz t x - toeplitz t y = a-b := by
    change toeplitz t (x-y) = a-b at ht
    rwa [toeplitz_sub_right] at ht
  change (a - toeplitz t x + toeplitz t x, a - toeplitz t x + toeplitz t y) = (a,b)
  apply Prod.ext
  · simp
  · dsimp
    calc
      a - toeplitz t x + toeplitz t y = a - (toeplitz t x - toeplitz t y) := by abel
      _ = a - (a - b) := by rw [ht']
      _ = b := by abel

lemma hash_add_seed {r : ℕ} (s t : Seed r) (x : Bits r) :
    hash (s+t) x = hash s x + hash t x := by
  change (s.2 + t.2) + toeplitz (s.1 + t.1) x = _
  rw [toeplitz_add_left]
  unfold hash
  abel

abbrev PairFiber {r : ℕ} (x y : Bits r) (z : Bits r × Bits r) :=
  {s : Seed r // (hash s x, hash s y) = z}

noncomputable def pairFiberEquiv {r : ℕ} (x y : Bits r) (hxy : x ≠ y)
    (a b : Bits r × Bits r) : PairFiber x y a ≃ PairFiber x y b := by
  let t := Classical.choose (hash_pair_surjective x y hxy (b-a))
  have ht := Classical.choose_spec (hash_pair_surjective x y hxy (b-a))
  have htx : hash t x = b.1-a.1 := congrArg Prod.fst ht
  have hty : hash t y = b.2-a.2 := congrArg Prod.snd ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have hx : hash s.1 x = a.1 := congrArg Prod.fst s.2
    have hy : hash s.1 y = a.2 := congrArg Prod.snd s.2
    refine ⟨s.1+t, ?_⟩
    apply Prod.ext
    · change hash (s.1+t) x = b.1
      rw [hash_add_seed, hx, htx]
      abel
    · change hash (s.1+t) y = b.2
      rw [hash_add_seed, hy, hty]
      abel
  · intro s
    have hx : hash s.1 x = b.1 := congrArg Prod.fst s.2
    have hy : hash s.1 y = b.2 := congrArg Prod.snd s.2
    refine ⟨s.1-t, ?_⟩
    have he : s.1-t + t = s.1 := sub_add_cancel _ _
    apply Prod.ext
    · change hash (s.1-t) x = a.1
      have hh := congrArg (fun z => hash z x) he
      rw [hash_add_seed, hx, htx] at hh
      calc
        hash (s.1-t) x = b.1 - (b.1-a.1) := eq_sub_of_add_eq hh
        _ = a.1 := by abel
    · change hash (s.1-t) y = a.2
      have hh := congrArg (fun z => hash z y) he
      rw [hash_add_seed, hy, hty] at hh
      calc
        hash (s.1-t) y = b.2 - (b.2-a.2) := eq_sub_of_add_eq hh
        _ = a.2 := by abel
  · intro s
    apply Subtype.ext
    exact add_sub_cancel_right _ _
  · intro s
    apply Subtype.ext
    exact sub_add_cancel _ _

theorem pairFiber_card_eq {r : ℕ} (x y : Bits r) (hxy : x ≠ y)
    (a b : Bits r × Bits r) :
    Nat.card (PairFiber x y a) = Nat.card (PairFiber x y b) :=
  Nat.card_congr (pairFiberEquiv x y hxy a b)

theorem pairFiber_card {r : ℕ} (x y : Bits r) (hxy : x ≠ y)
    (a : Bits r × Bits r) : Nat.card (PairFiber x y a) = 2^(r-1) := by
  classical
  have hr : 0 < r := by
    by_contra hn
    have hz : r = 0 := by omega
    apply hxy
    funext i
    have := i.isLt
    omega
  let f : Seed r → Bits r × Bits r := fun s => (hash s x, hash s y)
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  have hc : ∀ b : Bits r × Bits r,
      Fintype.card (PairFiber x y b) = Fintype.card (PairFiber x y a) := by
    intro b
    simpa only [Nat.card_eq_fintype_card] using pairFiber_card_eq x y hxy b a
  change (∑ b : Bits r × Bits r, Fintype.card (PairFiber x y b)) =
    Fintype.card (Seed r) at he
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hbits : Fintype.card (Bits r) = 2^r := by
    simp [ZMod.card]
  have hseed : Fintype.card (Seed r) = 2^((2*r-1)+r) := by
    simp [Fintype.card_prod, ZMod.card, ← Nat.pow_add]
  rw [Fintype.card_prod, hbits, hseed] at he
  have hn : (2*r-1)+r = (r+r)+(r-1) := by omega
  rw [hn, Nat.pow_add, Nat.pow_add] at he
  have hc' : Fintype.card (PairFiber x y a) = 2^(r-1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) he
  simpa only [Nat.card_eq_fintype_card] using hc'

theorem seed_card (r : ℕ) (hr : 0 < r) : Nat.card (Seed r) = 2^(3*r-1) := by
  have hn : (2*r-1)+r = 3*r-1 := by omega
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, ZMod.card, ← Nat.pow_add, hn]

end PathPrinting.Hash
