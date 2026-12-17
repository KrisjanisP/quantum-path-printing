module

public import PathPrinting.SortRow
public import PathPrinting.TableLists

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
open Balls.Table
variable {n : ℕ}

abbrev Cell (n : ℕ) := Option (Fin (n+1))
abbrev Buffer (n : ℕ) := Vector (Cell n) n

/-- No displaced index means we are still comparing. Once we displace
one, shift the rest by one cell without calling the comparator again.
Return the buffer, comparison count and number of visited cells. -/
def sweep (cmp : ℕ → ℕ → Bool) (x : Fin (n+1)) :
    (k : ℕ) → k ≤ n → Buffer n → Cell n → Fin (n+1) → Buffer n × Fin (n+1) × Fin (n+1)
  | 0, _, b, _, c => (b,c,⟨n,by omega⟩)
  | k+1, hk, b, hold, c =>
    let i := n-(k+1)
    have hi : i < n := by omega
    match b[i] with
    | none => (b.set i (some (hold.getD x)),c,⟨i+1,by omega⟩)
    | some y =>
      match hold with
      | some a => sweep cmp x k (by omega) (b.set i (some a)) (some y) c
      | none =>
        let next := capNat n (c.val+1)
        if cmp x.val y.val then sweep cmp x k (by omega) (b.set i (some x)) (some y) next
        else sweep cmp x k (by omega) b none next

def insert (cmp : ℕ → ℕ → Bool) (x : Fin n) (b : Buffer n) :=
  sweep cmp x.castSucc n le_rfl b none 0

def Matches (b : Buffer n) (l : List ℕ) :=
  ∀ (i : ℕ) (hi : i < n), b[i] = l[i]?.map (capNat n)

private def MatchesFrom (b : Buffer n) (i : ℕ) (l : List ℕ) :=
  ∀ (j : ℕ) (hj : i + j < n), b[i + j] = l[j]?.map (capNat n)

private def remaining (cmp : ℕ → ℕ → Bool) (x : Fin (n+1)) (hold : Cell n)
    (l : List ℕ) : List ℕ × ℕ :=
  match hold with
  | none => place cmp x.val l
  | some a => (a.val :: l, 0)

private theorem capNat_fin (a : Fin (n+1)) : capNat n a.val = a := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ a.isLt)

private theorem sweep_spec (cmp : ℕ → ℕ → Bool) (x : Fin (n+1))
    (k : ℕ) (hk : k ≤ n) (b : Buffer n) (hold : Cell n) (c : Fin (n+1))
    (l : List ℕ) (h : MatchesFrom b (n-k) l) (hl : l.length < k)
    (hv : ∀ y ∈ l, y < n) (hc : c.val ≤ n-k) :
    let i := n-k
    let p := sweep cmp x k hk b hold c
    let q := remaining cmp x hold l
    (∀ (j : ℕ) (hj : j < n), j < i → p.1[j] = b[j]) ∧
      MatchesFrom p.1 i q.1 ∧ p.2.1.val = c.val + q.2 ∧
      p.2.2.val = i + l.length + 1 := by
  induction k generalizing b hold c l with
  | zero => omega
  | succ k ih =>
    let i := n-(k+1)
    have hi : i < n := by dsimp [i]; omega
    have hi' : n-k = i+1 := by dsimp [i]; omega
    change MatchesFrom b i l at h
    change c.val ≤ i at hc
    have hhead := h 0 (by simpa using hi)
    simp only [Nat.add_zero] at hhead
    have setAway (v : Cell n) (j : ℕ) (hj : j < n) (hne : j ≠ i) :
        (b.set i v hi)[j] = b[j] :=
      Vector.getElem_set_ne hi hj hne.symm
    dsimp only
    rw [sweep.eq_2]
    cases l with
    | nil =>
      have hnil : b[i] = none := by simpa using hhead
      change (b[n-(k+1)] = none) at hnil
      have hq : remaining cmp x hold [] = ([(hold.getD x).val], 0) := by
        cases hold <;> rfl
      rw [hnil, hq]
      refine ⟨fun j hj hji => setAway _ j hj (by omega), ?_, rfl, rfl⟩
      intro j hj
      cases j with
      | zero => simp [Vector.getElem_set_self, capNat_fin]
      | succ j =>
        rw [setAway _ _ hj (by omega)]
        simpa using h (j+1) hj
    | cons y ys =>
      have hy : y < n := hv y (by simp)
      have hys : ∀ z ∈ ys, z < n := fun z hz => hv z (List.mem_cons_of_mem _ hz)
      have hly : ys.length < k := by simp only [List.length_cons] at hl; omega
      have hcell : b[n-(k+1)] = some (capNat n y) := by simpa [i] using hhead
      have hyval : (capNat n y).val = y := min_eq_left (Nat.le_of_lt hy)
      have nextVal : (capNat n (c.val+1)).val = c.val+1 :=
        min_eq_left (by omega)
      have advance (b' : Buffer n)
          (hb' : ∀ (j : ℕ) (hj : j < n), j ≠ i → b'[j] = b[j])
          (a : ℕ) (ha : b'[i] = some (capNat n a)) (hold' : Cell n)
          (c' : Fin (n+1)) (hc' : c'.val ≤ i+1) :
          let p := sweep cmp x k (by omega) b' hold' c'
          let q := remaining cmp x hold' ys
          (∀ (j : ℕ) (hj : j < n), j < i → p.1[j] = b[j]) ∧
            MatchesFrom p.1 i (a :: q.1) ∧ p.2.1.val = c'.val + q.2 ∧
            p.2.2.val = i + (y :: ys).length + 1 := by
        have ht : MatchesFrom b' (i+1) ys := by
          intro j hj
          have he : i+1+j = i+(j+1) := by omega
          rw [hb' _ _ (by omega)]
          simpa only [← he, List.getElem?_cons_succ] using h (j+1) (by omega)
        have hs := ih (by omega) b' hold' c' ys (by rwa [hi']) hly hys (by rwa [hi'])
        dsimp only at hs ⊢
        rw [hi'] at hs
        obtain ⟨hp, ht', hcost, hvis⟩ := hs
        refine ⟨fun j hj hji => (hp j hj (by omega)).trans (hb' j hj (by omega)),
          ?_, hcost, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            simpa using (hp i hi (by omega)).trans ha
          | succ j =>
            have he : i+(j+1) = i+1+j := by omega
            simpa only [he, List.getElem?_cons_succ] using ht' j (by omega)
        · simp only [List.length_cons]
          omega
      rw [hcell]
      cases hold with
      | some a =>
        have hs := advance (b.set i (some a) hi) (setAway _) a.val
          (by simp [Vector.getElem_set_self, capNat_fin]) (some (capNat n y)) c (by omega)
        simpa [remaining, hyval] using hs
      | none =>
        simp only [hyval]
        by_cases hcmp : cmp x.val y = true
        · have hs := advance (b.set i (some x) hi) (setAway _) x.val
            (by simp [Vector.getElem_set_self, capNat_fin]) (some (capNat n y))
            (capNat n (c.val+1)) (by rw [nextVal]; omega)
          simpa [remaining, place, hcmp, hyval, nextVal] using hs
        · have hs := advance b (fun _ _ _ => rfl) y hcell none
            (capNat n (c.val+1)) (by rw [nextVal]; omega)
          simpa [remaining, place, hcmp, nextVal, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hs

/-- A packed input with one vacancy is sufficient, for every comparator. -/
theorem insert_spec (cmp : ℕ → ℕ → Bool) (x : Fin n) (b : Buffer n) (l : List ℕ)
    (h : Matches b l) (hl : l.length < n) (hv : ∀ y ∈ l, y < n) :
    let p := insert cmp x b
    Matches p.1 (place cmp x.val l).1 ∧ p.2.1.val = (place cmp x.val l).2 ∧
      p.2.2.val = l.length+1 := by
  have hs := sweep_spec cmp x.castSucc n le_rfl b none 0 l
    (by simpa [MatchesFrom, Matches] using h) hl hv (by simp)
  simpa [insert, Matches, MatchesFrom, remaining] using hs.2

end PathPrinting.Electrical.Board.Slide
