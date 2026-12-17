module

public import PathPrinting.ArborCharge

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Dialogue Search
open scoped Classical GraphFlow

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
  (u : Site V a) (m : Mode V a)

theorem test_seats (t : (full b c u m).Test) : Seats (testOp b c u m t) 3 := by
  have three : 1 + Fintype.card Bool = 3 := by rw [Fintype.card_bool]
  rw [← three]
  rcases t with t | ⟨i,⟨e,x,y⟩ | ⟨j,h,x,y⟩⟩ <;> rw [testOp] <;> exact single _

theorem poll_cover {n k l : ℕ} (hl : 20 ≤ l) (hv : Fintype.card V ≤ 2^l)
    (hn : n ≤ sampleBound l) (i : (full b c u m).Address n k) :
    Cover (q := panel b c a) (replies b c a) ((full b c u m).alphabet n k i)
      (poll b c u m n k i) (2^(20*l)) := by
  obtain ⟨h₁,h₂⟩ := ballot_room hl hn
  rcases i with t | ⟨j,f⟩
  · rw [poll]
    exact ((ballot_size (test_seats b c u m t.2) n).mono
      (h₂.relax (e := 20) (by decide)).bits).cover (ballot_leaves _ _)
  · let Q := full b c u m
    let v : Op b c a := .flag u j.2
    have hc : (replies b c a v).card ≤ n + Fintype.card V ^ 2 + 1 :=
      Q.alphabet_card n k (.inr (j,f))
    have one : Room (2^l) 1 0 := ⟨h₁.base,by simp⟩
    have vert : Room (2^l) (Fintype.card V) 1 := ⟨h₁.base,by simpa⟩
    have R : Room (2^l) (replies b c a v).card 7 :=
      ⟨h₁.base,hc.trans ((h₁.add (vert.pow 2)).add one).bound⟩
    have hs : Seats (issue v) (2^(20*l)) := by
      exact (FitsSize.ask (q := panel b c a) (F := replies b c a) (i := v)
        (k := Dialogue.stop) (fun x _ => FitsSize.stop _ x)).mono
          ((one.add (R.mul one)).relax (e := 20) (by decide)).bits
    apply hs.cover
    exact fun x => replies_full b c a v x

theorem search_seats (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hu : SizeOK V u.T)
    (x y : V) :
    Seats (search b c u m x y) (2^(530*Nat.clog 2 (Fintype.card V))) := by
  let l := Nat.clog 2 (Fintype.card V)
  let Q := full b c u m
  let δ := (gauge b c u.T u.z).δ
  let n := Q.scanTrials δ
  let k := Q.freshDraws δ
  have hv : 2 ≤ Fintype.card V := le_trans (by omega) (clog_le_size _)
  have h : Q.ScanWindow δ (names V) (tags V a) l :=
    device_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) u.T a hu.1 hv ha
      (gauge b c u.T u.z) rfl u.i ⊤ u.x (aim b u m)
  have ht := Q.scan_width h.large h.vertices h.trials h.draws h.levels h.clocks h.splits x y
  have hs := ht.settled (r := panel b c a) (poll b c u m n k) (Q.answerPrice n k)
    (fun w => .reserve w) (poll_cover b c u m h.large h.vertices h.trials) h.answerPrice_le
  have hl : 1 ≤ l := by have := h.large; omega
  have one : Room (2^l) 1 0 := ⟨(Room.full hl 1).base,by simp⟩
  have two : Room (2^l) 2 1 := ⟨one.base,by simpa using one.base⟩
  have R := ((Room.full hl 100).mul ((Room.full hl 400).add one)).mul ((Room.full hl 20).add two)
  simp only [search,edge_count (full b c u m),fresh_count (full b c u m)]
  exact hs.mono (R.relax (e := 530) (by decide)).bits

end PathPrinting.Forest.Arbor
