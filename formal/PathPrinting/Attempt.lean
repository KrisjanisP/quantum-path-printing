module

public import PathPrinting.Search

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search
open SimpleGraph

variable {V : Type} {G : SimpleGraph V} (Q : Search G)

def attempt (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale) (x y : V) :=
  consider (net G) x y (fun e => Q.present est i (some e) x) (Q.lengthAt est i j)

def At (i : Q.Clock) : Q.Test → Prop
  | .inl _ => False
  | .inr (l,_) => l = i

theorem attempt_local (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale)
    (x y : V) (d : Option G.edgeSet) :
    ∃ s : Finset Q.Test, s.card ≤ 5 ∧ (∀ t ∈ s, Q.At i t) ∧
      ∀ est' : Q.Estimates, (∀ t ∈ s, est' t = est t) →
        Q.attempt est' i j x y d = Q.attempt est i j x y d := by
  classical
  cases d with
  | none =>
    exact ⟨∅, by simp, by simp, by intros; rfl⟩
  | some e =>
    let t1 : Q.Test := .inr (i,.inl (some e,x,y))
    let t2 : Q.Test := .inr (i,.inl (some e,x,(net G).tail e))
    let s0 : Finset Q.Test := {t1,t2}
    have hs0 : s0.card ≤ 2 := by
      dsimp [s0]
      have h1 := Finset.card_insert_le t1 ({t2} : Finset Q.Test)
      simp at h1
      omega
    have hat0 : ∀ t ∈ s0, Q.At i t := by simp [s0,t1,t2,At]
    have ho : ∀ est' : Q.Estimates, (∀ t ∈ s0, est' t = est t) →
        orient (net G) y (fun e => Q.present est' i (some e) x) e =
          orient (net G) y (fun e => Q.present est i (some e) x) e := by
      intro est' he
      have h1 := he t1 (by simp [s0])
      have h2 := he t2 (by simp [s0])
      simp only [t1] at h1
      simp only [t2] at h2
      simp [orient, present, h1, h2]
    cases hor : orient (net G) y (fun e => Q.present est i (some e) x) e with
    | none =>
      refine ⟨s0, by omega, hat0, ?_⟩
      intro est' he
      have hor' := ho est' he
      simp [attempt, consider, hor, hor']
    | some uv =>
      obtain ⟨u,v⟩ := uv
      let a : Q.Test := .inr (i,.inr (j,true,x,y))
      let b : Q.Test := .inr (i,.inr (j,true,x,u))
      let c : Q.Test := .inr (i,.inr (j,true,v,y))
      let s := insert a (insert b (insert c s0))
      have hs : s.card ≤ 5 := by
        have h1 := Finset.card_insert_le a (insert b (insert c s0))
        have h2 := Finset.card_insert_le b (insert c s0)
        have h3 := Finset.card_insert_le c s0
        dsimp [s]
        omega
      have hat : ∀ t ∈ s, Q.At i t := by
        intro t ht
        simp only [s, Finset.mem_insert] at ht
        rcases ht with rfl | rfl | rfl | ht
        · rfl
        · rfl
        · rfl
        · exact hat0 t ht
      refine ⟨s,hs,hat,?_⟩
      intro est' he
      have hor' := ho est' (fun t ht => he t (by simp [s,ht]))
      have ha := he a (by simp [s])
      have hb := he b (by simp [s])
      have hc := he c (by simp [s])
      simp only [a] at ha
      simp only [b] at hb
      simp only [c] at hc
      have hlen (z w : V) (heq : est' (.inr (i,.inr (j,true,z,w))) =
          est (.inr (i,.inr (j,true,z,w)))) :
          Q.lengthAt est' i j z w = Q.lengthAt est i j z w := by
        simp [lengthAt, signal, heq]
      have hl1 := hlen x y ha
      have hl2 := hlen x u hb
      have hl3 := hlen v y hc
      simp [attempt, consider, hor, hor', hl1, hl2, hl3]

end PathPrinting.Forest.Search
