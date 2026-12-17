module

public import PathPrinting.RailTrack
public import PathPrinting.RailHeap

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity SimpleGraph

variable {r q b n h : ℕ}

/-- Joining across the two attachment edges retains all three support
lists, including both ends of each constituent path. -/
theorem joined (hr : 0 < r) (hh : 2*r = 2^h) {x : Board r q b} {w : Row r} (hw : Full x w) :
    ∃ p : (graph x (n := n)).Walk (root hr false) (root hr true),
      p.IsPath ∧ p.length = h+1+q+1+h ∧
      ∀ i, rail i 0 0 ∈ p.support ↔ i = w := by
  obtain ⟨l,hl,ll,sl⟩ := heap_path (n := n) hr hh x false w
  obtain ⟨t,ht,lt,st⟩ := track_path (n := n) x w hw
  obtain ⟨d,hd,ld,sd⟩ := heap_path (n := n) hr hh x true w
  have a : (graph x (n := n)).Adj (hub false (leaf w)) (rail w (endAt q false) 0) :=
    Or.inl (.dock false w)
  have c : (graph x (n := n)).Adj (rail w (endAt q true) 0) (hub true (leaf w)) :=
    Or.inr (.dock true w)
  let p := (l.append (t.cons a)).append (d.reverse.cons c)
  have sp : p.support = l.support ++ t.support ++ d.support.reverse := by
    simp only [p,Walk.support_append,Walk.support_cons,List.tail_cons,Walk.support_reverse]
  refine ⟨p,Walk.IsPath.mk' ?_,?_,?_⟩
  · rw [sp,List.nodup_append,List.nodup_append]
    refine ⟨⟨hl.support_nodup,ht.support_nodup,?_⟩,by simpa using hd.reverse.support_nodup,?_⟩
    · intro u hu v hv
      obtain ⟨i,rfl⟩ := sl _ hu
      obtain ⟨j,a,rfl⟩ := st _ hv
      simp [hub,rail]
    · intro u hu v hv
      obtain ⟨i,rfl⟩ := sd _ (List.mem_reverse.mp hv)
      rcases List.mem_append.mp hu with hl|ht
      · obtain ⟨k,rfl⟩ := sl _ hl
        simp [hub]
      · obtain ⟨j,a,rfl⟩ := st _ ht
        simp [hub,rail]
  · simp only [p,Walk.length_append,Walk.length_cons,Walk.length_reverse,ll,lt,ld]
    omega
  · intro i
    rw [sp,List.mem_append,List.mem_append,List.mem_reverse]
    constructor
    · rintro ((hi|hi)|hi)
      · obtain ⟨_,e⟩ := sl _ hi
        contradiction
      · obtain ⟨_,_,e⟩ := st _ hi
        exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).1
      · obtain ⟨_,e⟩ := sd _ hi
        contradiction
    · rintro rfl
      exact Or.inl (Or.inr t.start_mem_support)

end PathPrinting.Hidden.Rail
