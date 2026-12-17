module

public import PathPrinting.TablePack
public import PathPrinting.TableRank

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} {A R m n j : ℕ}

def Sized (A R m : ℕ) : Frame V → Prop
  | .left n X Z Y => Fits A X Z Y ∧ n ≤ m
  | .right X Z Y g => Fits A X Z Y ∧ ∃ n ≤ m, Small A R n g

theorem Stored.sized {fs : List (Frame V)} (h : Stored A R m n fs) :
    ∀ f ∈ fs, Sized A R m f := by
  induction h with
  | nil => simp
  | left hfit hs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · have := hs.depth
      exact ⟨hfit,by omega⟩
    · exact ih f hf
  | right hfit hg hs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · have := hs.depth
      exact ⟨hfit,_,by omega,hg⟩
    · exact ih f hf

variable [LinearOrder V]

theorem packFrame_inj {f g : Frame V} (hf : Sized A R m f) (hg : Sized A R m g)
    (he : packFrame A R m f = packFrame A R m g) : f = g := by
  cases f <;> cases g <;> simp only [packFrame,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,and_false] at he
  · obtain ⟨⟨hx,hz,hy⟩,hn⟩ := hf
    obtain ⟨⟨hx',hz',hy'⟩,hn'⟩ := hg
    rw [Frame.left.injEq]
    exact ⟨capNat_inj hn hn' he.2,packSet_inj hx hx' he.1.1,
      packSet_inj hz hz' he.1.2.1,packSet_inj hy hy' he.1.2.2⟩
  · obtain ⟨⟨hx,hz,hy⟩,_,hn,hl⟩ := hf
    obtain ⟨⟨hx',hz',hy'⟩,_,hn',hl'⟩ := hg
    rw [Frame.right.injEq]
    exact ⟨packSet_inj hx hx' he.1.1,packSet_inj hz hz' he.1.2.1,
      packSet_inj hy hy' he.1.2.2,packGrid_inj hl hl' hn hn' he.2⟩

theorem packStack_inj {fs gs : List (Frame V)} (hf : Stored A R m n fs) (hg : Stored A R m j gs)
    (he : packList m (packFrame A R m) fs = packList m (packFrame A R m) gs) : fs = gs := by
  have := hf.depth
  have := hg.depth
  exact packList_inj (by omega) (by omega)
    (fun f h g k => packFrame_inj (hf.sized f h) (hg.sized g k)) he

theorem pack_inj {s t : State V} (hs : Live A R m s) (ht : Live A R m t)
    (he : pack A R m s = pack A R m t) : s = t := by
  cases s <;> cases t <;> simp only [pack,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,false_and] at he
  · obtain ⟨hx,hy,hfs⟩ := hs
    obtain ⟨hx',hy',hgs⟩ := ht
    have := hfs.depth
    have := hgs.depth
    rw [State.enter.injEq]
    exact ⟨capNat_inj (by omega) (by omega) he.1.1,packSet_inj hx hx' he.1.2.1,
      packSet_inj hy hy' he.1.2.2,packStack_inj hfs hgs he.2⟩
  · obtain ⟨_,hg,hfs⟩ := hs
    obtain ⟨_,hg',hgs⟩ := ht
    have := hfs.depth
    have := hgs.depth
    exact congrArg₂ State.leave (packGrid_inj hg hg' (by omega) (by omega) he.1)
      (packStack_inj hfs hgs he.2)

theorem Prefix.live {ask : Node V} {s u : State V} (h : Prefix ask s u n j)
    (ha : Safe ask A R) (hs : Live A R m s) : Live A R m u := by
  induction h with
  | start => exact hs
  | next _ _ h ih => exact ih.advance ha h

end PathPrinting.Balls.Table
