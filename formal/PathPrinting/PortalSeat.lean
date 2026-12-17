module

public import PathPrinting.PortalPermit

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Electrical SimpleGraph Balls Paid Inspection

def listRow {X Y : Type} (m : ℕ) (f : X → Y) (xs : List X) :
    Fin m → Option Y :=
  fun i => (xs[i.val]?).map f

private theorem listRow_inj {X Y : Type} {m : ℕ} {f : X → Y} {xs ys : List X}
    (hx : xs.length ≤ m) (hy : ys.length ≤ m) (hf : Function.Injective f)
    (h : listRow m f xs = listRow m f ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · exact Option.map_injective hf (congrFun h ⟨i,hi⟩)
  · have hm := Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none (hx.trans hm), List.getElem?_eq_none (hy.trans hm)]

def arcCode {V X : Type} (e : Arc V X) : V × V × Option X :=
  (e.src,e.dst,e.seed)

private theorem arcCode_injective {V X : Type} :
    Function.Injective (arcCode : Arc V X → _) := by
  intro ⟨a,b,z⟩ ⟨a',b',z'⟩ h
  simp only [arcCode, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

abbrev FilterRow (c : Sheet) (n : ℕ) := Fin c.w → Option (Sym2 (Fin n))

abbrev ArcRow (c : Sheet) (n : ℕ) :=
  Fin (width c.w) → Option (Fin n × Fin n × Option (c.Seed n))

abbrev StackCode (c : Sheet) (n : ℕ) :=
  Fin (2*c.l+1) → Option (Gauge.StackEntry (Fin n) c.B c.l)

abbrev DeskCode (c : Sheet) (n : ℕ) :=
  (Fin n × Fin n) ⊕ FilterRow c n × ArcRow c n ×
    Option (c.Seed n × Fin (c.ticks n+1) × StackCode c n)

abbrev StageCode (c : Sheet) (n : ℕ) (P : Settings) :=
  Option (Fin (P.clocks+1) × DeskCode c n)

def encodeDesk (c : Sheet) (n : ℕ) :
    (t : Desk (Fin n) (c.Seed n)) → SmallDesk c n t → DeskCode c n
  | .boot a b, _ => .inl (a,b)
  | .todo es arcs, _ => .inr (listRow c.w id es,listRow (width c.w) arcCode arcs,none)
  | .run es arcs z k st, h =>
      .inr (listRow c.w id es,listRow (width c.w) arcCode arcs,
        some (z,⟨k,Nat.lt_succ_of_le h.2.2.1⟩,Gauge.encodeStack ⟨st,h.2.2.2⟩))

private theorem encodeDesk_inj {c : Sheet} {n : ℕ} {t u : Desk (Fin n) (c.Seed n)}
    (ht : SmallDesk c n t) (hu : SmallDesk c n u)
    (h : encodeDesk c n t ht = encodeDesk c n u hu) : t = u := by
  cases t <;> cases u <;> simp [encodeDesk] at h
  · rcases h with ⟨rfl,rfl⟩
    rfl
  · obtain ⟨he,ha⟩ := h
    rw [listRow_inj ht.1 hu.1 Function.injective_id he,
      listRow_inj ht.2 hu.2 arcCode_injective ha]
  · obtain ⟨he,ha,rfl,hk,hs⟩ := h
    have hst := congrArg Subtype.val (Gauge.encodeStack_injective hs)
    dsimp only at hst
    rw [listRow_inj ht.1 hu.1 Function.injective_id he,
      listRow_inj ht.2.1 hu.2.1 arcCode_injective ha,hk,hst]

/-- Save only the clock index and the occupied desk, in bounded rows. -/
def encodeStage (c : Sheet) (n : ℕ) (P : Settings) :
    {t : Stage c n P // SmallStage c n P t} → StageCode c n P
  | ⟨none,_⟩ => none
  | ⟨some (i,t),h⟩ => some (i,encodeDesk c n t h)

theorem encodeStage_injective (c : Sheet) (n : ℕ) (P : Settings) :
    Function.Injective (encodeStage c n P) := by
  intro ⟨t,ht⟩ ⟨u,hu⟩ h
  apply Subtype.ext
  rcases t with _ | ⟨i,t⟩ <;> rcases u with _ | ⟨j,u⟩ <;> simp [encodeStage] at h
  · rfl
  · obtain ⟨rfl,h⟩ := h
    exact congrArg (fun v => some (i,v)) (encodeDesk_inj ht hu h)

theorem stage_finite (c : Sheet) (n : ℕ) (P : Settings) :
    Finite {t : Stage c n P // SmallStage c n P t} :=
  Finite.of_injective _ (encodeStage_injective c n P)

theorem stage_card (c : Sheet) (n : ℕ) (P : Settings) :
    Nat.card {t : Stage c n P // SmallStage c n P t} ≤ Fintype.card (StageCode c n P) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (encodeStage_injective c n P)

end PathPrinting.Blocks.Portal
