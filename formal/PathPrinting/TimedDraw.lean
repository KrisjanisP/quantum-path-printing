module

public import PathPrinting.TallyCode
public import PathPrinting.SeedHead

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V X Y : Type} [Fintype V] (A : Type) [Fintype A] [Nonempty A]

theorem WalkDraw.expand {p : PMF Y} {w m : ℕ} (h : WalkDraw V Y p w)
    (g : Y → TallyCode V X) (hw : w ≤ m) (hg : ∀ y, (g y).Fits (m-w)) :
    ∃ t : TallyCode V X, t.Fits m ∧
      (t.lower A).law = (ticket p w).seq (fun y => ((g y).lower A).law) := by
  cases h with
  | probe H s t c b J n j =>
    refine ⟨.row _ n _ (.probe H s t c b J j) g,⟨hw,hg⟩,?_⟩
    exact Recipe.measure_row (binary (Terminal.sample H s t c b J j)
      ((terminalLayout H s t c b).probeP_mem J 10 b j))
      (Instruction.read (.probe H s t c b J j)) n (fun y => (g y).lower A)
  | test Q i n =>
    refine ⟨.row _ n _ (.test Q i) g,⟨hw,hg⟩,?_⟩
    exact Recipe.measure_row (binary (Q.mean i) (Q.mean_range i))
      (Instruction.read (.test Q i)) n (fun y => (g y).lower A)
  | label Q T i n =>
    rw [Q.slotPrice_mul n i.2] at hw hg ⊢
    refine ⟨.row _ n _ (.label Q T i) g,⟨hw,hg⟩,?_⟩
    exact Recipe.measure_row (binary (Q.labelMean T i) (Q.label_range T i))
      (Instruction.read (.label Q T i)) n (fun y => (g y).lower A)
  | edge Q i => exact ⟨.edge Q i g,⟨hw,hg⟩,rfl⟩

theorem expand_within {t : Recipe (WalkDraw V) X} {m : ℕ} (h : t.Within m) :
    ∃ r : TallyCode V X, r.Fits m ∧ (r.lower A).law = t.law := by
  induction t generalizing m with
  | stop x => exact ⟨.stop x,trivial,rfl⟩
  | reserve w t ih =>
    obtain ⟨r,hr,he⟩ := ih h.2
    exact ⟨.reserve w r,⟨h.1,hr⟩,by simp only [TallyCode.lower,Recipe.law,he]⟩
  | ask p w ok f ih =>
    choose g hg he using fun x => ih x (h.2 x)
    obtain ⟨r,hr,hr'⟩ := ok.expand A g h.1 hg
    exact ⟨r,hr,by simp only [hr',he,Recipe.law]⟩

theorem timed_draw {p : Paid X} (h : Builds (WalkDraw V) p) (m : ℕ) :
    ∃ r : TallyCode V (Option X), r.Fits m ∧ (r.lower A).law = p.timeout m := by
  obtain ⟨t,ht,he⟩ := h.interrupt m
  obtain ⟨r,hr,e⟩ := expand_within A ht
  exact ⟨r,hr,e.trans he⟩

/-- In a tick, either no new pair is used, or there is a single
uniform draw at the head. All subsequent requests are measurements. -/
inductive Head (V A X : Type) [Fintype V] : Type 1 where
  | plain (t : TallyCode V X)
  | draw (k : A → TallyCode V X)

namespace Head

variable {A}

def lower : Head V A X → Recipe (Instruction V A) X
  | .plain t => t.lower A
  | .draw k => .ask _ _ .seed (fun a => (k a).lower A)

def Fits : Head V A X → ℕ → Prop
  | .plain t, m => t.Fits m
  | .draw k, m => ∀ a, (k a).Fits m

def Fields : Head V A X → ℕ → Prop
  | .plain t, m => t.Fields m
  | .draw k, m => ∀ a, (k a).Fields m

theorem within {t : Head V A X} {m : ℕ} (h : t.Fits m) : t.lower.Within m := by
  cases t with
  | plain t => exact TallyCode.within A h
  | draw k => exact ⟨Nat.zero_le _,fun a => TallyCode.within A (h a)⟩

omit [Fintype A] [Nonempty A] in
theorem fields {t : Head V A X} {m M : ℕ} (h : t.Fits m) (hm : m ≤ M) :
    t.Fields M := by
  cases t with
  | plain t => exact TallyCode.fields h hm
  | draw k => exact fun a => TallyCode.fields (h a) hm

end Head

theorem timed_head {p : Paid X} (h : Seeded (WalkDraw V) A p) (m : ℕ) :
    ∃ r : Head V A (Option X), r.Fits m ∧ r.lower.law = p.timeout m := by
  rcases h with hp | ⟨g,hg,rfl⟩
  · obtain ⟨t,ht,he⟩ := timed_draw A hp m
    exact ⟨.plain t,ht,he⟩
  · choose k hk he using fun a => timed_draw A (hg a) m
    refine ⟨.draw k,hk,?_⟩
    change _ = ((ticket (uniformSymbol A) 0).seq g).timeout m
    simp only [Head.lower,Recipe.law,Recipe.ticket_timeout,Nat.zero_le,↓reduceIte,Nat.sub_zero,he]

end PathPrinting.Forest
