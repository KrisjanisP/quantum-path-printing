module

public import PathPrinting.NarrowHead
public import PathPrinting.TimedStream

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {A X Y : Type} [Fintype A] [Nonempty A] {b : Bool}

def offered : (b : Bool) → Token A b → Prop
  | false, _ => True
  | true, a => a ∈ (uniformSymbol A).support

theorem launch_support (f : Token A b → Paid X) (x : X) (w : ℕ) :
    (x,w) ∈ (launch b f).support ↔ ∃ z, offered b z ∧ (x,w) ∈ (f z).support := by
  cases b
  · simp only [launch, offered, true_and]
    constructor
    · exact fun h => ⟨(),h⟩
    · rintro ⟨⟨⟩,h⟩
      exact h
  · change (x,w) ∈ ((ticket (uniformSymbol A) 0).seq f).support ↔ _
    simp only [offered, Paid.seq, ticket, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨⟨y,v⟩, hv, he⟩⟩
      simp only [Nat.zero_add, Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨a,ha,hv⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨(a,0), ⟨a,ha,rfl⟩, ⟨(x,w),h,by simp⟩⟩

theorem launch_timeout (f : Token A b → Paid X) (m : ℕ) :
    (launch b f).timeout m = launch b (fun z => (f z).timeout m) := by
  cases b
  · rfl
  · change ((ticket (uniformSymbol A) 0).seq f).timeout m =
      (ticket (uniformSymbol A) 0).seq (fun z => (f z).timeout m)
    simpa only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] using
      (Recipe.ticket_timeout (uniformSymbol A) 0 m (fun a : A => f a))

theorem launch_send (f : Token A b → Paid X) (g : X → Y) :
    (launch b f).send g = launch b (fun z => (f z).send g) := by
  cases b
  · rfl
  · exact Paid.send_seq _ _ _

end PathPrinting.Forest
