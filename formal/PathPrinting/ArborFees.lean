module

public import PathPrinting.ArborBound
public import PathPrinting.QueryChain

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

variable {Ω A : Type} {q : Menu Ω} (f : ∀ i, PMF (q.Answer i))

section
variable {M : Type} [AddMonoid M] (fee : q.Index → M)

/-- Track both physical counters without changing the reserved menu charge. -/
def logServe : Dialogue q A → Paid (A × M)
  | .stop a => Paid.ret (a,0)
  | .ask i k => (ticket (f i) (q.price i)).seq fun x =>
    (logServe (k x)).send fun z => (z.1,fee i + z.2)

theorem logServe_eq (t : Dialogue q A) :
    (logServe f fee t).send Prod.fst = t.serve (fun i => ticket (f i) (q.price i)) := by
  induction t with
  | stop a => simp only [logServe,serve,Paid.send_ret]
  | ask i k ih =>
    simp only [logServe,serve,Paid.send_seq,Paid.send_send]
    exact congrArg (Paid.seq _) (funext fun x => ih x)

theorem logServe_map {N : Type} [AddMonoid N] (g : M →+ N) (t : Dialogue q A) :
    (logServe f fee t).send (fun z => (z.1,g z.2)) = logServe f (fun i => g (fee i)) t := by
  induction t with
  | stop a => simp only [logServe,Paid.send_ret,map_zero]
  | ask i k ih =>
    simp only [logServe,Paid.send_seq]
    congr 1
    funext x
    rw [← ih x,Paid.send_send,Paid.send_send]
    simp only [map_add]

end

theorem logServe_bound (fee : q.Index → Physical.Reader.Counts)
    (t : Dialogue q A) (C : Physical.Reader.Counts)
    (h : t.Uses (fun i => fee i ≤ q.price i • C)) (y)
    (hy : y ∈ (logServe f fee t).support) : y.1.2 ≤ y.2 • C := by
  induction t generalizing y with
  | stop a =>
    have he : y = ((a,0),0) := by simpa [logServe,Paid.ret] using hy
    rw [he]
    simp
  | ask i k ih =>
    rw [logServe] at hy
    obtain ⟨a,ha,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [ticket] at ha
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    change fee i + b.1.2 ≤ (q.price i + b.2) • C
    rw [add_smul]
    have hi : fee i ≤ q.price i • C := h.1
    have hj := ih x (h.2 x) b hb
    exact ⟨Nat.add_le_add hi.1 hj.1,Nat.add_le_add hi.2 hj.2⟩

end PathPrinting.Dialogue
