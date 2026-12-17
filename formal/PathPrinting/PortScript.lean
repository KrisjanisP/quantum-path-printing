module

public import PathPrinting.PortInspect
public import PathPrinting.DirectScript
public import PathPrinting.QueryLengths

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Adapter

variable {V A : Type} {p q r l d : ℕ}
variable (B : Adapter V A p r l) (O : A → Word r)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool) (home : A)

def scanPorts : (ℕ × ℕ) × (Word d → Option ((V × Fin (2^p)) × (V × Fin (2^p)))) :=
  let t := Script.run (B.batchScript enc fallback retain home) O
  ((t.1,t.2.1),fun x => packet enc x (t.2.2 true (ready d r l (x,zero d),home)).1.1.2)

theorem scanPorts_eq :
    B.scanPorts O enc fallback retain home =
      ((2*(l+1),4*(l+1)+1),B.inspectPorts O enc fallback retain) := by
  obtain ⟨hc, hl, he⟩ := B.batchScript_exec enc fallback retain home
  have hr := Script.run_length (B.batchScript enc fallback retain home) O
  rw [Script.run_calls, hc, hl] at hr
  have hj : (Script.run (B.batchScript enc fallback retain home) O).2.1 =
      4*(l+1)+1 := by omega
  simp only [scanPorts, Script.run_calls, hc, hj, Script.run_eval, he]
  rfl

theorem scanPorts_restored (x : Word d) :
    (Script.run (B.batchScript enc fallback retain home) O).2.2 true
      (ready d r l (x,zero d),home) =
      (((x,xorWord (zero d) ((B.batch enc fallback retain true).answer O x)),
        clearReplies r l),home) := by
  rw [Script.run_eval, (B.batchScript_exec enc fallback retain home).2.2]
  exact congrArg (fun z => (z,home)) ((B.batch enc fallback retain true).clean O x (zero d))

end PathPrinting.Physical.Adapter
