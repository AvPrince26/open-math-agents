import Mathlib

/-!
# Does the 7-state machine 1LG0LD_1RE1RA_1RB1RC_1RC1LD_---0LF_1LC1LF_1LF1LE halt?

Source: problem `bb7-antihydra-like` of Left to Solve (bbchallenge community, 2026).

Turing machine conventions: two-way infinite tape filled with 0, start in state A; an entry such as
1RB means write 1, move right, go to state B; halt means the machine stops. Machine (7 states, 2
symbols): state A reads 0: 1LG, 1: 0LD; state B reads 0: 1RE, 1: 1RA; state C reads 0: 1RB, 1: 1RC;
state D reads 0: 1RC, 1: 1LD; state E reads 0: halt, 1: 0LF; state F reads 0: 1LC, 1: 1LF; state G
reads 0: 1LF, 1: 1LE. Does it ever halt when started on the blank tape? It is expected never to
halt, for a random-like reason (it behaves like Antihydra).

Encoding (as in the BB(2,5) statements on `main`): a configuration is the state, the cells to the
left of the head (nearest first), the symbol under the head and the cells to the right (nearest
first); both sides extend with zeros. `run n` is the configuration after `n` steps from the blank
tape in state A, or `none` once the machine has halted (a missing table entry halts it).
-/

namespace OMA.S_bb7_antihydra_like

inductive State where
  | A | B | C | D | E | F | G

inductive Symbol where
  | s0 | s1

/-- Each instruction specifies a symbol to write, a direction (true for right), and a new state.
A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, false, .G)
  | .A, .s1 => some (.s0, false, .D)
  | .B, .s0 => some (.s1, true, .E)
  | .B, .s1 => some (.s1, true, .A)
  | .C, .s0 => some (.s1, true, .B)
  | .C, .s1 => some (.s1, true, .C)
  | .D, .s0 => some (.s1, true, .C)
  | .D, .s1 => some (.s1, false, .D)
  | .E, .s0 => none
  | .E, .s1 => some (.s0, false, .F)
  | .F, .s0 => some (.s1, false, .C)
  | .F, .s1 => some (.s1, false, .F)
  | .G, .s0 => some (.s1, false, .F)
  | .G, .s1 => some (.s1, false, .E)

/-- Each side starts at the nearest cell and extends with zeros forever. -/
structure Cfg where
  q : State
  l : List Symbol
  h : Symbol
  r : List Symbol

def step (c : Cfg) : Option Cfg :=
  match table c.q c.h with
  | none => none
  | some (b, true, q) => some ⟨q, b :: c.l, c.r.headD .s0, c.r.tail⟩
  | some (b, false, q) => some ⟨q, c.l.tail, c.l.headD .s0, b :: c.r⟩

def run : ℕ → Option Cfg
  | 0 => some ⟨.A, [], .s0, []⟩
  | n + 1 => (run n).bind step

/-- Nonhalting from the blank tape. A finite halt refutes this statement. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb7_antihydra_like
