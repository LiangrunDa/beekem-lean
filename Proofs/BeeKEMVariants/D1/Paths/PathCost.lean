module

public import Proofs.BeeKEMVariants.D1.Paths.PathShrink

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path

variable {α : Type} {n m : ℕ} {p : Plan α}

structure Rates where
  base : ℕ
  start : ℕ
  edge : ℕ
  leaf : ℕ
  parent : ℕ

def Plan.cost (p : Plan α) (r : Rates) :=
  r.base + p.probes*r.start + p.down*r.edge + p.fresh*r.leaf + p.out.rounds*r.parent

def Plan.steps (p : Plan α) := p.cost ⟨1,1,1,1,1⟩

def Plan.permanent (p : Plan α) := 1 + p.fresh + p.out.rounds

def Plan.records (p : Plan α) := p.permanent + p.down + p.out.rounds

def Plan.frames (p : Plan α) := p.probes + p.down + 1 + p.out.rounds

structure Limits (p : Plan α) (h : ℕ) : Prop where
  starts : p.probes ≤ 2
  edges : p.down ≤ 2*h
  newLeaves : p.fresh ≤ 1
  forks : p.out.rounds ≤ 2*h

theorem limits (b : p.Bounded n) (rounds : p.out.rounds ≤ 2 * Nat.clog 2 (max n m))
    (width : m ≤ n+1) : Limits p (Nat.clog 2 (n+1)) := by
  have old := Nat.clog_mono_right 2 (Nat.le_succ n)
  have both := Nat.clog_mono_right 2 (max_le (Nat.le_succ n) width)
  exact ⟨b.1,b.2.1.trans (Nat.mul_le_mul_left _ old),b.2.2,
    rounds.trans (Nat.mul_le_mul_left _ both)⟩

namespace Limits
variable {h : ℕ}

theorem weighted (ok : Limits p h) (r : Rates) :
    p.cost r ≤ r.base + 2*r.start + 2*h*r.edge + r.leaf + 2*h*r.parent := by
  unfold Plan.cost
  have leaf := Nat.mul_le_mul_right r.leaf ok.newLeaves
  rw [Nat.one_mul] at leaf
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ok.starts) _)
      (Nat.mul_le_mul_right _ ok.edges)) leaf)
    (Nat.mul_le_mul_right _ ok.forks)

theorem steps (ok : Limits p h) : p.steps ≤ 4 + 4*h := by
  have le := ok.weighted ⟨1,1,1,1,1⟩
  dsimp only at le
  exact le.trans (by omega)

theorem permanent (ok : Limits p h) : p.permanent ≤ 2 + 2*h := by
  unfold Plan.permanent
  have a := ok.newLeaves
  have b := ok.forks
  omega

theorem records (ok : Limits p h) : p.records ≤ 2 + 6*h := by
  unfold Plan.records
  have a := ok.permanent
  have b := ok.edges
  have c := ok.forks
  omega

theorem frames (ok : Limits p h) : p.frames ≤ 3 + 4*h := by
  unfold Plan.frames
  have a := ok.starts
  have b := ok.edges
  have c := ok.forks
  omega

end Limits
end BeeKEMVariants.Dynamic.D1Path
