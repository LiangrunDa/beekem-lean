module

public import Proofs.BeeKEMVariants.D1.Paths.Reset
public import Proofs.BeeKEMVariants.D1.Paths.PathEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Heap D1Path

variable {α : Type} {t : Layout α} {k : ℕ} {nm : ℕ → α} {q : Queue (Node α)}

structure Work (α : Type) where
  out : Output α
  moved : ℕ
  pops : ℕ
  pushes : ℕ

def fill (nm : ℕ → α) (d : Node α) : ℕ → Queue (Node α) → Work α
  | 0,q =>
    let (root,last) := q.pop d
    ⟨⟨root,[],0⟩,last.moved,1,0⟩
  | k+1,q =>
    let (r,q₁) := q.pop d
    let (l,q₂) := q₁.pop d
    let p := Node.fork (nm (k+1)) l r
    let z := fill nm d k (q₂.push p)
    ⟨z.out.prepend (k+1) p,z.moved,z.pops+2,z.pushes+1⟩

theorem parents_step (k : ℕ) : parents (k+2) = insert (k+1) (parents (k+1)) := by
  ext i
  simp only [parents,Finset.mem_insert,Finset.mem_Ico]
  omega

def Formed (k : ℕ) (t : Layout α) (nm : ℕ → α) :=
  ∀ i ∈ parents (k+1), t i = .fork (nm i) (t (2*i)) (t (2*i+1))

theorem fill_spec (d : Node α) (queue : q.items = block t (k+1) (k+1))
    (formed : Formed k t nm) :
    let w := fill nm d k q
    Correct w.out t nm (parents (k+1)) ∧ w.moved = q.potential + k ∧
      w.pops = 2*k+1 ∧ w.pushes = k := by
  induction k generalizing q with
  | zero =>
    have last := pop_last d (x := t 1) (by simpa [block] using queue : q.items = [t 1])
    simp only [fill,last.1,last.2,Nat.add_zero]
    have nil : parents 1 = ∅ := by simp [parents]
    rw [nil]
    exact ⟨empty t nm,trivial,trivial,trivial⟩
  | succ k ih =>
    rw [block_step] at queue
    obtain ⟨r,rem,cr⟩ := pop_spec d queue
    obtain ⟨l,rem',cl⟩ := pop_spec d rem
    have hit := formed (k+1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have next : (((q.pop d).2.pop d).2.push (t (k+1))).items = block t (k+1) (k+1) := by
      rw [push_items,rem',block_snoc]
    have smaller : Formed k t nm := by
      intro i hi
      exact formed i (by rw [parents_step]; exact Finset.mem_insert_of_mem hi)
    obtain ⟨ok,mv,reads,writes⟩ := ih next smaller
    simp only [fill,r,l,← hit]
    rw [parents_step]
    have bound (i : ℕ) (hi : i ∈ parents (k+1)) := (Finset.mem_Ico.mp hi).2
    refine ⟨ok.push bound hit,?_,?_,?_⟩
    · rw [mv,push_potential,cl,cr]
      omega
    · omega
    omega

theorem filled (nm : ℕ → α) (base : Layout α) (k : ℕ) :
    Formed k (build (k+1) base (parents (k+1)) nm) nm :=
  fun i hi ↦ fork_eq i hi hi

end BeeKEMVariants.Dynamic.D1Reset
