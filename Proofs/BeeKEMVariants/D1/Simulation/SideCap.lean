module

public import Proofs.BeeKEMVariants.D1.Simulation.SideBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

open TreeStack (size_pair size_unary)

def place (c d z : ℕ) := c*(z+1)^d
def store (c d z : ℕ) (a : Word × Word) : Word × Word :=
  (pair (encUnary z) (a.1.take (place c d z)),a.2.take (place c d z))

def cap (c d : ℕ) (f : Feed) : Feed where
  start x := store c d x.1 (f.start x)
  tick x := store c d (Inspect.qTag x.1) (f.tick (right x.1,x.2))

variable {X : Type} {e : X ↪ Word} {u : X → ℕ} {a : X → Word × Word}
    (c d : ℕ) {f : Feed}

theorem store_time (hu : ComputableInPolyTime u e encUnary)
    (ha : ComputableInPolyTime a e (encProd encBits encBits)) :
    ComputableInPolyTime (fun x ↦ store c d (u x) (a x)) e (encProd encBits encBits) := by
  have n := unary_mul' (.const c) ((unary_pow d).comp (unary_add' hu (.const 1)))
  exact (pair_time (TreeStack.unary_time hu) (take_time ha.fst' n)).prod (take_time ha.snd' n)

theorem cap_time (h : f.Time) : (cap c d f).Time := by
  have t := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  exact ⟨store_time c d id'.fst' h.start,store_time c d (Inspect.qTag_time t.fst')
    (h.tick.comp ((right_time t.fst').prod t.snd'))⟩

theorem cap_form {z n i : ℕ} {v : Word} {b : Word × Word}
    (h : Seen (cap c d f) z v n i b) : ∃ a, b = store c d z a := by
  induction h with
  | first => exact ⟨_,rfl⟩
  | next _ _ _ _ ih =>
    obtain ⟨a,rfl⟩ := ih
    simp only [cap,store,Inspect.qTag,left_pair,right_pair,size_unary]
    exact ⟨_,rfl⟩

theorem cap_fast (s q : ℕ → ℕ) (h : f.Time) : (cap c d f).Fast s q := by
  refine ⟨cap_time c d h,fun n ↦ 2*n+1+place c d n,?_,?_⟩
  · unfold place
    fun_prop
  intro z v n hn _ i _ b seen
  obtain ⟨a,rfl⟩ := cap_form c d seen
  have le : place c d z ≤ place c d n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  simp only [store,size_pair,size_unary,List.length_take]
  omega

def extent (a : Word × Word) := max a.1.length a.2.length

theorem store_eq {z : ℕ} {a : Word × Word} (h : extent a ≤ place c d z) :
    store c d z a = (pair (encUnary z) a.1,a.2) := by
  obtain ⟨l,r⟩ := max_le_iff.mp h
  simp only [store,List.take_of_length_le l,List.take_of_length_le r]

end BeeKEMVariants.Dynamic.Side
