module

public import Proofs.BeeKEMVariants.D1.Stream.Witness

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire D1Wire.Entropy Finset
open scoped BigOperators

variable {n b : ℕ} (d : Client M Word Word Word A) (C : Local) (z : ℕ)

def issue (n b : ℕ) (y : Frame Q M A) (u : ℕ → Bool) : Work (D1Wire.Entropy.Result b) :=
  match decided d y with
  | none => done (silent b)
  | some a => sample C z y.pub.idx.state.hist (old y.pub a.author) a n b (fun i ↦ u i.val)

theorem issue_value (y : Frame Q M A) (u : ℕ → Bool) :
    (issue d C z n b y u).value = supply d C z n y u := by
  unfold issue supply
  cases decided d y <;> rfl

theorem issue_read (y : Frame Q M A) (u : ℕ → Bool) :
    (issue d C z n b y u).cost.randomBits n b = consume d n b y := by
  unfold issue consume
  cases decided d y with
  | none => simp [done,Counts.randomBits]
  | some a => exact sample_cost C z _ _ a n b _

def pad {i : ℕ} (v : Bits i) (j : ℕ) := if h : j < i then v ⟨j,h⟩ else false

theorem issue_finite (y : Frame Q M A) (u : ℕ → Bool) :
    issue d C z n b y u = issue d C z n b y (pad (fun i : Fin (consume d n b y) ↦ u i.val)) := by
  unfold issue consume
  cases decided d y with
  | none => rfl
  | some a => simp only [pad,dite_eq_left (Fin.isLt _)]

theorem issue_draw (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits b) (q : Fin Q) (n : ℕ)
    (y : Frame Q M A) (f : Frame Q M A → ℝ) :
    (𝔼 v : Bits (consume d n b y), f (advance d k w clock q y (issue d C z n b y (pad v)).value)) =
      draw d k w clock C z n q y f := by
  unfold issue consume draw
  cases decided d y with
  | none => simp only [Fintype.expect_const,done]
  | some a => simp only [pad,dite_eq_left (Fin.isLt _)]

end BeeKEMVariants.Dynamic.Stream
end
