module

public import Proofs.BeeKEMVariants.D1.Stream.Security

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire.Entropy

variable {n b : ℕ} (d : Client M Word Word Word A) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits b) (C : Local) (z : ℕ)

def supply (n : ℕ) (y : Frame Q M A) (u : ℕ → Bool) : D1Wire.Entropy.Result b :=
  match decided d y with
  | none => silent b
  | some a => (sample C z y.pub.idx.state.hist (old y.pub a.author)
      a n b (fun i ↦ u i.val)).value

def consume (n b : ℕ) (y : Frame Q M A) :=
  match decided d y with
  | none => 0
  | some a => width (dirty y.pub.idx.state.hist a) a.row.isSome n b

theorem supply_agree (y : Frame Q M A) {u v : ℕ → Bool}
    (eq : ∀ j < consume d n b y, u j = v j) :
    supply (b := b) d C z n y u = supply d C z n y v := by
  unfold supply
  unfold consume at eq
  cases pub : decided d y with
  | none => rfl
  | some a =>
    rw [pub] at eq
    have same : (fun i : Fin (width (dirty y.pub.idx.state.hist a) a.row.isSome n b) ↦ u i.val) =
        (fun i ↦ v i.val) := funext fun i ↦ eq i.val i.isLt
    simp only [same]

def sparseStep (n : ℕ) (q : Fin Q) (y : Frame Q M A) (u : ℕ → Bool) :=
  advance d k w clock q y (supply d C z n y u)

def online (x : Fin M) (n : ℕ) :=
  Sampling.run (beginAt d Q x) (sparseStep d k w clock C z n)

theorem extend (y : Frame Q M A) (ok : Shaped d y) (u : ℕ → Bool)
    (n : ℕ) (base : Block M n b) :
    ∃ x : Block M n b, supply (b := b) d C z n y u = post d C z y x := by
  unfold post supply
  cases pub : decided d y with
  | none => exact ⟨base,rfl⟩
  | some a =>
    let D := dirty y.pub.idx.state.hist a
    let bits : Bits (width D a.row.isSome n b) := fun i ↦ u i.val
    let t := (flatten D a.row.isSome n b).symm bits
    refine ⟨D1Wire.Entropy.fill base t,?_⟩
    dsimp only
    rw [← sparse_project,project_fill (ok a pub)]
    rfl

end BeeKEMVariants.Dynamic.Stream
end
