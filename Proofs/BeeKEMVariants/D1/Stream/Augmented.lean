module

public import Proofs.BeeKEMVariants.D1.Stream.Physical
public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingVerified

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Augmented

open Cslib Turing.MultiTapeTM ComputableInPolyTime ScalarTransfer
open D1Wire Feedback D1Transit
variable {s l cap : ℕ → ℕ}

def observe (f : Side.Feed) (z n : ℕ) (seed tape : Word) (a : Machine.Program) :
    Client (n+1) Word Word Word (Side.Memo Machine.Cell) where
  init :=
    let note := f.start (z,seed)
    (note,Machine.beginAt a (clientInput z tape [] (pair (bitsOf (M:=n+1) .ready) note.2)))
  move h := Machine.decideAt a n h.2
  react h y :=
    let req := (command requestCode (Machine.decideAt a n h.2)).2.2
    let note := f.tick (h.1.1,req,bitsOf y)
    (note,Machine.next a h.2 (pair (bitsOf y) note.2))

theorem observes (S : Setup P bits) (W : Wire P) (f : Side.Feed) (z : ℕ)
    (m r : ℕ → ℕ) (v : Word) (u : Bits (r z)) (a : Machine.Program) :
    Simulates S W z (Side.client S W f z v (Side.machine S W m r a z u))
      (observe f z (m z) v (List.ofFn u) a) := by
  refine ⟨rfl,rfl,?_⟩
  intro i y
  simp only [observe,Side.client,Side.machine,Machine.policy,Side.showReply,bitsOf_eq]

end Augmented

end BeeKEMVariants.Dynamic.Stream
end
