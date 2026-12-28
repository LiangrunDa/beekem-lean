module

public import Proofs.BeeKEMVariants.D1.Stream.ObservedScore
public import Proofs.BeeKEMVariants.D1.Simulation.WitnessRouting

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

variable {B : ℕ → Type} (p : Inputs S W m t r) (cap : ℕ → ℕ)
    (g : Labels) (link : D1Transit.Program) (s l : ℕ → ℕ)
    (a : Machine.Program) (V : Side.Family P bits m r B)

def coupled : Prop :=
  ∀ z k (w : ℕ → Bool) (u : Bits (r z)) (x : Bits (s z)) (y : Bits (l z))
    (clock : Side.Clock bits t z) (stream : Fin (t z+1) → ℕ → Bool),
    let f := Routing.network s m t cap g link
    let model := Side.machine S W m r a
    let c := Routing.client S W g link x y (model z u) t cap
    let d := observe f z (m z) (List.ofFn x ++ List.ofFn y) (List.ofFn u) a
    let o := Stage.anchorAt m z
    ∃ X J, Physical p o c d k w clock stream X J (cap z) ∧
      Routing.Match p g link model k w u x y clock X cap J ∧
      (Side.game p f (Side.total s l) z).run (Side.player V t z)
        k w (u,clock,D1Transit.join x y,X) =
          result d (sampled p d o k w clock stream (t z+1))

theorem couple (fits : Send.fits S W cap)
    (same : ∀ z, Side.player V t z = Side.player (Side.machine S W m r a) t z) :
    coupled p cap g link s l a V := by
  intro z k w u x y clock stream f model c d o
  have sim : Simulates S W z c d := observes S W f z m r (List.ofFn x ++ List.ofFn y) u a
  obtain ⟨X,J,wit⟩ := Stream.witness p sim o k w clock stream
  refine ⟨X,J,physical p o c d k w clock stream X J (fits z) sim wit,
    Routing.from_witness p g link model k w u x y clock X J d wit fits,?_⟩
  rw [same z]
  refine (exact_run p f (Side.total s l) z k w model u clock (D1Transit.join x y) X).trans ?_
  rw [D1Transit.join_eq]
  exact wit.output

end Augmented

end BeeKEMVariants.Dynamic.Stream
end
