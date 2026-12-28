module

public import Proofs.BeeKEMVariants.D1.Simulation.SideArena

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

open MeasureTheory
open Live.Wide.Select.Lottery.AddressSampler (finite_preserving)

attribute [local instance] Play.Tape.space

theorem preserving {X K Y X' K' Y' : Type} [Fintype X] [Fintype K] [Fintype Y]
    [Fintype X'] [Fintype K'] [Fintype Y'] (e : X × K × Y ≃ X' × K' × Y') :
    MeasurePreserving e (Play.Tape.law X K Y) (Play.Tape.law X' K' Y') :=
  finite_preserving e

theorem probability {X K Y X' K' Y' T : Type} [Fintype X] [Fintype K] [Fintype Y]
    [Fintype X'] [Fintype K'] [Fintype Y'] (e : X × K × Y ≃ X' × K' × Y')
    (a : X × K × Y → T) (c : X' × K' × Y' → T) (same : ∀ o, a o = c (e o)) (E : T → Prop) :
    (Play.Tape.law X K Y).real {o | E (a o)} = (Play.Tape.law X' K' Y').real {o | E (c o)} := by
  have match_event : {o | E (a o)} = e ⁻¹' {o | E (c o)} := by
    ext o
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,same]
  rw [match_event,measureReal_def,measureReal_def,
    (preserving e).measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]

variable (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    (f : Feed) (V : Family P bits m r A) (z k : ℕ)

local notation "G" => game p f s z
local notation "C" => D1.game (inputs p hs) z
local notation "pv" => D1.player (q := q) (composite S W f s V) z

open scoped BigOperators Classical in

theorem independent (E : Samples S q m r s z → Prop) :
    (law p s z).real {o | E o} =
      𝔼 u, 𝔼 g, 𝔼 v, 𝔼 X, if E (u,g,v,X) then (1 : ℝ) else 0 := by
  refine (Play.Tape.law_mean (fun u g y ↦ E (u,g,y))).trans ?_
  refine Finset.expect_congr rfl (fun u _ ↦ Finset.expect_congr rfl (fun g _ ↦ ?_))
  simpa using Finset.expect_product Finset.univ Finset.univ
    (fun y : Bits (s z) × Supply S q m z ↦ if E (u,g,y) then (1 : ℝ) else 0)

theorem event_eq (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop) :
    (law p s z).real {o | E ((G).run (player V q z) k w o)} =
      (D1.law (inputs p hs) z).real {o | E ((C).run pv k w o)} :=
  probability (repack (r z) (s z) (Clock bits q z) (Supply S q m z))
    ((G).run (player V q z) k w) ((C).run pv k w) (run_eq p hs f V z k w) E

theorem output_eq (b : Bool) (w : ℕ → Bool) :
    (G).outputProb (law p s z) (player V q z) k b w =
      (C).outputProb (D1.law (inputs p hs) z) pv k b w :=
  event_eq p hs f V z k w (Game.Accept k b)

theorem success_eq (b : Bool) :
    (G).success (law p s z) (player V q z) k b =
      (C).success (D1.law (inputs p hs) z) pv k b :=
  event_eq p hs f V z k (fun _ ↦ b) (Game.Wins k b)

theorem ki_eq :
    (G).ki (law p s z) (player V q z) k =
      (C).ki (D1.law (inputs p hs) z) pv k := by
  exact congrArg₂ (fun x y : ℝ ↦ |x-y|) (output_eq p hs f V z k true (fun _ ↦ true))
    (output_eq p hs f V z k true (fun _ ↦ false))

theorem advantage_eq :
    (G).advantage (law p s z) (player V q z) k =
      (C).advantage (D1.law (inputs p hs) z) pv k := by
  exact congrArg₂ (fun x y : ℝ ↦ (x+y)/2) (success_eq p hs f V z k true)
    (success_eq p hs f V z k false)

end BeeKEMVariants.Dynamic.Side
