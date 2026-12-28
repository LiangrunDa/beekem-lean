module

public import Proofs.BeeKEMVariants.D1.Simulation.RequirementsReady
public import CslibFrontier.Probability.StatisticalDistance.UniformMod
public import CslibFrontier.Probability.UniformNat
public import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Probabilistic.UniformNat

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements.Instantiation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret PPT PPT.Frontier
open scoped NNReal Cslib.Probability.PMF

theorem close {A : ℕ → Type} [∀ z, Fintype (A z)] (x y : ∀ z, PMF (A z))
    (h : ∀ z, dist (x z) (y z) ≤ (1 / 2 : ℝ)^z) (K : ∀ z, A z → PMF Word) :
    ComputationallyIndistinguishable (fun z ↦ (x z).bind (K z)) (fun z ↦ (y z).bind (K z)) := by
  apply computationallyIndistinguishable_iff_tests.mpr
  intro test _
  have neg := negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)
  refine negligible_of_le (neg.add neg) fun z ↦ ?_
  dsimp only [Pi.add_apply]
  rw [PMF.bind_bind, PMF.bind_bind]
  let f := fun a ↦ (K z a).bind (test z)
  let X := (x z).bind f
  let Y := (y z).bind f
  have step : dist X Y ≤ (1 / 2 : ℝ)^z :=
    (Probability.PMF.dist_bind_le (x z) (y z) f).trans (h z)
  rw [Probability.PMF.dist_eq,Fintype.sum_bool] at step
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  change |(X true).toReal - (Y true).toReal| ≤ _
  linarith [abs_nonneg ((X false).toReal - (Y false).toReal)]

theorem close_pair {A : ℕ → Type} [∀ z, Fintype (A z)] (x y : ∀ z, PMF (A z))
    (h : ∀ z, dist (x z) (y z) ≤ (1 / 2 : ℝ)^z) (K : ∀ z, A z → A z → PMF Word) :
    ComputationallyIndistinguishable
      (fun z ↦ (x z).bind fun a ↦ (x z).bind (K z a))
      (fun z ↦ (y z).bind fun a ↦ (y z).bind (K z a)) := by
  apply (close x y h (fun z a ↦ (x z).bind (K z a))).trans
  have eq (v : ∀ z, PMF (A z)) :
      (fun z ↦ (y z).bind fun a ↦ (v z).bind (K z a)) =
      (fun z ↦ (v z).bind fun b ↦ (y z).bind fun a ↦ K z a b) :=
    funext (fun z ↦ PMF.bind_comm (y z) (v z) (K z))
  rw [eq x, eq y]
  exact close x y h _

abbrev fair (A : Type) [Fintype A] [Nonempty A] := Probability.PMF.uniformOfFintype A

theorem mod_close (z N q : ℕ) [NeZero N] [NeZero q] (wide : q * 2^z ≤ N) :
    dist ((fair (Fin N)).map fun i ↦ (i.val : ZMod q)) (fair (ZMod q)) ≤ (1 / 2 : ℝ)^z := by
  refine (Probability.PMF.dist_map_natCast_uniformOfFintype_le_div N q).trans ?_
  have posN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [div_pow,one_pow,div_le_div_iff₀ posN (by positivity),one_mul]
  exact_mod_cast wide

theorem tape_law (L p : ℕ) [NeZero p] :
    (toss L).map (fun w ↦ (BitString.binaryValue w : ZMod p)) =
      (fair (Fin (2^L))).map fun i ↦ (i.val : ZMod p) := by
  rw [toss_eq]
  exact (PMF.map_comp BitString.binaryValue (BitString.uniformList L)
    (Nat.cast : ℕ → ZMod p)).symm.trans
    ((congrArg (PMF.map (Nat.cast : ℕ → ZMod p))
      (BitString.uniformList_binaryValue L)).trans (PMF.map_comp ..))

def word (t : ℕ) (a : ZMod (2^t)) : Word := BitString.binaryWord t a.val

theorem equal_bits (t : ℕ) : (fair (ZMod (2^t))).map (word t) = toss t := by
  have fin := Probability.PMF.uniformOfFintype_fin_bind (2^t)
    (fun i ↦ PMF.pure (BitString.binaryWord t i))
  have repr : (fair (ZMod (2^t))).map (word t) =
      ((fair (Fin (2^t))).map Fin.val).map (BitString.binaryWord t) := by
    rw [PMF.map_comp]
    exact fin.symm
  rw [repr, fair, ← BitString.uniformList_binaryValue, PMF.map_comp, toss_eq]
  unfold BitString.uniformList
  rw [PMF.map_comp]
  apply congrArg (fun f ↦ PMF.map f _)
  funext x
  simpa only [Function.comp_apply,List.length_ofFn] using BitString.binaryWord_binaryValue (List.ofFn x)

end BeeKEMVariants.Dynamic.Requirements.Instantiation
end
