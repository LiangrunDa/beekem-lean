module

public import Proofs.BeeKEMVariants.D1.Simulation.InstantiationProgram

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements.Instantiation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret PPT PPT.Frontier
open scoped NNReal Cslib.Probability.PMF

variable {p n t : ℕ → ℕ} [∀ z, NeZero (p z)]

namespace Ranked

variable (d : Ranked p n t) (e : Stretch t n)

def residues (p t : ℕ → ℕ) [∀ z, NeZero (p z)] (z : ℕ) :=
  (fair (Fin (p z))).map fun i ↦ (i.val : ZMod (2^(t z)))

def hidden (z : ℕ) : PMF Word :=
  (fair (ZMod (p z))).map fun a ↦ d.extract (z,d.pub z a)

theorem hidden_eq (z : ℕ) : d.hidden z = (residues p t z).map (word (t z)) := by
  unfold hidden residues
  rw [show fair (Fin (p z)) = (fair (ZMod (p z))).map (d.rank z) from
    (Probability.PMF.uniformOfFintype_map_equiv (d.rank z)).symm,PMF.map_comp,PMF.map_comp]
  exact congrArg (fun f ↦ (fair (ZMod (p z))).map f) (funext (d.extract_eq z))

theorem extracted : ComputationallyIndistinguishable d.hidden (fun z ↦ toss (t z)) := by
  have eq : d.hidden = fun z ↦ (residues p t z).map (word (t z)) := funext d.hidden_eq
  rw [eq, show (fun z ↦ toss (t z)) =
    (fun z ↦ (fair (ZMod (2^(t z)))).map (word (t z))) from
    funext (fun z ↦ (equal_bits _).symm)]
  exact close (residues p t) (fun z ↦ fair (ZMod (2^(t z))))
    (fun z ↦ mod_close z _ _ (d.entropy z)) (fun z a ↦ PMF.pure (word (t z) a))

def output (z : ℕ) : PMF Word :=
  (fair (ZMod (p z))).map fun a ↦ d.finish e (z,d.pub z a)

theorem finished (prg : PRG e) :
    ComputationallyIndistinguishable (d.output e) (fun z ↦ toss (n z)) := by
  have h := d.extracted.map (f := fun z w ↦ e.expand (z,w)) e.time
  have eq : (fun z ↦ (d.hidden z).map (fun w ↦ e.expand (z,w))) = d.output e := by
    funext z
    unfold hidden output
    rw [PMF.map_comp]
    rfl
  rw [eq] at h
  exact h.trans prg

end Ranked
end BeeKEMVariants.Dynamic.Requirements.Instantiation
end
