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

def sample (p n : ℕ → ℕ) (z : ℕ) : PMF (ZMod (p z)) :=
  (toss (coins n z)).map fun w ↦ (BitString.binaryValue w : ZMod (p z))

def withKeys (z : ℕ) (a b : ZMod (p z)) (v : Word) :=
  frame (frame (d.pub z a,d.pub z b),v)

def pair (z : ℕ) (v : Word) : PMF Word :=
  (sample p n z).bind fun a ↦ (sample p n z).map fun b ↦ d.withKeys z a b v

def attach (z : ℕ) (v : Word) : ProbComp Word := do
  let x ← BitString.sampleList (coins n z)
  (fun y ↦ frame (frame ((d.gen (z,x)).1,(d.gen (z,y)).1),v)) <$>
    BitString.sampleList (coins n z)

private theorem twice {L : ℕ → ℕ} (hl : Fast L)
    (f : (ℕ × Word) → Word → Word → Word)
    (hf : ComputableInPolyTime (fun a ↦ f a.1.1 a.1.2 a.2)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits) :
    IsPPTOn (encProd encUnary encBits) encBits (fun a ↦ do
      let x ← BitString.sampleList (L a.1)
      f a x <$> BitString.sampleList (L a.1)) := by
  have one : ComputableInPolyTime (fun a ↦ L a.1) (encProd encUnary encBits) encUnary :=
    hl.comp (fst _ _)
  have two : ComputableInPolyTime (fun a ↦ L a.1.1)
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    hl.comp (fst (encProd encUnary encBits) encBits).fst'
  have post := two.sampleList.map_with (right := encBits) (f := fun a ↦ f a.1 a.2) hf
  exact one.sampleList.bind_with
    (second := fun a x ↦ f a x <$> BitString.sampleList (L a.1)) post

theorem attach_time : IsPPT encBits d.attach := by
  have u := fst (encProd (encProd encUnary encBits) encBits) encBits
  have z := u.fst'.fst'
  have h := (d.gen_time.comp (z.prod u.snd')).fst'
  have k := (d.gen_time.comp (z.prod (snd _ encBits))).fst'
  exact twice d.coins_time (fun a x y ↦ frame
    (frame ((d.gen (a.1,x)).1,(d.gen (a.1,y)).1),a.2))
    (frame_time.comp ((frame_time.comp (h.prod k)).prod u.fst'.snd'))

theorem attach_eval (z : ℕ) (v : Word) : ProbComp.eval (d.attach z v) = d.pair z v := by
  simp only [attach,ProbComp.eval_bind,ProbComp.eval_map,BitString.eval_sampleList,
    pair,sample,toss_eq,PMF.bind_map,PMF.map_comp,Function.comp_def,
    d.gen_eq,withKeys]

theorem paired {x y : ℕ → PMF Word} (h : ComputationallyIndistinguishable x y) :
    ComputationallyIndistinguishable (fun z ↦ (x z).bind (d.pair z))
      (fun z ↦ (y z).bind (d.pair z)) := by
  simpa only [d.attach_eval] using h.bind d.attach_time

theorem paired_law (z : ℕ) (v : PMF Word) :
    v.bind (d.pair z) =
      (sample p n z).bind fun a ↦ (sample p n z).bind fun b ↦ v.map (d.withKeys z a b) := by
  unfold pair
  rw [PMF.bind_comm]
  apply congrArg (fun f ↦ (sample p n z).bind f)
  funext a
  simp only [← PMF.bind_pure_comp,Function.comp_def]
  rw [PMF.bind_comm]

theorem ideal (z : ℕ) :
    (toss (n z)).bind (d.pair z) =
      experiment (coins n) n d.gen (d.derive e) false z := by
  rw [d.paired_law]
  simp only [sample,PMF.bind_map,Function.comp_def,experiment,d.gen_eq,Bool.false_eq_true,
    ↓reduceIte]
  rfl

end Ranked
end BeeKEMVariants.Dynamic.Requirements.Instantiation
end
