module

public import Proofs.BeeKEMVariants.D1.Simulation.InstantiationPublic
public import Proofs.BeeKEMVariants.D1.Simulation.InstantiationExtract

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements.Instantiation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret PPT PPT.Frontier
open scoped NNReal Cslib.Probability.PMF

variable {p n t : ℕ → ℕ} [∀ z, NeZero (p z)]

namespace Ranked

variable (d : Ranked p n t) (e : Stretch t n)

def uniformExp (p : ℕ → ℕ) [∀ z, NeZero (p z)] (z : ℕ) := fair (ZMod (p z))

def challenge (real : Bool) (z : ℕ) (a b : ZMod (p z)) : PMF Word :=
  if real then PMF.pure (d.withKeys z a b (d.pub z (a*b)))
  else (uniformExp p z).map fun c ↦ d.withKeys z a b (d.pub z c)

def triple (x : ∀ z, PMF (ZMod (p z))) (real : Bool) (z : ℕ) : PMF Word :=
  (x z).bind fun a ↦ (x z).bind (d.challenge real z a)

def DDH : Prop := ComputationallyIndistinguishable (d.triple (uniformExp p) true)
  (d.triple (uniformExp p) false)

include d in
theorem sample_close (z : ℕ) :
    dist (sample p n z) (uniformExp p z) ≤ (1/2 : ℝ)^z := by
  rw [sample,tape_law]
  apply mod_close
  rw [coins,pow_add]
  exact Nat.mul_le_mul_right _ (d.fits z)

theorem shift (b : Bool) :
    ComputationallyIndistinguishable (d.triple (sample p n) b)
      (d.triple (uniformExp p) b) :=
  close_pair _ _ d.sample_close (d.challenge b)

def post (z : ℕ) (w : Word) :=
  let a := unpair w
  frame (a.1, d.finish e (z,a.2))

theorem post_time : FastOp (fun a ↦ d.post e a.1 a.2) := by
  have u := unpair_time.comp (snd encUnary encBits)
  exact frame_time.comp (u.fst'.prod ((d.finish_time e).comp ((fst _ _).prod u.snd')))

theorem post_keys (z : ℕ) (a b : ZMod (p z)) (v : Word) :
    d.post e z (d.withKeys z a b v) = d.withKeys z a b (d.finish e (z,v)) := by
  rw [post,withKeys,unpair_frame]
  rfl

theorem real_eq (z : ℕ) :
    (d.triple (sample p n) true z).map (d.post e z) =
      experiment (coins n) n d.gen (d.derive e) true z := by
  simp only [triple,sample,PMF.map_bind,PMF.bind_map,Function.comp_def,challenge,↓reduceIte,
    PMF.pure_map,d.post_keys,experiment,d.gen_eq,derive,d.power]
  apply congrArg (fun f ↦ (toss (coins n z)).bind f)
  funext x
  apply congrArg (fun f ↦ (toss (coins n z)).bind f)
  funext y
  rw [mul_comm]
  exact (PMF.map_const (toss (n z)) (d.withKeys z (BitString.binaryValue x)
    (BitString.binaryValue y) (d.finish e (z,d.pub z ((BitString.binaryValue y : ZMod (p z)) *
      BitString.binaryValue x))))).symm

theorem independent_eq (z : ℕ) :
    (d.triple (sample p n) false z).map (d.post e z) = (d.output e z).bind (d.pair z) := by
  rw [d.paired_law]
  simp only [triple,challenge,Bool.false_eq_true,↓reduceIte,PMF.map_bind,PMF.map_comp,
    Function.comp_def,d.post_keys,output]
  rfl

theorem hkr (ddh : d.DDH) (prg : PRG e) :
    WordHKR (coins n) n (d.source e).gen (d.source e).derive := by
  have triple_eq := (d.shift true).trans (ddh.trans (d.shift false).symm)
  have lifted := triple_eq.map (f := d.post e) (d.post_time e)
  have last := d.paired (d.finished e prg)
  simp only [d.real_eq,d.independent_eq] at lifted
  simp only [d.ideal e] at last
  exact lifted.trans last

theorem game {m q r : ℕ → ℕ} (hm : Fast m) (hq : Fast q) (hr : Fast r)
    (ddh : d.DDH) (prg : PRG e)
    {A : ℕ → Type} {C : D1Port.Family (d.source e).suite n m r A}
    (ok : D1Port.Uniform (d.source e).setup (d.source e).wire m q r C) :
    Conforms ((d.source e).inputs hm hq hr) C :=
  (d.source e).game hm hq hr (d.hkr e ddh prg) ok

end Ranked
end BeeKEMVariants.Dynamic.Requirements.Instantiation
end
