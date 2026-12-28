module

public import Proofs.BeeKEM.PPT.Words
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Computability.Probabilistic.CoinTape
public import CslibFrontier.Computability.Probabilistic.Sampling

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Turing.MultiTapeTM

private theorem count_fast (c d : ℕ) : ComputableInPolyTime
    (fun a ↦ c * ((encProd encUnary encBits a).length + 1) ^ d)
    (encProd encUnary encBits) encUnary := by
  fun_prop

theorem replay_iff (t : PPT.Test) :
    Cslib.Crypto.IsPPTTest t ↔ ∃ c d : ℕ, ∃ f : PPT.Reader,
      ComputableInPolyTime f (encProd (encProd encUnary encBits) encBits) encBool ∧
      ∀ z x, t z x =
        (BitString.uniformList (c * ((encProd encUnary encBits (z,x)).length + 1) ^ d)).map
          (fun w ↦ f ((z,x),w)) := by
  constructor
  · rintro ⟨program, fast, eq⟩
    obtain ⟨c, d, evaluate, efficient, law⟩ := fast.on.exists_seeded_evaluator
    exact ⟨c, d, fun (a, w) ↦ evaluate a w, efficient,
      fun z x ↦ (eq z x).symm.trans (law (z,x))⟩
  · rintro ⟨c, d, f, efficient, law⟩
    let count (a : ℕ × List Bool) := c * ((encProd encUnary encBits a).length + 1) ^ d
    refine ⟨fun z x ↦ (fun w ↦ f ((z,x),w)) <$> BitString.sampleList (count (z,x)),
      IsPPTOn.of_seeded (count_fast c d) efficient, ?_⟩
    intro z x
    rw [ProbComp.eval_map, BitString.eval_sampleList]
    exact (law z x).symm

end Proofs.BeeKEM.Security.PPT.Frontier
