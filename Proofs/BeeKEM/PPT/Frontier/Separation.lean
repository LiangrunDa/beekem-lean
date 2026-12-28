module

public import Proofs.BeeKEM.PPT.Frontier.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM

theorem countable_ppt_tests : {t : PPT.Test | Cslib.Crypto.IsPPTTest t}.Countable := by
  let family (p : (ℕ × ℕ) × PPT.Reader) : PPT.Test := fun z x ↦
    (BitString.uniformList (p.1.1 * ((encProd encUnary encBits (z,x)).length + 1) ^ p.1.2)).map
      (fun w ↦ p.2 ((z,x),w))
  have readers := countable_setOf_isComputable
    (encProd (encProd encUnary encBits) encBits) encBool
  refine (((Set.countable_univ (α := ℕ × ℕ)).prod readers).image family).mono ?_
  intro t ht
  obtain ⟨c,d,f,fast,law⟩ := (replay_iff t).mp ht
  exact ⟨((c,d),f),⟨Set.mem_univ _,fast.isComputable⟩,funext fun z ↦ funext fun x ↦
    (law z x).symm⟩

private theorem minority_mass (p : PMF Bool) :
    (p (if (p true).toReal ≤ 1 / 2 then true else false)).toReal ≤ 1 / 2 := by
  split
  · assumption
  · have := Cslib.Probability.PMF.toReal_true_add_toReal_false p
    linarith

theorem tick_half_laws {ι : Type} [Countable ι] (μ : ι → ℕ → PMF Word) :
    ∃ f : ℕ → Cost.Tick Bool, (∀ z, (f z).steps = 1) ∧
      ∀ t : PPT.Test, Cslib.Crypto.IsPPTTest t → ∀ a : ι, ∀ n : ℕ,
        ∃ z ≥ n, ((μ a z).bind (t z) (f z).value).toReal ≤ 1 / 2 := by
  let run (p : PPT.Test × ι) := fun z ↦ (μ p.2 z).bind (p.1 z)
  have laws := (countable_ppt_tests.prod (Set.countable_univ (α := ι))).image run
  have : Nonempty (ℕ → PMF Bool) := ⟨fun _ ↦ PMF.pure false⟩
  obtain ⟨e,cover⟩ := Set.countable_iff_exists_subset_range.mp laws
  let f : ℕ → Cost.Tick Bool := fun z ↦
    ⟨if (e (Nat.unpair z).1 z true).toReal ≤ 1 / 2 then true else false,1⟩
  refine ⟨f, fun _ ↦ rfl, ?_⟩
  intro t ht a n
  have mem : run (t,a) ∈ Set.range e := cover ⟨(t,a),⟨ht,Set.mem_univ _⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem
  refine ⟨Nat.pair i n,Nat.right_le_pair i n,?_⟩
  simp only [f,Nat.unpair_pair,hi]
  exact minority_mass (run (t,a) (Nat.pair i n))

theorem tick_half_often :
    ∃ f : ℕ → Cost.Tick Bool, (∀ z, (f z).steps = 1) ∧
      ∀ t : PPT.Test, Cslib.Crypto.IsPPTTest t → ∀ x : Word, ∀ n : ℕ,
        ∃ z ≥ n, (t z x (f z).value).toReal ≤ 1 / 2 := by
  simpa only [PMF.pure_bind] using tick_half_laws (fun (x : Word) _ ↦ PMF.pure x)

theorem tick_not_ppt :
    ∃ f : ℕ → Cost.Tick Bool, (∀ z, (f z).steps = 1) ∧
      ¬ Cslib.Crypto.IsPPTTest (fun z _ ↦ PMF.pure (f z).value) := by
  obtain ⟨f,one,hard⟩ := tick_half_often
  refine ⟨f,one,fun fast ↦ ?_⟩
  obtain ⟨z,_,bad⟩ := hard _ fast [] 0
  norm_num [PMF.pure_apply_self] at bad

end Proofs.BeeKEM.Security.PPT.Frontier
