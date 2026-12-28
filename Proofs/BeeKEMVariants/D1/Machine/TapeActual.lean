module

public import Proofs.BeeKEMVariants.D1.Stream.Issue
public import Proofs.BeeKEMVariants.D1.Machine.TapeReady

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

open Stage

variable {M Q : ℕ} {t t' : Coins n b} {u : ℕ → Bool} {r : Read Batch}
    {h : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}

theorem agree_of_describe
    (same : describe live (d.sort (· ≤ ·)) t = describe live (d.sort (· ≤ ·)) t') :
    Agree d live t t' := by
  have eq : (d.sort (· ≤ ·)).map (rowOf t) = (d.sort (· ≤ ·)).map (rowOf t') :=
    congrArg Bundle.rows same
  have hit (i : ℕ) (hi : i ∈ d) : rowOf t i = rowOf t' i :=
    List.map_eq_map_iff.mp eq i ((Finset.mem_sort _).mpr hi)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro on
    have main := congrArg Bundle.own same
    simpa [describe,on] using main
  · intro i hi
    exact List.ofFn_injective (congrArg Triple.key (hit i hi))
  · intro i hi side
    cases side with
    | false => exact List.ofFn_injective (congrArg Triple.left (hit i hi))
    | true => exact List.ofFn_injective (congrArg Triple.right (hit i hi))
  · intro on
    have last := congrArg Bundle.last same
    simpa [describe,on] using last
  · intro on
    have word := congrArg Bundle.word same
    simpa [describe,on] using word

theorem Ready.produce (ok : Ready (dirty h a) a.row.isSome n b u r)
    (same : describe a.row.isSome ((dirty h a).sort (· ≤ ·)) t = r.value)
    (C : Local) (z : ℕ) (old : ℕ → Patch Word Word) :
    Entropy.produce C z t (Recover.layout (h.publish a) h.rank) h.rank (h.inbox a.author)
      old a.row.isSome = Entropy.sample C z h old a n b (fun i ↦ u i.val) :=
  Entropy.produce_eq C z _ _ _ _ (agree_of_describe (same.trans ok.value))

theorem Ready.sample (ok : Ready (dirty h a) a.row.isSome n b u r)
    (C : Local) (z : ℕ) (old : ℕ → Patch Word Word) :
    let used := sparseCoins
      ((flatten (dirty h a) a.row.isSome n b).symm (fun i ↦ u i.val))
    r.value = describe a.row.isSome ((dirty h a).sort (· ≤ ·)) used ∧
      Entropy.sample C z h old a n b (fun i ↦ u i.val) =
        Entropy.produce C z used (Recover.layout (h.publish a) h.rank) h.rank
          (h.inbox a.author) old a.row.isSome ∧
      (Entropy.sample C z h old a n b (fun i ↦ u i.val)).cost.randomBits n b = r.stop := by
  exact ⟨ok.value,rfl,(Entropy.sample_cost ..).trans ok.stop.symm⟩

end BeeKEMVariants.Dynamic.D1Tape
