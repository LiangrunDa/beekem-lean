module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartStrict

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

open Finset
open scoped Finset

namespace Departures

variable {g : DAG}

theorem TogetherIn.between (pair : TogetherIn g s a c) (hk : k ∈ s)
    (ak : a < k) (kc : k ≤ c) : TogetherIn g s a k := by
  obtain ⟨b,sub,ha,hc⟩ := pair
  let z := insert k b
  have inc : b ⊆ z := subset_insert _ _
  have mem : k ∈ z := mem_insert_self _ _
  have hit : ∃ e ∈ g.batch b, e ∈ g.batch z := by
    have ce := (mem_filter.mp (g.cut_mem (show z.Nonempty from ⟨_,mem⟩))).1
    rcases le_or_gt (g.cut z) c with le|gt
    · exact ⟨_,hc,mem_filter.mpr ⟨inc (g.batch_sub _ hc),le⟩⟩
    have old := (mem_insert.mp ce).resolve_left (kc.trans_lt gt).ne'
    exact ⟨_,mem_filter.mpr ⟨old,((mem_filter.mp hc).2.trans gt.le)⟩,
      mem_filter.mpr ⟨ce,le_rfl⟩⟩
  obtain ⟨e,he,hz⟩ := hit
  have first := TogetherIn.same_batch (show TogetherIn g z a e from ⟨b,inc,ha,he⟩) hz
  exact ⟨z,insert_subset hk sub,first,mem_filter.mpr ⟨mem,(mem_filter.mp first).2.trans ak.le⟩⟩

omit [DecidableEq U] in
theorem earlier (sub : s ⊆ v) (hc : c ∈ s) (ac : a < c)
    (del : (N.msg c).Removes y) :
    ∃ l ∈ v, a < l ∧ l ≤ c ∧ (N.msg l).Removes y ∧
      ∀ e ∈ v, a < e → e < l → ¬ (N.msg e).Removes y := by
  classical
  let later := v.filter fun e ↦ a < e ∧ (N.msg e).Removes y
  have present : c ∈ later := mem_filter.mpr ⟨sub hc,ac,del⟩
  have nonempty : later.Nonempty := ⟨c,present⟩
  obtain ⟨mem,lt,rem⟩ := mem_filter.mp (later.min'_mem nonempty)
  exact ⟨_,mem,lt,later.min'_le c present,rem,
    fun e he ae ek gone ↦ ek.not_ge (later.min'_le e (mem_filter.mpr ⟨he,ae,gone⟩))⟩

end Departures

end Proofs.BeeKEM.Security.Proximity
