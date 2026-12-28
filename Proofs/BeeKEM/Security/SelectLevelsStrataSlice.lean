module

public import Proofs.BeeKEM.Security.SelectLevelsStrataCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

noncomputable def slice (q : Nat) (hh : 0 < h) (v : BeeKEM.Sample (User m) P)
    (d : Nat) (p : P.PK) : Finset (Address m q h) := by
  classical
  exact univ.filter fun a ↦ altitude a = d ∧
    ∃ s t, IssuedAt v.net v.ops v.seen p t ∧ Ancestor v.net v.ops v.seen s t ∧
      place q hh v.net s = some a

theorem in_slice :
    a ∈ slice q hh v d p ↔ altitude a = d ∧
      ∃ s t, IssuedAt v.net v.ops v.seen p t ∧ Ancestor v.net v.ops v.seen s t ∧
        place q hh v.net s = some a := by
  classical
  simp only [slice,mem_filter,mem_univ,true_and]

theorem slice_root (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (reserved : Reserved hh v c a) :
    a ∈ slice q hh v (altitude a) (τ.key (v.net.materialize (v.net.dag.past c)).depth) := by
  obtain ⟨s,path,atS⟩ := reserved
  exact in_slice.mpr ⟨rfl,s,.layer c 0,⟨mem,(head_layer mem v.honest sent).1⟩,path,atS⟩

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))
include ok inj

theorem slice_le (given : Issued v j p) (mem : a ∈ slice q hh v d p) : d ≤ j := by
  obtain ⟨eq,s,t,dst,path,place⟩ := in_slice.mp mem
  rw [← eq,altitude_of_place place]
  exact (Ancestor.height path).trans_eq (same_height ok inj given dst)

theorem slice_below (given : Issued v j p) (low : j < d) : slice q hh v d p = ∅ :=
  eq_empty_of_forall_notMem fun _ mem ↦ low.not_ge (slice_le ok inj given mem)

theorem slice_self (given : Issued v j p) : (slice q hh v j p).card = 1 := by
  obtain ⟨r,src,eq⟩ := given
  obtain ⟨a,place,_⟩ := ok.lookup src
  have one : slice q hh v j p = {a} := by
    apply eq_singleton_iff_unique_mem.mpr
    constructor
    · exact in_slice.mpr ⟨(altitude_of_place place).trans eq,r,r,src,.refl,place⟩
    intro b hb
    obtain ⟨kind,z,t,dst,path,atZ⟩ := in_slice.mp hb
    have same : z = t := by
      by_contra ne
      have lt := Ancestor.shorter path ne
      rw [← altitude_of_place atZ,kind,same_height ok inj ⟨r,src,eq⟩ dst] at lt
      exact Nat.lt_irrefl _ lt
    subst z
    exact Option.some.inj (atZ.symm.trans ((same_place ok inj dst src).trans place))
  rw [one,card_singleton]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
