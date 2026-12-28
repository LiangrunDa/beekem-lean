module

public import Proofs.BeeKEMVariants.D1.Wire.EngineUniversal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable {Q : ℕ}

theorem seek_suffix (i : ℕ) (rows : List Keyed) :
    ∃ used : List Keyed, rows = used ++ (seek i rows).val.2 := by
  induction rows with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨seen,eq⟩ := ih
    rw [seek]
    split_ifs
    · exact ⟨r::seen,congrArg (r :: ·) eq⟩
    · exact ⟨[r],rfl⟩
    exact ⟨[],rfl⟩

variable (C : Local) (z M : ℕ)

theorem emit_size (own : Word) (rs : List Keyed) (hs : List Aside)
    (c : List Keyed) (tail : Patch Word Word) :
    (emit C z M own rs hs c tail).val.length = rs.length+tail.length := by
  induction rs generalizing hs c with
  | nil => simp [emit]
  | cons r rs ih =>
    simp only [emit,List.length_cons,ih]
    omega

theorem packet_count (live : Bool) (g : Guide) (w : D1Tape.Batch) :
    (run C z M live g w).val.patch.length = w.rows.length+2*live.toNat := by
  have l := (allocate_cost C z w.rows).2.2
  cases live <;>
    simp [run,emit_size,l]

theorem workspace (n b : ℕ) (bank : Bank Q) (live : Bool) (j : Input Q) (u : ℕ → Bool) :
    let a := j.jobs.length
    let p := route bank live j
    let w := D1Tape.split n b live p.ids u
    let t := allocate C z w.value.rows
    let r := publish C z n b M bank live j u
    p.ids.length = a ∧ p.g.rows.length = a ∧ w.value.rows.length = a ∧ t.val.length = a ∧
      r.result.val.patch.length = a+2*live.toNat ∧
      j.jobs.length + p.ids.length + p.g.rows.length + w.value.rows.length + t.val.length +
        r.result.val.patch.length = 6*a+2*live.toNat ∧ w.value.bits.length = r.stop := by
  obtain ⟨ids,hints,_,_,_⟩ := route_spec bank live j
  obtain ⟨_,_,rows⟩ := D1Tape.split_cost n b live (route bank live j).ids u
  have m := congrArg List.length rows
  rw [List.length_map,ids] at m
  have bytes := congrArg List.length (publish_bits C z n b M bank live j u)
  rw [List.length_map,List.length_range] at bytes
  refine ⟨by rw [ids,List.length_reverse,List.length_map],
    by rw [hints,List.length_reverse,List.length_map],?_,?_,?_,?_,bytes⟩
  all_goals
    simp only [publish,packet_count,(allocate_cost ..).2.2,m,ids,hints,
      List.length_reverse,List.length_map]
  omega

theorem resident_size (Q M : ℕ) :
    (empty Q M).size = Q ∧ ((empty Q M).toList.map Array.size).sum = Q*(M+1) := by
  simp [empty]

end BeeKEMVariants.Dynamic.D1Wire.Engine
