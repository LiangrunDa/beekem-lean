module

public import Proofs.BeeKEM.Security.SelectLevelsReplayHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

open Cost (someOf someOf_steps)
open Cost.Path (gather gather_steps gather_value)

variable {L : Type} [DecidableEq L] (z : Tags L m q h) (M : Profile m q) (i : Slot q)

def offers (p : L) : Tick Bool :=
  let all := gather fun j : Index m q h ↦ ⟨(code m q h).symm j,1⟩
  let result := someOf all.value fun a ↦
    ⟨decide (z a = p) && (Evidence.earlier i a && M.mark a),14⟩
  ⟨result.value,all.steps + result.steps + 2⟩

theorem offers_iff (p : L) :
    (offers z M i p).value = true ↔ ∃ a ∈ Evidence.group z p, old i a ∧ M.mark a = true := by
  simp only [offers,gather_value,Cost.someOf_true,Bool.and_eq_true,decide_eq_true_eq,
    Evidence.earlier_iff,Evidence.mem_group]
  exact ⟨fun ⟨a,_,yes⟩ ↦ ⟨a,yes⟩,fun ⟨a,yes⟩ ↦
    ⟨a,List.mem_ofFn.mpr ⟨code m q h a,Equiv.symm_apply_apply _ _⟩,yes⟩⟩

def offerFee (N : Nat) := N*4+1 + scanBound N 14 + 2

theorem offers_steps (p : L) : (offers z M i p).steps ≤ offerFee (count m q h) := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (gather_steps (p := 1) (fun _ ↦ le_rfl))
  exact someOf_steps (by rw [gather_value,List.length_ofFn]) (fun _ _ ↦ le_rfl)

def checkRows (ps : List (List L)) : Tick Bool :=
  let all := every ps.zipIdx fun r ↦
    let test := every r.1 (offers z M i)
    ⟨!decide (r.2 + 1 < M.keep i) || test.value,test.steps+6⟩
  ⟨all.value,all.steps + 4*ps.length + 2⟩

def Supports (M : Profile m q) (i : Slot q) (rs : List (List (Finset (Address m q h)))) :=
  ∀ l ps, rs[l]? = some ps → l+1 < M.keep i →
    ∀ s ∈ ps, ∃ a ∈ s, old i a ∧ M.mark a = true

theorem checkRows_iff (ps : List (List L)) :
    (checkRows z M i ps).value = true ↔ Supports M i (ps.map (List.map (Evidence.group z))) := by
  simp only [checkRows,Cost.every_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    not_lt,offers_iff,Supports,List.getElem?_map]
  constructor
  · intro ok l ys mem lt s hs
    obtain ⟨xs,atL,rfl⟩ := Option.map_eq_some_iff.mp mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact (ok (xs,l) (List.mem_zipIdx_iff_getElem?.mpr atL)).resolve_left
      (Nat.not_le_of_lt lt) p hp
  intro ok r mem
  refine or_iff_not_imp_left.mpr fun lt p hp ↦ ?_
  exact ok r.2 _ (Option.map_eq_some_iff.mpr
    ⟨r.1,List.mem_zipIdx_iff_getElem?.mp mem,rfl⟩) (Nat.lt_of_not_le lt) _
      (List.mem_map_of_mem hp)

def rowsFee (q N : Nat) :=
  scanBound (q+3) (scanBound (q+2) (offerFee N)+6) + 4*(q+3) + 2

theorem checkRows_steps {ps : List (List L)} (len : ps.length ≤ q+3)
    (boxes : ∀ xs ∈ ps, xs.length ≤ q+2) :
    (checkRows z M i ps).steps ≤ rowsFee q (count m q h) := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ len)
  apply every_steps (by simpa using len)
  intro r mem
  have inside := List.mem_iff_getElem?.mpr ⟨_,List.mem_zipIdx_iff_getElem?.mp mem⟩
  exact Nat.add_le_add_right (every_steps (boxes _ inside) fun _ _ ↦ offers_steps z M i _) 6

theorem rows_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ rowsFee (q z) (N z)) :=
  let width := pq.add (PolyBound.const 3)
  let price := ((((pn.mul (PolyBound.const 4)).add (PolyBound.const 1)).add
    (scan_poly pn (PolyBound.const 14))).add (PolyBound.const 2))
  let xs := (scan_poly (pq.add (PolyBound.const 2)) price).add (PolyBound.const 6)
  ((scan_poly width xs).add ((PolyBound.const 4).mul width)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
