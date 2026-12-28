module

public import Proofs.BeeKEM.Security.CommonPackProbe
public import Proofs.BeeKEM.Security.CommonPackRepeat

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Mass

theorem RowPlan.strong (D : RowPlan m q B) (pos : 0 < B) (k : Nat)
    (use : Access m) {p : Residual.Rule m} (permit : Admits p k) :
    Strong (D.earliest pos k use) p (fun a c ↦ use a c = true) := by
  let J := D.earliest pos k use
  have hit (r : Fin (B*2^(q+1))) (t) (yes : (probe J p r).Accept t) :
      ValidMask use k t (J.mask r) := by
    obtain ⟨⟨_,ok⟩,choose⟩ := (probe_iff ..).mp yes
    change ValidMask use k t (D.mask r)
    rw [(D.choose_iff pos k use t r).mp choose,D.mask_label]
    exact (fits_iff ..).mp ok
  refine ⟨permit,?_,?_,fun _ _ _ yes ↦ (hit _ _ yes).2⟩
  · intro t _ _ _
    rw [show (Finset.univ.filter fun r ↦ J.choose t r) = {D.label (D.first pos k use t) t} by
      ext r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact D.choose_iff pos k use t r,Finset.card_singleton]
  · intro r t yes i a c read ask up
    exact (hit r t yes).1 i ⟨⟨a,c,read,ask⟩,a,up⟩

namespace Online

open ScanRows (group row)

variable (D : Online m q B) (pos : 0 < B) {f : Slice m q} (valid : Causal f)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (use : Access m)

include valid

theorem learned_probe (p : Residual.Rule m) :
    let J := (D.planWith f).earliest pos k use
    SafeComplete (D.scan.searchWith f hh g fill k A pad).decoder
      (Components.active (probe J p) k hh g fill A pad) := by
  intro J j b r v clean yes
  let R := D.scan.searchWith f hh g fill k A pad
  let t := transcript (J.mask r) hh g fill k A pad j b v
  have hit : (probe J p r).Accept t := (Bool.and_eq_true _ _).mp yes |>.2
  obtain ⟨⟨⟨pass,_⟩,_⟩,choose⟩ := (probe_iff ..).mp hit
  have pick : row r = (D.planWith f).decisions (group r) t := by
    have eq := ((D.planWith f).choose_iff pos k use t r).mp choose
    rw [eq,RowPlan.group_label,RowPlan.label,ScanRows.row_index]
  have recover : R.guess j b (R.group j b r) v R.steps = R.code r := by
    refine R.recover_at j b r v Fin.val (fun s ↦ s.isLt) ?_
    intro s a earlier
    let N : Mask m q := ⟨D.initial (group r),a⟩
    have same : Before s (J.mask r) N := ⟨rfl,fun i lt ↦ (earlier i lt).symm⟩
    change D.read (group r) s
      (f s (transcript (partialMask s N) hh g fill k A pad j b v).log) = row r s
    rw [valid s _ _ (through hh g fill k A pad j b v clean same pass)]
    exact congrFun pick.symm s
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [recover]
  exact Search.rows_correct ScanRows.start (D.scan.nextWith f hh g fill k A pad) (q+1) j b r

end Online

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
