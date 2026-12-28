module

public import Proofs.BeeKEM.Security.CommonPackSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h B M : Nat}
    (D : Online m q B) (cut : Slice m q) (pos : 0 < B)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (use : Access m)

namespace ScanRows

variable (C : ScanRows P n m q h B) (J : Design m q k (B*2^(q+1)) M)

theorem safeCompleteWith
    (learn : ∀ j b r v, Agrees v.side.1.1.1 → active J hh g fill A pad j b r v = true →
      let t := transcript (J.mask r) hh g fill k A pad j b v
      (J.mask r).initial = C.initial j b (group r) v ∧ (J.mask r).row = row r ∧
      ∀ s, C.read j b (group r) v s (cut s t.log) = row r s)
    (agree : RepeatsWith cut hh g fill k A pad J) :
    SafeComplete (C.searchWith cut hh g fill k A pad).decoder (active J hh g fill A pad) := by
  intro j b r v valid yes
  let R := C.searchWith cut hh g fill k A pad
  obtain ⟨init,rows,pick⟩ := learn j b r v valid yes
  have recover : R.guess j b (R.group j b r) v R.steps = R.code r := by
    refine R.recover_at j b r v Fin.val (fun s ↦ s.isLt) ?_
    intro s a earlier
    let N : Mask m q := ⟨C.initial j b (group r) v,a⟩
    have same : Before s (J.mask r) N :=
      ⟨init,fun l lt ↦ (congrFun rows l).trans (earlier l lt).symm⟩
    change C.read j b (group r) v s
      (cut s (transcript (partialMask s N) hh g fill k A pad j b v).log) = row r s
    rw [agree j b r v valid yes s N same,pick s]
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [recover]
  exact Search.rows_correct start (C.nextWith cut hh g fill k A pad) (q+1) j b r

end ScanRows

namespace Online

open ScanRows (group row RepeatsWith)

theorem safeCompleteBy (J : Design m q k (B*2^(q+1)) M)
    (layout : J.mask = (D.planWith cut).mask)
    (selected : ∀ t r, J.choose t r = true → row r = (D.planWith cut).decisions (group r) t)
    (agree : RepeatsWith cut hh g fill k A pad J) :
    SafeComplete (D.scan.searchWith cut hh g fill k A pad).decoder
      (active J hh g fill A pad) := by
  refine D.scan.safeCompleteWith cut hh g fill k A pad J ?_ agree
  intro j b r v _ yes
  have same := selected _ r (active_chosen J hh g fill A pad j b r v yes)
  refine ⟨?_,?_,fun s ↦ congrFun same.symm s⟩ <;> rw [layout] <;> rfl

theorem safeCompleteWith
    (agree : RepeatsWith cut hh g fill k A pad ((D.planWith cut).earliest pos k use)) :
    SafeComplete (D.scan.searchWith cut hh g fill k A pad).decoder
      (active ((D.planWith cut).earliest pos k use) hh g fill A pad) := by
  refine D.safeCompleteBy cut hh g fill k A pad _ rfl ?_ agree
  intro t r chosen
  have eq := ((D.planWith cut).choose_iff pos k use t r).mp chosen
  rw [eq,RowPlan.group_label,RowPlan.label,ScanRows.row_index]

theorem safeCompleteDesignWith (ok : Residual.Rule m)
    (take : Transcript (User m) → Fin B → Bool)
    (size : ∀ t, Game.Accept k true t → ok t = true →
      (Finset.univ.filter fun i ↦ take t i).card = M)
    (agree : RepeatsWith cut hh g fill k A pad ((D.planWith cut).design ok take size)) :
    SafeComplete (D.scan.searchWith cut hh g fill k A pad).decoder
      (active ((D.planWith cut).design ok take size) hh g fill A pad) :=
  D.safeCompleteBy cut hh g fill k A pad _ rfl
    (fun t r yes ↦ (((D.planWith cut).elect_iff take t r).mp yes).2) agree

theorem admittedWith (t : Transcript (User m)) :
    ((D.planWith cut).earliest pos k use).ok t = true ↔
      ∃ i, ValidMask use k t ⟨D.initial i, fun s ↦ D.read i s (cut s t.log)⟩ :=
  (D.planWith cut).earliest_iff pos k use t

theorem soundWith :
    Sound ((D.planWith cut).earliest pos k use) (fun a c ↦ use a c = true) :=
  (D.planWith cut).earliest_sound pos k use

end Online
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
