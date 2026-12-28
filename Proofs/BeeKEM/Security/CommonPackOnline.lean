module

public import Proofs.BeeKEM.Security.CommonPackRows
public import Proofs.BeeKEM.Security.CommonPackEarliest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge

structure Online (m q B : Nat) where
  initial : Fin B → User m → Bool
  read : Fin B → Slot q → List (Query (User m)) → Bool

namespace Online

variable {P : Suite} {n m q h B M : Nat} (D : Online m q B)

def plan : RowPlan m q B where
  initial := D.initial
  decisions i t s := D.read i s (beforeRow s t.log)

def scan : ScanRows P n m q h B where
  initial _ _ i _ := D.initial i
  read _ _ i _ := D.read i

theorem selected_row (i : Fin B) (t : Transcript (User m)) (s : Slot q) :
    (D.plan.selected i t).row s = D.read i s (beforeRow s t.log) := rfl

theorem selected_initial (i : Fin B) (t : Transcript (User m)) :
    (D.plan.selected i t).initial = D.initial i := rfl

variable (pos : 0 < B) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (use : Access m)

theorem learned_design (ok : Residual.Rule m) (take : Transcript (User m) → Fin B → Bool)
    (size : ∀ t, Game.Accept k true t → ok t = true →
      (Finset.univ.filter fun i ↦ take t i).card = M) :
    D.scan.Learned hh g fill k A pad (D.plan.design ok take size) := by
  refine D.scan.learned_of_choice hh g fill k A pad _ ?_
  intro j b r v t _ chosen
  have eq := ((D.plan.elect_iff take t r).mp chosen).2
  exact ⟨rfl,rfl,fun s ↦ congrFun eq.symm s⟩

theorem learned : D.scan.Learned hh g fill k A pad (D.plan.earliest pos k use) := by
  refine D.scan.learned_of_choice hh g fill k A pad _ ?_
  intro j b r v t _ chosen
  have eq := (D.plan.choose_iff pos k use t r).mp chosen
  refine ⟨rfl,rfl,?_⟩
  subst r
  intro s
  change D.read (ScanRows.group (D.plan.label _ t)) s (beforeRow s t.log) =
    ScanRows.row (D.plan.label _ t) s
  rw [RowPlan.group_label,RowPlan.label,ScanRows.row_index]
  rfl

theorem safeComplete
    (agree : ScanRows.Repeats hh g fill k A pad (D.plan.earliest pos k use)) :
    SafeComplete (D.scan.search hh g fill k A pad).decoder
      (active (D.plan.earliest pos k use) hh g fill A pad) :=
  D.scan.safeComplete hh g fill k A pad _ (D.learned pos hh g fill k A pad use) agree

theorem safeComplete_design (ok : Residual.Rule m)
    (take : Transcript (User m) → Fin B → Bool)
    (size : ∀ t, Game.Accept k true t → ok t = true →
      (Finset.univ.filter fun i ↦ take t i).card = M)
    (agree : ScanRows.Repeats hh g fill k A pad (D.plan.design ok take size)) :
    SafeComplete (D.scan.search hh g fill k A pad).decoder
      (active (D.plan.design ok take size) hh g fill A pad) :=
  D.scan.safeComplete hh g fill k A pad _ (D.learned_design hh g fill k A pad ok take size) agree

theorem admitted (t : Transcript (User m)) :
    (D.plan.earliest pos k use).ok t = true ↔
      ∃ i, ValidMask use k t ⟨D.initial i, fun s ↦ D.read i s (beforeRow s t.log)⟩ :=
  D.plan.earliest_iff pos k use t

theorem sound : Sound (D.plan.earliest pos k use) (fun a c ↦ use a c = true) :=
  D.plan.earliest_sound pos k use

end Online
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
