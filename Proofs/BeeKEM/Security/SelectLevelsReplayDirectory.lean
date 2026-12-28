module

public import Proofs.BeeKEM.Security.SelectLevelsReplaySearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

open Profile (entire rowsOf)
open Select.Meter (Classifier)

structure Directory (m q h L W : Nat) where
  profile : Fin L → Profile m q
  models : Fin W → HeaderLog.Equality m q h

namespace Directory

variable {L W : Nat} (C : Directory m q h L W) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m))

def groups : Groups m q (L+1) :=
  ⟨fun _ t ↦ Wallet.label (search hh k C.profile C.models t).value,
    Fin.cases (rowsOf h (entire m q)) C.profile⟩

def Deep : Prop := ∀ j, h ≤ (C.profile j).keep i

theorem deep (ready : C.Deep i) (r : Fin (L+1)) :
    h ≤ ((C.groups hh k).profile r).keep i := by
  cases r using Fin.cases
  · simp [groups,rowsOf,entire]
  · exact ready _

def classifier : Classifier (C.groups hh k).part where
  run _ t :=
    let result := search hh k C.profile C.models t
    ⟨Wallet.label result.value,result.steps + 4⟩
  correct _ _ := rfl

theorem within : (C.classifier hh k).Within (searchFee q (count m q h) L W + 4) :=
  fun _ t len views ↦ Nat.add_le_add_right (search_steps hh k C.profile C.models t len views) _

def found : Prop := ∃ j, ∀ b, (C.profile j).Admitted hh k t (C.models b)

theorem found_iff (small : (anchor t.log).value ≤ q+1) :
    C.found hh k t ↔ (search hh k C.profile C.models t).value.isSome = true := by
  simp only [search_value hh k C.profile C.models t small, List.find?_isSome,
    List.mem_finRange,true_and,passes_iff,Usable,found]

theorem sound {a : Fin L} (small : (anchor t.log).value ≤ q+1)
    (eq : (search hh k C.profile C.models t).value = some a) :
    ∀ b, (C.profile a).Admitted hh k t (C.models b) := by
  rw [search_value hh k C.profile C.models t small] at eq
  have hit := List.find?_some eq
  exact (passes_iff hh k C.profile C.models t a).mp hit

def rejected : Prop :=
  Screen.Accept k i.val t ∧ ¬ C.found hh k t ∧ ¬ (entire m q).OutsideWallet t.log k

def Missing (x : Draw P m q h) : Prop :=
  ¬ ∃ b, C.models b = HeaderLog.equalities (table x)

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
