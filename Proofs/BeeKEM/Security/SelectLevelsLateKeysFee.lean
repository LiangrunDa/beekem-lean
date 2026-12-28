module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly fits)

def Priced (p : Rule U) (q u : Nat) : Prop :=
  ∀ v : Observe.State U, ∀ d, Observe.Sized v d → d ≤ q → ∀ x, (p v x).steps ≤ u

def fee (N : Nat) :=
  15 + Cost.scanBound (N+1) 4 + extractBound (N+1) + PrefixClock.countFee (N+1) + 20

theorem fee_poly {N : Nat → Nat} (pn : PolyBound N) : PolyBound (fun z ↦ fee (N z)) :=
  let inc := pn.add (PolyBound.const 1)
  ((((PolyBound.const 15).add (Cost.scan_poly inc (PolyBound.const 4))).add
    (extract_poly inc)).add (PrefixClock.count_poly inc)).add (PolyBound.const 20)

theorem allowed (k N : Nat) (i : Slot q) : Priced (allow (m := m) k i) N (fee N) := by
  intro v d size le x
  let y := (Observe.step v (.compromise x)).value
  have shape := size.step (.compromise x)
  have len : y.log.length ≤ N+1 := shape.length.trans_le (Nat.succ_le_succ le)
  have rev : y.logRev.length ≤ N+1 := by simpa [Observe.State.log] using len
  have vs : Cost.ViewBound y.log (N+1) :=
    fun a s mem ↦ (shape.views a s mem).trans (Nat.succ_le_succ le)
  have mem : Query.compromise x (view v x) ∈ y.log := by
    dsimp only [y]
    rw [app]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have scan := Cost.scan_mono rev (le_refl 4)
  have tables := extract_steps len
  have pay := PrefixClock.count_steps i ((x,view v x),0) (fits len vs) (Scan.mem_leaks.mpr mem)
  simp only [allow,extract_value,fee]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left scan 15) tables) pay) 20

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
