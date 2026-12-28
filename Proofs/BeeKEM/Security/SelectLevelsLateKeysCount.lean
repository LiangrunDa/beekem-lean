module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysAge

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

open Scan (lastAdd later)

def rotations (qs : List (Query U)) (s : View) (x : U) (c : Nat) :=
  later qs s x (max c (lastAdd qs s x))

theorem Stable.age {s : View} {back : List (Query U)} (safe : Stable s back)
    (front : List (Query U)) (x : U) :
    lastAdd (front ++ back) s x = lastAdd front s x := by
  have eq : Scan.added (front ++ back) s x = Scan.added front s x := by
    ext e
    simp only [Scan.mem_added,List.mem_append]
    exact ⟨fun ⟨he,a,ha⟩ ↦ ⟨he,a,ha.resolve_right (fun h ↦ safe e he _ h rfl)⟩,
      fun ⟨he,a,ha⟩ ↦ ⟨he,a,Or.inl ha⟩⟩
  rw [lastAdd,lastAdd,eq]

theorem Stable.count {s : View} {back : List (Query U)} (safe : Stable s back)
    (front : List (Query U)) (x : U) (c : Nat) :
    rotations (front ++ back) s x c = rotations front s x c := by
  rw [rotations,rotations,safe.age,later,later]
  congr 1
  ext e
  simp only [Finset.mem_filter,Scan.mem_updates,List.mem_append]
  exact ⟨fun ⟨he,lt,h⟩ ↦ ⟨he,lt,h.resolve_right (fun h ↦ safe e he _ h rfl)⟩,
    fun ⟨he,lt,h⟩ ↦ ⟨he,lt,Or.inl h⟩⟩

open Wide.Select.Common.Pack
open Wide.Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly fits)

abbrev Rule (U : Type) := Observe.State U → U → Tick Bool

def view (v : Observe.State U) (x : U) := (Syntax.step v.s (.compromise x)).seen

theorem app (v : Observe.State U) (x : U) :
    (Observe.step v (.compromise x)).value.log = v.log ++ [.compromise x (view v x)] :=
  Observe.step_log _ _

theorem seen (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (st : Backend U Ω P) (v : Observe.State U)
    (ok : Observe.Fits D ω.1 st.1.1 v v.log) (x : U) :
    view v x = st.1.1.inbox x := by
  have eq := (ok.step (st := st) f k (.compromise x) true).log
  rw [app] at eq
  exact (Query.compromise.inj (List.singleton_inj.mp (List.append_cancel_left eq))).2

def allow (k : Nat) (i : Slot q) : Rule (User m) := fun v x ↦
  let a := Observe.step v (.compromise x)
  let R := extract a.value.log
  let t := PrefixClock.count R.value i ((x,view v x),0)
  ⟨decide (k ≤ t.value),
    a.steps + Cost.scanBound a.value.logRev.length 4 + R.steps + t.steps + 20⟩

theorem permit (k : Nat) (i : Slot q) (v : Observe.State (User m)) (x : User m) :
    (allow k i v x).value = true ↔
      k ≤ rotations (v.log ++ [.compromise x (view v x)]) (view v x) x (i.val+1) := by
  simp only [allow,extract_value,PrefixClock.count,Meter.Log.lastAdd_value,
    Meter.Log.later_value,app,decide_eq_true_eq,rotations]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
