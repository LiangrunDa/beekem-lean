module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWaves

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)
open Timing (Checkpoint Suffix Through EntryLog)
open Pack.Feature.Recovery (since)
open Pack (beforeRow Serial)

namespace Wave

variable {m q B k : Nat} {qs : List (Query (User m))} {t : Trace m}
    {x : User m} {s : View} {j : Wide.Slot q}

def Requested (W : Wave m) (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Checkpoint t.log (i.val+1) →
    ∀ a, Query.update a (i.val+1) ∈ t.log → W.Opens t.log a (i.val+1)

def Current (W : Wave m) (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ a, W.Opens t.log a (i.val+1) → ∀ b, b ≠ a →
    (Roster.source t.dag t.log (i.val+1) b = some none → W.initial b = true) ∧
    ∀ e, Roster.source t.dag t.log (i.val+1) b = some (some e) → W.Opens t.log b e

theorem Current.propagate {W : Wave m} (now : W.Current q t) (serial : Serial 1 t.log)
    (i : Wide.Slot q) (root : ∀ a, Query.update a (i.val+1) ∈ t.log → W.Opens t.log a (i.val+1))
    (path : RosterDepends t.dag t.log i j) :
    ∀ a, Query.update a (j.val+1) ∈ t.log → W.Opens t.log a (j.val+1) := by
  induction path with
  | refl => exact root
  | tail prev step ih =>
    obtain ⟨a,b,sent,ne,_,old,_,src⟩ := step
    intro y mem
    obtain rfl := (Query.update.inj (serial.unique old mem (Nat.succ_pos _) rfl)).1
    exact (now _ a (ih _ sent) b ne).2 _ src

theorem needed_of_current {W : Wave m} (serial : Serial 1 t.log)
    (asked : W.Requested q t) (now : W.Current q t) : W.Needed q t := by
  intro i point r path
  have reached := now.propagate serial i (asked i point) path
  refine ⟨?_,reached⟩
  rintro b ⟨⟨a,sent,ne,_⟩,src⟩
  exact (now r a (reached a sent) b ne).1 src

def quota (init first : User m → Bool) (d : User m → Nat) : Wave m where
  initial := init
  update _ u state := match state with
    | none => first u
    | some r => decide (r < d u)

theorem quota_opens (init first : User m → Bool) (d : User m → Nat)
    (serial : Serial 1 qs) (sent : Query.update x (j.val+1) ∈ qs) :
    (quota init first d).Opens qs x (j.val+1) ↔
      (since x (beforeRow j qs) = none ∧ first x = true) ∨
        Renew.Recent x (d x) (beforeRow j qs) := by
  rw [opens_iff serial sent, Feature.Recovery.recent_since, quota]
  cases since x (beforeRow j qs) <;> simp

end Wave

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q}

theorem Waves.of_current {r : Nat}
    (ok : ∀ z k, 1 ≤ k → ∃ R : Guide (m z) (r+2), ∀ t ∈ pool hh K e f X z k,
      ∃ i, (R (grade t) i).Requested (q z) t ∧ (R (grade t) i).Current (q z) t ∧
        (R (grade t) i).Seen (q z) t) :
    Waves hh K e f X := by
  apply Waves.of_seen (r := r)
  intro z k hk
  obtain ⟨R,good⟩ := ok z k hk
  refine ⟨R,?_⟩
  intro t ht
  obtain ⟨i,asked,now,seen⟩ := good t ht
  obtain ⟨_,ω,b,rfl⟩ := ht
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := X z (Derived.tags ω.1)
  exact ⟨i,Wave.needed_of_current (Pack.serial_derived D (f z) A k (fun _ ↦ b) ω) asked now,seen⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
