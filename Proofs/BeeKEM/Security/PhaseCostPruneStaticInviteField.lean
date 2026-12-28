module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInvite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

namespace Invitations

open Live.Growing
open Broadcast.CommonRound
open Pack (throughRow Serial issued)

open Cost (Tick)

variable {U : Type} {op d p more m q : Nat} {ys : List (Query U)}

def scan (op : Nat) : List (Query U) → Tick (Nat × Nat)
  | [] => ⟨(op,0),2⟩
  | r :: tail =>
    let t := scan op tail
    match r with
    | .add _ _ e => ⟨(min e t.value.1,max e t.value.2), t.steps+6⟩
    | _ => ⟨t.value,t.steps+3⟩

theorem scan_cost : (scan op ys).steps ≤ 6*ys.length + 2 := by
  induction ys with
  | nil => exact le_rfl
  | cons r ys ih =>
    cases r <;> simp only [scan,List.length_cons] <;> omega

theorem first_ge :
    d ≤ (scan op ys).value.1 ↔ d ≤ op ∧ ∀ e, Added ys e → d ≤ e := by
  induction ys with
  | nil => simp [scan,Added]
  | cons r tail ih =>
    have app (e : Nat) : Added (r :: tail) e ↔ Added [r] e ∨ Added tail e :=
      append (ys := [r]) (zs := tail) (e := e)
    cases r <;> simp only [scan,le_min_iff,ih,app] <;> simp [Added]
    grind

theorem last_le :
    (scan op ys).value.2 ≤ d ↔ ∀ e, Added ys e → e ≤ d := by
  induction ys with
  | nil => simp [scan,Added]
  | cons r tail ih =>
    have app (e : Nat) : Added (r :: tail) e ↔ Added [r] e ∨ Added tail e :=
      append (ys := [r]) (zs := tail) (e := e)
    cases r <;> simp only [scan,max_le_iff,ih,app] <;> simp [Added]

lemma first {xs : List (Query (User m))} (ok : InOrder xs p more) (seq : Serial 1 xs)
    (s : Wide.Slot q) :
    (scan (s.val+1) (throughRow s xs)).value.1 = min (p+2) (s.val+1) := by
  apply le_antisymm
  · obtain ⟨small,all⟩ := first_ge.mp
      (le_refl (scan (s.val+1) (throughRow s xs)).value.1)
    refine le_min ?_ small
    by_cases le : p+2 ≤ s.val+1
    · exact all _ ((ok.through seq s).mpr ⟨Or.inl rfl,le⟩)
    · omega
  apply first_ge.mpr
  refine ⟨min_le_right _ _,?_⟩
  intro e mem
  have := (ok.through seq s).mp mem
  omega

lemma last {xs : List (Query (User m))} (ok : InOrder xs p more) (seq : Serial 1 xs)
    (s : Wide.Slot q) :
    (scan (s.val+1) (throughRow s xs)).value.2 ≤
      if more = 0 then p+2 else p+3+more := by
  apply last_le.mpr
  intro e mem
  have := (ok.through seq s).mp mem
  split <;> omega

def InBand (op : Nat) (a : Nat × Nat) : Prop :=
  a.1 < op ∧ (op ≤ a.1+3 ∨ op+a.1 ≤ a.2+a.2+1)

instance instInBand (op : Nat) (a : Nat × Nat) : Decidable (InBand op a) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem band {xs : List (Query (User m))} (ok : InOrder xs p more) (seq : Serial 1 xs)
    (s : Wide.Slot q) :
    InBand (s.val+1) (scan (s.val+1) (throughRow s xs)).value ↔
      p+3 ≤ s.val+1 ∧ s.val+1 ≤ Broadcast.CommonRound.edge p more := by
  have endVal := last ok seq s
  have start := first ok seq s
  unfold InBand Broadcast.CommonRound.edge RepeatedRecovery.target
  constructor
  · intro h
    split at endVal <;> omega
  intro good
  refine ⟨by omega,?_⟩
  by_cases small : s.val+1 ≤ p+5
  · exact Or.inl (by omega)
  let j := min (s.val+1) (p+3+more)
  have mem : Added (throughRow s xs) j := (ok.through seq s).mpr (by unfold j; omega)
  have le := last_le.mp (le_refl (scan (s.val+1) (throughRow s xs)).value.2) j mem
  exact Or.inr (by unfold j at le; omega)

def encode (op : Nat) (a : Nat × Nat) : Fin 2 :=
  if InBand op a then 1 else 0

def field (m q : Nat) : Feature m q 2 where
  get s xs := encode (s.val+1) (scan (s.val+1) xs).value

def code (m q : Nat) : Feature.Program (field m q) where
  run s xs :=
    let t := scan (s.val+1) xs
    ⟨encode (s.val+1) t.value,t.steps+12⟩
  value _ _ := rfl

theorem within (m q : Nat) : (code m q).Within (6*(q+1)+14) := by
  intro s xs short _
  have := scan_cost (op := s.val+1) (ys := xs)
  change (scan (s.val+1) xs).steps + 12 ≤ _
  omega

theorem row {xs : List (Query (User m))} (ok : InOrder xs p more) (seq : Serial 1 xs)
    (room : Broadcast.CommonRound.edge p more ≤ q+1) (s : Wide.Slot q) (a : User m) :
    decide ((field m q).get s (throughRow s xs) = 1) =
      ((Broadcast.CommonRound.menu a p more q).mask 0).row s := by
  have top := high_val room
  have bottom := low_val room
  have le : low q p ≤ high q p more := by
    rw [Fin.le_iff_val_le_val]
    unfold Broadcast.CommonRound.edge RepeatedRecovery.target at top
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [field,encode,decide_eq_true_eq,Broadcast.CommonRound.menu,Interval.row_iff le,
    band ok seq,Fin.le_iff_val_le_val]
  split <;> omega

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
