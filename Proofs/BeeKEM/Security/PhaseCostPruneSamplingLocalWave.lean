module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalSecure
public import Proofs.BeeKEM.Security.GeneralTimingReal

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

structure Wave (m : Nat) where
  initial : User m → Bool
  update : Nat → User m → Option Nat → Bool

namespace Wave

variable {m q B k : Nat} {qs : List (Query (User m))} {t : Trace m}
    {x : User m} {s : View} {j : Wide.Slot q}

def decode (j : Fin (q+2)) : Option Nat :=
  if j.val = 0 then none else some (j.val-1)

theorem decode_counter (len : qs.length ≤ q) : decode (Feature.Recovery.counter x q qs) = since x qs := by
  have hi := (Feature.Recovery.since_le x qs).trans len
  rw [decode,Feature.Recovery.counter]
  cases eq : since x qs with
  | none => rfl
  | some n =>
    rw [eq] at hi
    simp only [Option.getD_some] at hi
    simp [Nat.min_eq_left hi]

def bit (W : Wave m) (j : Wide.Slot q) (w : Fin (Feature.Recovery.width m q)) : Bool :=
  Fin.cases false (fun c ↦
    let p : User m × Fin (q+2) := finProdFinEquiv.symm c
    W.update (j.val+1) p.1 (decode p.2)) w

def plan (q : Nat) (R : Fin B → Wave m) : Online m q B :=
  Feature.encode (Feature.Recovery.width m q) (fun a ↦ (R a).initial) (fun a ↦ (R a).bit)

def selected (R : Fin B → Wave m) (a : Fin B) (q : Nat) (t : Trace m) :=
  ((plan q R).planWith (feature m q).cut).selected a t

def Opens (W : Wave m) (qs : List (Query (User m))) (x : User m) (e : Nat) :=
  ∃ pre tail, qs = pre ++ .update x e :: tail ∧ W.update e x (since x pre) = true

theorem opens_iff {W : Wave m} (serial : Serial 1 qs)
    (sent : Query.update x (j.val+1) ∈ qs) :
    W.Opens qs x (j.val+1) ↔ W.update (j.val+1) x (since x (beforeRow j qs)) = true := by
  constructor
  · rintro ⟨pre,tail,rfl,yes⟩
    rw [Renew.before_of_split serial]
    exact yes
  intro yes
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp sent
  exact ⟨pre,tail,rfl,by rwa [Renew.before_of_split serial] at yes⟩

theorem selected_row (R : Fin B → Wave m) (a : Fin B)
    (len : t.log.length ≤ q+1) (serial : Serial 1 t.log)
    (sent : Query.update x (j.val+1) ∈ t.log) :
    (selected R a q t).row j = true ↔ (R a).Opens t.log x (j.val+1) := by
  have small := (Pack.through_length j t.log).trans len
  rw [serial.through_eq sent rfl,List.length_append,List.length_singleton] at small
  change (plan q R).read a j (Feature.key m ((feature m q).get j (throughRow j t.log))) = true ↔ _
  rw [plan,Feature.encode_row,Feature.Recovery.feature_update x serial sent,opens_iff serial sent]
  simp only [bit,Feature.Recovery.encode,Fin.cases_succ,Equiv.symm_apply_apply,
    decode_counter (Nat.le_of_succ_le_succ small)]

def Needed (W : Wave m) (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, Checkpoint t.log (i.val+1) →
    ∀ j, RosterDepends t.dag t.log i j →
      (∀ u, RosterInitial t.dag t.log j u → W.initial u = true) ∧
      ∀ u, Query.update u (j.val+1) ∈ t.log → W.Opens t.log u (j.val+1)

theorem Needed.initial {W : Wave m} (need : W.Needed q t)
    (hit : (Common.least q (Common.all m) t).initial x = true) : W.initial x = true := by
  obtain ⟨i,point,j,path,use⟩ := Common.least_initial.mp hit
  exact (need _ ((Common.all_iff _ _).mp point) _ path).1 _ use

theorem Needed.row {R : Fin B → Wave m} {a : Fin B} (need : (R a).Needed q t)
    (len : t.log.length ≤ q+1) (serial : Serial 1 t.log)
    (hit : (Common.least q (Common.all m) t).row j = true) :
    (selected R a q t).row j = true := by
  obtain ⟨i,point,path⟩ := Common.least_row.mp hit
  obtain ⟨u,sent⟩ := Polar.Stagger.low_update (k := 0) (i := j) (x := t) hit
  exact (selected_row R a len serial sent).mpr
    ((need _ ((Common.all_iff _ _).mp point) _ path).2 u sent)

end Wave

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
