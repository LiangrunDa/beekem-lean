module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryBook
public import Proofs.BeeKEM.Security.PhasePrivateWindowExtraValue
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPaired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join unpack width)
open Training.Panel
open Training.Meter (Bounded records)
open Learning.Meter (TraceCode)
open Cost (Tick ViewBound)
open HeldOut (Trace)

variable {w t : Nat → Nat}

def select {m : Nat} (v : Trace m) : Trace m :=
  if v.guess then v else Training.Paired.silent m

def filter (Y : Ordinary.Pairs bits m q w) : Ordinary.Pairs bits m q w :=
  fun z a j b ↦ select (Y z a j b)

def filtered {Y : Ordinary.Pairs bits m q w} (V : TraceCode (records Y)) :
    TraceCode (records (filter Y)) where
  draw z a u s :=
    let v := V.draw z a u s
    ⟨select v.value, v.steps + 3⟩
  correct z a u s := congrArg select (V.correct z a u s)

theorem filtered_bounded {Y : Nat → Ordinary.Pairs bits m q w}
    {V : ∀ j, TraceCode (records (Y j))} (ready : Bounded V) :
    Bounded (fun j ↦ filtered (V j)) := by
  obtain ⟨p,pp,cost⟩ := ready
  refine ⟨_,pp.add (PolyBound.const 3),fun j z k hk d s ↦ ?_⟩
  obtain ⟨time,len,view⟩ := cost j z k hk d s
  refine ⟨Nat.add_le_add_right time 3,?_⟩
  simp only [Training.logs,filter,select]
  split
  · exact ⟨len,view⟩
  simp [Training.Paired.silent,ViewBound]

def extra (bits q w t : Nat → Nat) (z : Nat) :=
  Nat.clog 2 (widthOf bits q w z ^ t z)

theorem extra_poly (pb : PolyBound bits) (pq : PolyBound q) (sw : Lottery.Short w)
    (pt : PolyBound t) : PolyBound (extra bits q w t) :=
  Learning.Meter.short_size (Learning.Meter.width_short pb pq sw) pt

theorem dyadic (S : Setup P bits) (m q h : Nat → Nat) (z : Nat) :
    ∃ a, S.T.width m q h z = 2^a := by
  let u := (S.pairs z).length
  let v := (S.coins z).length
  let n := Wide.count (m z) (q z) (h z)
  refine ⟨u*n+((u+u)+(bits z*n+v*n)*h z)*(q z+1),?_⟩
  simp only [pow_add (2:Nat),pow_mul (2:Nat)]
  rfl

def Seeded (bits q w t : Nat → Nat) : Prop :=
  ∀ z, count (extra bits q w t) z = widthOf bits q w z ^ t z

theorem seeded (S : Setup P bits) (m q h t : Nat → Nat) :
    Seeded bits q (S.T.width m q h) t := by
  intro z
  obtain ⟨a,eq⟩ := dyadic S m q h z
  simp only [count,extra,widthOf,eq,← pow_add,← pow_mul,Nat.clog_pow 2 _ (by decide)]

def index (r : Nat → Nat) (exact : Seeded bits q w t) (z j : Nat) :
    Fin (count r z) × Fin (widthOf bits q w z ^ t z) :=
  Prod.map id (finCongr (exact z)) (unpack r (extra bits q w t) z j)

theorem index_join (r : Nat → Nat) (exact : Seeded bits q w t) (z : Nat)
    (i : Fin (count r z)) (s : Fin (count (extra bits q w t) z)) :
    index r exact z (join r (extra bits q w t) z (i,s)).val = (i,finCongr (exact z) s) := by
  rw [index,Window.Extra.unpack_join]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
