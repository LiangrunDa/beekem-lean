module

public import Proofs.BeeKEM.Security.SelectLevelsWitness
public import Proofs.BeeKEM.Security.CommonNever

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Profile

def through (m h : Nat) (i : Slot q) : Profile m q :=
  ⟨fun _ ↦ true,fun j ↦ if j ≤ i then h else 0⟩

theorem through_le {i j : Slot q} (on : 0 < (through m h i).keep j) : j ≤ i := by
  by_contra later
  simp [through,later] at on

theorem through_old {i j : Slot q} (early : j ≤ i) {dst : Address m q h} (prev : old j dst) :
    (through m h i).mark dst = true := by
  rcases dst with _ | _ | ⟨a,l⟩
  · rfl
  · rfl
  have lt : a < j := prev
  simp [through,mark,(lt.trans_le early).le]

theorem through_sources (i : Slot q) {hh : 0 < h} {x : Draw P m q h}
    {v : BeeKEM.Sample (User m) P} (ok : Origin.Allocated hh x v) :
    (through m h i).Sources x v := by
  intro op mem a τ sent tree l lt active p hp
  have early := through_le (Nat.zero_lt_of_lt active)
  obtain ⟨dst,prev,_,eq⟩ := (ok.inputs mem sent lt (Ancestor.focus v.honest mem sent lt)).2 p hp
  exact ⟨dst,prev,through_old early prev,eq⟩

end Profile

def Received (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log → i.val+1 ∈ s ∧
    ∀ u j, j ∈ s → Query.add u x j ∈ t.log → j ≤ i.val+1

theorem Received.timed {i : Slot q} {t : Transcript (User m)} (done : Received i t) (k h : Nat) :
    (Profile.through m h i).leaves.Timed t.dag t.log k (i.val+1) := by
  apply Mask.Safe.timed
  apply Mask.Safe.of_seen
  · intro x _ s leak
    obtain ⟨seen,bound⟩ := done x s leak
    exact ⟨_,fun u j l mem _ add _ lt ↦ (bound u j mem add).trans_lt lt,
      .inl ⟨le_rfl,seen⟩⟩
  intro x s leak j on _ _
  exact ⟨Nat.succ_le_succ (Profile.through_le (m := m) (h := h) (of_decide_eq_true on)),
    (done x s leak).1⟩

namespace Groups

def prefixPlan (m h : Nat) (i : Slot q) : Groups m q 1 :=
  ⟨fun _ _ ↦ 0,fun _ ↦ Profile.through m h i⟩

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q} {i : Slot q}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}

def Check (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q) (S : Sources P Unit) (cond : Transcript (User m) → Prop) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let t := transcript hh K e f k A x y
    Screen.Accept k i.val t → cond t

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem prefix_of_timed (ok : Check hh K e f k A i S fun t ↦
    (Profile.through m h i).leaves.Timed t.dag t.log k (i.val+1)) :
    (prefixPlan m h i).Covers hh K e f k A i S := by
  refine ⟨fun _ ↦ by simp [prefixPlan,Profile.through], ok.mono fun x cond y hit ↦ ?_⟩
  have lim := limit (Derived.tags x)
  apply (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
    (HeaderLog.equalities_faithful (table x))).mpr
  exact ⟨Profile.through_sources i (allocated_derived hh K e f k x y _ _ lim room),
    (cond y hit).outsideWallet (Timing.actual_derived (generate m q h hh K e)
      k (x,y) (fun _ ↦ false) (A (Derived.tags x)) f) hit.1.1 hit.2.1 hit.2.2⟩

theorem prefix_of_received (ok : Check hh K e f k A i S (Received i)) :
    (prefixPlan m h i).Covers hh K e f k A i S :=
  prefix_of_timed limit room (ok.mono fun _ good y hit ↦ (good y hit).timed k h)

theorem prefix_of_never (never : ∀ tags, NeverCompromise (A tags)) :
    (prefixPlan m h i).Covers hh K e f k A i S := by
  apply prefix_of_received limit room
  refine ae_of_all _ fun x y _ u s leak ↦ ?_
  exact (Common.no_snapshot (((generate m q h hh K e).derived f).game)
    (never (Derived.tags x)) k (fun _ ↦ false) (x,y) u s leak).elim

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
