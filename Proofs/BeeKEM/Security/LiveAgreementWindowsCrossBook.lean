module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossPrice
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open VCD.Input.Training
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r B : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

theorem Roots.clear_iff {m q k : Nat} {use : Common.Access m} {t : Trace m}
    {chosen : Wide.Slot q → Prop} (roots : Roots use t chosen) :
    Common.clear q use k t = true ↔
      ∀ i, chosen i → (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  rw [Common.clear,Scan.outsideWallet_iff,Common.least_wallet_iff]
  refine ⟨fun yes i hit ↦ yes _ (roots.target i hit),?_⟩
  intro ok j asked
  obtain ⟨i,hit,dep⟩ := roots.covers j asked
  exact rosterLeast_wallet (rosterLeast_rostered _ _ i) (rosterLeast_row.mpr dep) (ok i hit)

theorem Roots.by_time {m q k : Nat} {use : Common.Access m} {t : Trace m}
    {chosen : Wide.Slot q → Prop} (roots : Roots use t chosen)
    (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (ok : ∀ i, chosen i → Handoff t.dag t.log i) :
    Common.clear q use k t = true :=
  roots.clear_iff.mpr fun i hit ↦
    ((ok i hit).rule log).wallet log safe (Common.Targets.checkpoint (roots.target _ hit))

def histories (j z a : Nat) : Set (Trace (m z)) :=
  Set.range fun ω ↦ Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j z) ω false)

def Enough (r B : Nat → Nat) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
    Compact (q z) (B z) (histories hh S f X j.val z a) ∧
      VCD.Clear (q z) a (histories hh S f X j.val z a)

theorem enough_of_time
    (small : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      Compact (q z) (B z) (histories hh S f X j.val z a))
    (timing : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a, ∀ i : Wide.Slot (q z),
      Common.Targets (Common.all (m z)) t.log i → Handoff t.dag t.log i) :
    Enough hh S f X r B := by
  intro z a lo hi j
  refine ⟨small _ _ lo hi j,?_⟩
  rintro _ ⟨ω,rfl⟩
  have fronts := timing z a lo hi j _ (Set.mem_range_self ω)
  exact by_time (protocol S hh m q z) (f z) a ω (fun _ ↦ false)
    (X j.val z (Derived.tags ω.1)) a fronts

theorem history_log (j z a : Nat) : ∀ t ∈ histories hh S f X j z a,
    Timing.EntryLog t.dag t.log ∧ BeePred t.dag a t.log := by
  rintro _ ⟨ω,rfl⟩
  exact ⟨(actual (protocol S hh m q z) (f z) a ω (fun _ ↦ false)
    (X j z (Derived.tags ω.1)) a).toEntryLog,Last.front_safe a _⟩

theorem enough_of_maxima {L : Nat → Nat} {d : Nat}
    (same : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∃ label : Trace (m z) → Fin (L z), Shared (q z) (histories hh S f X j.val z a) label)
    (timing : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a,
      (maxima (q z) t).card ≤ d ∧ ∀ i ∈ maxima (q z) t, Handoff t.dag t.log i) :
    Enough hh S f X r (fun z ↦ price (q z) (L z) d) := by
  intro z a lo hi j
  obtain ⟨_,branch⟩ := same z a lo hi j
  refine ⟨branch.short (fun t h ↦ (timing z a lo hi j t h).1),?_⟩
  intro t h
  obtain ⟨log,safe⟩ := history_log hh S f X _ _ _ _ h
  exact (maxima_roots _ _).by_time log safe (timing z a lo hi j t h).2

theorem histories_real (j z a : Nat) : ∀ t ∈ histories hh S f X j z a, Replayed t := by
  rintro _ ⟨ω,rfl⟩
  dsimp only
  rw [← Last.single]
  exact Replayed.derived ..

theorem histories_len (j z a : Nat)
    (lim : ∀ v, Game.QueryBound (X j z v) (q z+1)) :
    ∀ t ∈ histories hh S f X j z a, t.log.length ≤ q z+1 := by
  rintro _ ⟨ω,rfl⟩
  exact (latest_pre ..).length_le.trans ((lim (Derived.tags ω.1)).length
    ((protocol S hh m q z).derived (f z)).game a (fun _ ↦ false) ω)

abbrev Plans (m q B : Nat → Nat) := Nat → ∀ z, Nat → Script.Table (m z) (q z) (B z)

variable (T : Plans m q B) (pos : ∀ z, 0 < B z)

def book : Book m q B (fun _ ↦ 1) where
  positive := pos
  rows j z a := (T j z a).online
  field _ z _ := VCD.Input.Ordinary.observation (m z) (q z)
  routine j z a := (T j z a).prepare
  read _ z _ := ⟨Panel.Meter.field (m z) (q z),1⟩

theorem book_fast (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B)
    (small : ∀ j z a, (T j z a).Small) : (book T pos).Fast := by
  refine ⟨_,_,PolyBound.const 1,Script.Table.charge_poly pm pq pB,?_⟩
  intro j z a _
  obtain ⟨set,run⟩ := (small j z a).within
  exact ⟨set,le_rfl,run,fun _ _ _ _ ↦ le_rfl⟩

theorem book_all
    (includes : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      (T j.val z a).Includes (histories hh S f X j.val z a))
    (yes : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      VCD.Clear (q z) a (histories hh S f X j.val z a)) :
    (book T pos).All hh S f r X := by
  intro z a lo hi j ω
  obtain ⟨c,fit⟩ := includes z a lo hi j _ (Set.mem_range_self ω)
  exact ⟨c,fit.between (histories_real hh S f X _ _ _ _ (Set.mem_range_self ω))
    (yes z a lo hi j _ (Set.mem_range_self ω)) _⟩

variable {hh S f X}

theorem Enough.plans (ok : Enough hh S f X r B)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) :
    ∃ T : Plans m q B, (∀ j z a, (T j z a).Small) ∧
      ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      (T j.val z a).Includes (histories hh S f X j.val z a) := by
  classical
  have each (j z a : Nat) :
      ∃ R : Script.Table (m z) (q z) (B z), R.Small ∧
        (1 ≤ a ∧ a ≤ q z+2 ∧ j < Private.count r z → R.Includes (histories hh S f X j z a)) := by
    by_cases h : 1 ≤ a ∧ a ≤ q z+2 ∧ j < Private.count r z
    · obtain ⟨T,small,hit⟩ := (ok z a h.1 h.2.1 ⟨j,h.2.2⟩).1.table
        (histories_len hh S f X j z a (lim j z))
      exact ⟨T,small,fun _ ↦ hit⟩
    refine ⟨Script.table (fun _ _ ↦ none),?_,fun h' ↦ (h h').elim⟩
    intro c i qs mem
    rw [Script.table_at] at mem
    contradiction
  choose T small hit using each
  exact ⟨T,small,fun z a lo hi j ↦ hit _ _ _ ⟨lo,hi,j.isLt⟩⟩

include pos in
theorem Enough.book (ok : Enough hh S f X r B)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1))
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) :
    ∃ H : Book m q B (fun _ ↦ 1), H.Fast ∧ H.All hh S f r X := by
  obtain ⟨U,small,hit⟩ := ok.plans lim
  exact ⟨Projection.book U pos,book_fast U pos pm pq pB small,
    book_all hh S f X U pos hit (fun _ _ lo hi j ↦ (ok _ _ lo hi j).2)⟩

end Observe.Windows.Cross.Projection

end Proofs.BeeKEM.Security.Live.Agreement
