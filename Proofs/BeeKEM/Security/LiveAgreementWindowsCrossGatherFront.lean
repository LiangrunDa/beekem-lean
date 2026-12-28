module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherLive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide Wide.Select Wide.Select.Timing
open Phase.Learning (Ground Replayed)
open Phase.Learning.HeldOut (Trace)
open Phase.Traffic.ScanRows.Intervals.Breaks (Truth)
open Phase.Private.Window

variable {a x : User m} {xs : List (User m)} {s : View} {t u : Trace m}

open Phase.Learning

def index (room : lastIndex xs ≤ q+1) : Wide.Slot q :=
  ⟨lastIndex xs-1,by unfold lastIndex startIndex at *; omega⟩

theorem index_eq (room : lastIndex xs ≤ q+1) : (index room).val+1 = lastIndex xs := by
  change lastIndex xs - 1 + 1 = lastIndex xs
  unfold lastIndex startIndex
  omega

namespace History

variable (h : History a xs r t)
  (low : startLog a xs <+: u.log) (high : u.log <+: t.log)
  {b c : Wide.Slot q}

include low in
theorem target (row : Source a xs x (b.val+1)) :
    Common.Targets (Common.all m) u.log b :=
  ⟨⟨x,ctr a xs x,rfl,low.subset row.received.2⟩,x,low.subset row.received.1⟩

include h

theorem untouched (k : Nat) : startLog a xs <+: (Last.front k t).log :=
  latest_top h.start fun _ _ _ _ _ _ leak ↦ (no_leak leak).elim

include high in
theorem source_of_target (hit : Common.Targets (Common.all m) u.log b) :
    ∃ y, Source a xs y (b.val+1) := by
  obtain ⟨y,d,_,ask⟩ := hit.1
  exact ⟨y,h.asked y d _ (high.subset ask)⟩

include low high

theorem handoff (hit : Common.Targets (Common.all m) u.log b) :
    Handoff u.dag u.log b := by
  obtain ⟨y,src⟩ := h.source_of_target high hit
  apply Handoff.of_read
  · intro who box leak _
    have after := h.received who box (high.subset leak)
    have last : Source a xs a (lastIndex xs) := Or.inr ⟨rfl,rfl⟩
    refine ⟨?_,_,after,a,low.subset last.received.1⟩
    intro person e l _ _ joined turn
    have lt := h.joined person who e (high.subset joined)
    rcases h.updates who l (high.subset turn) with earlier|late
    · exact lt.trans_le earlier.bounds.1
    exact lt.trans_le (last.bounds.1.trans late.le)
  intro who box leak p j path edge _ _ _
  have lim : j.val+1 ≤ lastIndex xs :=
    (Nat.succ_le_succ (show j.val ≤ b.val from edge.lt.le.trans path.depends.le)).trans
      src.bounds.2
  obtain ⟨_,z,_,_,_,up,_⟩ := edge
  have row := (h.updates z (j.val+1) (high.subset up)).resolve_right (not_lt_of_ge lim)
  exact ⟨z,ctr a xs z,low.subset row.received.2⟩

theorem direct (re : Replayed u) (piv : c.val+1 = lastIndex xs)
    (guest : (x,b.val+1) ∈ xs.zipIdx (startIndex xs)) :
    RosterRow u.dag u.log c b := by
  have root : Source a xs a (c.val+1) := Or.inr ⟨rfl,piv⟩
  have author : Query.update a (c.val+1) ∈ t.log := h.start.subset root.received.1
  have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp h.good).1
    (eq ▸ List.fst_mem_of_mem_zipIdx guest)
  have label : Roster.source t.dag t.log (c.val+1) x = some (some (b.val+1)) :=
    piv.symm ▸ h.source guest
  have edge := h.truth.edge author ne label
  have eq := word_of_prefix (v := t) (target low root) (high.filter _)
  rw [← Journal.row_iff re,eq]
  exact (Journal.row_iff h.replayed).mpr edge

theorem greatest (re : Replayed u) (room : lastIndex xs ≤ q+1)
    (hit : Common.Targets (Common.all m) u.log b) :
    RosterDepends u.dag u.log (index room) b := by
  obtain ⟨y,guest | ⟨_,last⟩⟩ := h.source_of_target high hit
  · exact .single (h.direct low high re (index_eq room) guest)
  have eq : b = index room := Fin.ext (Nat.succ.inj (last.trans (index_eq room).symm))
  rw [eq]

theorem single (re : Replayed u) (room : lastIndex xs ≤ q+1) :
    maxima q u = {index room} := by
  ext b
  rw [Finset.mem_singleton,mem_maxima]
  have last : Source a xs a ((index room).val+1) := Or.inr ⟨rfl,index_eq room⟩
  constructor
  · rintro ⟨hit,top⟩
    exact top _ (target low last) (h.greatest low high re room hit)
  rintro rfl
  refine ⟨target low last,fun j hit path ↦ ?_⟩
  exact le_antisymm path.depends.le (h.greatest low high re room hit).depends.le

end History

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
