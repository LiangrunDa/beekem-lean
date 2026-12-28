module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

namespace Ordered

variable (track : Ordered a b xs r g rows)

local notation "Y" => history a b xs r rows

include track

theorem latest (hw : w ∈ rows) (pos : 0 < r) (o : Nat) :
    o ∈ ctou g Y (w.snapshot r) ↔ o = w.op + (r-1) :=
  (track.valid w hw).window.latest (u := w.who) (fun _ lt ↦ turned hw lt.le) pos o

theorem forward (hw : w ∈ rows) (pos : 0 < k) (le : k ≤ r)
    (prev : e ∈ w.prior) (last : o ∈ ctou g Y (w.snapshot r)) : FSU g k Y e w.who o :=
  (track.valid w hw).window.forward (fun _ lt ↦ turned hw lt.le) pos le prev last

theorem healed (ht : t ∈ rows) (hw : w ∈ rows) (same : t.who = w.who)
    (le : w.op + r ≤ t.op + r) (last : o ∈ ctou g Y (w.snapshot r)) :
    PCS g Y (t.op+r) w.who o := by
  refine ⟨_,turned hw (Nat.le_refl r),?_,track.restored ht hw same le⟩
  rw [(track.valid w hw).past r le_rfl]
  exact (ctou_seen last).1

theorem parallel (ht : t ∈ rows) (hw : w ∈ rows) (ne : t.who ≠ w.who)
    (pos : 0 < k) (le : k ≤ r) (last : o ∈ ctou g Y (w.snapshot r)) :
    CFS g k Y (t.op+r) w.who o := by
  rw [(track.latest hw (pos.trans_le le) _).mp last]
  refine ⟨pos,fun i ↦ w.op+(r-k+i.val),⟨fun _ ↦ turned hw (by omega),?_⟩,?_,
    track.independent ht hw ne r (r-k+0) le_rfl (by omega),
    track.independent ht hw ne r (r-1) le_rfl (by omega)⟩
  · intro i j lt
    rw [(track.valid w hw).past _ (show r-k+j.val ≤ r by omega)]
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,by omega⟩)
  dsimp only
  rw [show r-k+(k-1) = r-1 by omega]
  exact Finset.mem_insert_self _ _

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred g k Y := by
  intro u j e ask x s leak o last
  obtain ⟨w,hw,rfl,rfl⟩ := leaks track.good leak
  rcases asks track.good ask with rfl | ⟨t,ht,_,_,rfl⟩
  · exact .inl (track.forward hw pos le (track.valid _ hw).common last)
  by_cases same : t.who = w.who
  · rcases prior_or_restored track.serial track.valid ht hw with lt | later
    · exact .inl (track.forward hw pos le (track.before ht hw same lt) last)
    exact .inr (.inl (track.healed ht hw same later last))
  exact .inr (.inr (track.parallel ht hw same pos le last))

theorem required (nonempty : rows ≠ []) (ok : BeePred g k Y) : 0 < k ∧ k ≤ r := by
  cases rows with
  | nil => contradiction
  | cons t tail =>
    have common : base xs ∈ t.snapshot r :=
      Finset.mem_union_left _ (track.valid t List.mem_cons_self).common
    have touch := checkpoint_update (a := a) (b := b) (xs := xs) (r := r) (rows := t :: tail)
    obtain ⟨o,frontier,covers⟩ := ctou_covers (g := g) common ⟨a,touch⟩
    have how := ok.classify checkpoint_ask (disclosed List.mem_cons_self) frontier
    have before := (Finset.mem_insert.mp covers).resolve_left how.2.2.2
    obtain ⟨pos,f,steps,head,finish⟩ := how.1.mp before
    refine ⟨pos,?_⟩
    have first := (List.pairwise_cons.mp (intervals track.serial track.valid)).1
    have sub : Finset.univ.image f ⊆ Finset.Ico t.op (t.op+r) := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hi
      have low := (g.ranked head).trans_le
        (steps.strictMono.monotone (show (⟨0,pos⟩ : Fin k) ≤ l from Nat.zero_le _))
      have incl := g.event_subset (track.actual.closed _ _ (disclosed List.mem_cons_self))
        (ctou_seen frontier).1 (steps.before_end pos finish l)
      rcases Finset.mem_union.mp incl with early | inside
      · have lt : f l < t.op := by
          have prev := (track.valid _ List.mem_cons_self).past 0 (Nat.zero_le _)
          apply g.ranked
          rw [Nat.add_zero] at prev
          rw [prev]
          exact Finset.mem_union_left _ early
        obtain ⟨w,hw,up⟩ := in_records.mp (after low (steps.present l))
        have lower := (Finset.mem_Ico.mp ((w.rotations r _ _).mp up).2).1
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (lt.not_ge lower).elim
        have := first w hw
        omega
      exact inside
    simpa [Finset.card_image_of_injective _ steps.strictMono.injective] using Finset.card_le_card sub

theorem safe_iff : BeePred g k Y ↔ rows = [] ∨ (0 < k ∧ k ≤ r) := by
  constructor
  · intro ok
    exact or_iff_not_imp_left.mpr fun ne ↦ track.required ne ok
  rintro (rfl | ⟨pos,le⟩)
  · intro u j i ask x s leak
    have := leaks track.good leak
    simp at this
  exact track.safe pos le

end Ordered

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
