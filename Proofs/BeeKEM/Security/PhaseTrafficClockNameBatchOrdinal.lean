module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchFlags

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2}

open Signs (every every_one)

theorem before_iff : j ∈ done (every.bit m q) qs x i ↔
    j < i ∧ Query.update x (j.val+1) ∈ qs := by simp [done_iff,every_one]

theorem size_before (good : Truth t) (up : Query.update x (i.val+1) ∈ t.log) :
    (done (every.bit m q) t.log x i).card =
      Timing.counter t.log (t.dag.past (i.val+1)) x := by
  rw [Timing.counter_eq]
  apply Finset.card_bij (fun j _ ↦ j.val+1)
  · intro j hj
    obtain ⟨lt,rot⟩ := before_iff.mp hj
    have dom := good.log.toActual.event (Nat.succ_pos _) ⟨x,up⟩
    have seen := good.log.prefix dom (Finset.mem_insert_self ..) up (Nat.succ_pos _) rot
      (Nat.succ_le_succ lt.le)
    rw [DAG.atEvent,Finset.mem_insert] at seen
    exact mem_rotations.mpr ⟨seen.resolve_left (Nat.succ_ne_succ_iff.mpr (Nat.ne_of_lt lt)),rot⟩
  · exact fun _ _ _ _ eq ↦ Fin.ext (Nat.succ.inj eq)
  intro e he
  obtain ⟨past,rot⟩ := mem_rotations.mp he
  have pos := good.log.past _ (Nat.succ_pos _) ⟨x,up⟩ _ past
  have lt := t.dag.ranked past
  let j : Wide.Slot q := ⟨e-1,by omega⟩
  have hj : j.val+1 = e := Nat.sub_add_cancel pos
  refine ⟨j,before_iff.mpr ⟨?_,by rwa [hj]⟩,hj⟩
  exact Nat.lt_of_succ_lt_succ (hj.trans_lt lt)

theorem increasing (good : Truth t) (up : Query.update x (i.val+1) ∈ t.log)
    (mem : j ∈ done (every.bit m q) t.log x i) :
    ordinal t.log x j ∈ Finset.Icc 1 (Timing.counter t.log (t.dag.past (i.val+1)) x) := by
  obtain ⟨lt,rot⟩ := before_iff.mp mem
  have step := ordinal_lt good.ground.serial up lt
  rw [next_number good up] at step
  exact Finset.mem_Icc.mpr ⟨by rw [next_number good rot]; omega,Nat.le_of_lt_succ step⟩

theorem complete (good : Truth t) (up : Query.update x (i.val+1) ∈ t.log) :
    (done (every.bit m q) t.log x i).image (ordinal t.log x) =
      Finset.Icc 1 (Timing.counter t.log (t.dag.past (i.val+1)) x) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro d mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    exact increasing good up hj
  rw [Finset.card_image_iff.mpr _,size_before good up,Nat.card_Icc,Nat.add_sub_cancel]
  intro j hj a ha eq
  exact key_eq good.ground.serial (before_iff.mp hj).2 (before_iff.mp ha).2
    (Prod.ext rfl eq)

def Periodic (F : Feature m q 2) (t : Trace m) (rates : User m → Nat) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    (label F t i = 1 ↔ rates x ∣ ordinal t.log x i)

variable {rates : User m → Nat}

theorem Periodic.prior_eq (marks : Periodic F t rates) (good : Truth t)
    (up : Query.update x (i.val+1) ∈ t.log) (pos : 0 < rates x) :
    (prior F t.log x i).val = Timing.counter t.log (t.dag.past (i.val+1)) x / rates x := by
  let n := Timing.counter t.log (t.dag.past (i.val+1)) x
  have div : ∀ j ∈ done F t.log x i, rates x ∣ ordinal t.log x j := by
    intro j hj
    obtain ⟨_,rot,mark⟩ := done_iff.mp hj
    exact (marks j x rot).mp mark
  suffices h : (done F t.log x i).card = (Finset.Icc 1 (n / rates x)).card by
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact h
  apply Finset.card_bij (fun j _ ↦ ordinal t.log x j / rates x)
  · intro j hj
    obtain ⟨lt,rot,_⟩ := done_iff.mp hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (increasing good up (j := j) (before_iff.mpr ⟨lt,rot⟩))
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo (div j hj)) pos,
      Nat.div_le_div_right hi⟩
  · intro j hj a ha eq
    have same : ordinal t.log x j = ordinal t.log x a := by
      rw [← Nat.div_mul_cancel (div j hj),← Nat.div_mul_cancel (div a ha),eq]
    exact key_eq good.ground.serial (done_iff.mp hj).2.1 (done_iff.mp ha).2.1 (Prod.ext rfl same)
  intro d hd
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
  have h : d * rates x ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨Nat.mul_pos lo pos,(Nat.le_div_iff_mul_le pos).mp hi⟩
  rw [← complete good up] at h
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
  obtain ⟨lt,rot⟩ := before_iff.mp hj
  exact ⟨j,done_iff.mpr ⟨lt,rot,(marks j x rot).mpr (by rw [eq]; exact dvd_mul_left ..)⟩,
    by rw [eq,Nat.mul_div_cancel _ pos]⟩

theorem complete_count {d n a : Nat} (pos : 0 < d) (lo : n*d ≤ a)
    (hi : a < (n+1)*d) : a / d = n :=
  Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hi))
    ((Nat.le_div_iff_mul_le pos).mpr lo)

theorem end_count {d n a : Nat} (pos : 0 < d) (eq : a+1 = n*d) : a/d+1 = n := by
  cases n with
  | zero => simp at eq
  | succ n =>
    congr 1
    apply complete_count pos
    · rw [Nat.succ_mul] at eq
      omega
    omega

theorem Periodic.delivered (marks : Periodic F t rates) (good : Truth t)
    (pos : ∀ x, 0 < rates x) (order : Batches rates q t) : Delivered F t := by
  intro i x up y other
  obtain ⟨n,lo,hi,others⟩ := order i x up
  obtain ⟨member,stayed,early,count⟩ := others y other
  have atX := (marks.prior_eq good up (pos x)).trans (complete_count (pos x) lo hi)
  refine ⟨member,stayed,?_⟩
  by_cases zero : n = 0
  · refine .inl ⟨atX.trans zero,?_⟩
    intro d seen old
    have nonzero : 0 < Timing.counter t.log (t.dag.past (i.val+1)) y :=
      Timing.counter_pos.mpr ⟨d,seen,old⟩
    rw [count,zero,Nat.zero_mul] at nonzero
    exact Nat.lt_irrefl 0 nonzero
  have nonzero : 0 < Timing.counter t.log (t.dag.past (i.val+1)) y :=
    count.symm ▸ Nat.mul_pos (Nat.pos_of_ne_zero zero) (pos y)
  obtain ⟨j,past,rot⟩ := Timing.counter_pos.mp nonzero
  let s := t.dag.past (i.val+1)
  have dom : Timing.Positive t.dag s :=
    ⟨t.dag.past_closed _,good.log.past _ (Nat.succ_pos _) ⟨x,up⟩⟩
  have warm : Renewed t.log s y := ⟨j,past,dom.pos _ past,rot,early _ past rot⟩
  obtain ⟨e,pe,seen,turn,last,_⟩ :=
    good.source (Nat.succ_pos _) up other (member.active stayed) warm
  have lt := t.dag.ranked seen
  let a : Wide.Slot q := ⟨e-1,by omega⟩
  have ha : a.val+1 = e := Nat.sub_add_cancel pe
  have know : a.val+1 ∈ s := by rwa [ha]
  have sent : Query.update y (a.val+1) ∈ t.log := by rwa [ha]
  have upper : ∀ d ∈ s, Query.update y d ∈ t.log → d ≤ a.val+1 :=
    fun d hd upd ↦ (last.2 d (Finset.mem_insert_of_mem hd) upd).trans ha.ge
  have ord := (count_latest good.log good.ground.serial dom know sent upper).trans count
  refine .inr ⟨a,?_,(marks a y sent).mpr (by rw [ord]; exact dvd_mul_left ..),
    sent,know,upper,fun u d mem ↦ early _ know sent d mem u⟩
  rw [next_number good sent] at ord
  rw [marks.prior_eq good sent (pos y),atX]
  exact end_count (pos y) ord

theorem of_barrier (good : Truth t) (order : Barrier q t) :
    Delivered (every.bit m q) t := by
  apply Periodic.delivered (rates := fun _ ↦ 1) _ good (fun _ ↦ Nat.zero_lt_one) order.batches
  intro i x _
  simp only [label,every_one,one_dvd]

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
