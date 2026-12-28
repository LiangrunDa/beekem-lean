module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Local

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {p : State} {l : View} {pre post : List (Query (User m))}

theorem Valid.asked (ok : Valid F early t.log p) (clock : t.log.Pairwise Ordered)
    (target : Targets (Common.all m) t.log i) :
    label F t i = 1 ∧ i.val+1 ∈ p.asked := by
  obtain ⟨⟨a,c,_,h⟩,up⟩ := target
  obtain ⟨pre,post,eq⟩ := List.append_of_mem h
  let r := Query.challenge a c (i.val+1)
  have here : t.log = (pre ++ [r]) ++ post := by simpa [r] using eq
  have pt := Check.prior_point clock here (u := a) (c := c) (by simp [r]) up
  have mem := Scan.mem_points.mpr pt
  obtain ⟨s,allow,includeOp,_⟩ := ok.localStep pre r post eq
  simp only [notice,r,ite_eq_left mem,Notice.accepts,Notice.step,
    Bool.and_eq_true,decide_eq_true_eq] at allow includeOp
  refine ⟨?_,includeOp (Finset.mem_insert_self ..)⟩
  obtain ⟨x,rot⟩ := pt.2.2
  rw [Names.label,here,Learning.Journey.cut_before post ⟨_,rot,rfl⟩]
  exact allow.1 i rfl

theorem Valid.sent (ok : Valid F early t.log p) (real : Learning.Replayed t)
    (clock : t.log.Pairwise Ordered) : SentAfter F early t := by
  intro i target
  refine ⟨(ok.asked clock target).1,?_⟩
  intro j _ marked x up
  obtain ⟨pre,post,eq⟩ := List.append_of_mem up
  obtain ⟨a,allowed,_⟩ := ok.localStep _ _ _ eq
  simp only [notice,Notice.accepts,decide_eq_true_eq,Check.Eval.pending_eq,
    Check.atSend_iff] at allowed
  have serial : Serial 1 (pre ++ Query.update x (j.val+1) :: post) := eq ▸ real.serial
  rw [Names.label,eq,Check.current serial rfl] at marked
  rw [eq,Check.current serial rfl]
  exact allowed j rfl marked

theorem old_entry (eq : t.log = pre ++ .compromise x l :: post)
    (order : t.log.Pairwise Opening.Earlier) {op : Query (User m)}
    (mem : op ∈ t.log) (pos : 0 < Pack.issued op) (seen : Pack.issued op ∈ l) :
    op ∈ pre := by
  have same : t.log = (pre ++ [.compromise x l]) ++ post := by simp [eq]
  rw [same] at mem order
  have prior := Check.earlier_in_prefix order (x := x) (l := l) (by simp) mem pos seen
  apply (List.mem_append.mp prior).resolve_right
  intro late
  obtain rfl := List.mem_singleton.mp late
  exact Nat.lt_irrefl _ pos

theorem empty (eq : t.log = pre ++ .compromise x l :: post)
    (order : t.log.Pairwise Opening.Earlier)
    (no : free F early pre x l = true) : Empty F (preMark early) t i x l := by
  obtain ⟨absent,guard⟩ := free_iff.mp no
  refine ⟨not_not.mpr absent,?_⟩
  rintro j ⟨_,marked,mem,rot⟩
  have earlier := old_entry eq order rot (Nat.succ_pos _) mem
  rw [Names.label,eq,Learning.Journey.cut_before _ ⟨_,earlier,rfl⟩] at marked
  exact guard j mem earlier marked

theorem Valid.notified (ok : Valid F early t.log p) (actual : Timing.Actual t.dag t.log)
    (order : t.log.Pairwise Opening.Earlier) (clock : t.log.Pairwise Ordered) :
    Notified F early t := by
  intro i target x l leak
  obtain ⟨pre,post,eq⟩ := List.append_of_mem leak
  obtain ⟨s,allow,_,eligible⟩ := ok.localStep pre _ post eq
  by_cases no : free F early pre x l = true
  · exact .inl (empty eq order no)
  simp only [notice,ite_eq_right no,Notice.accepts,Notice.step,Bool.and_eq_true,
    decide_eq_true_eq,Traffic.inOrder_iff] at allow eligible
  have delivered := (Finset.mem_inter.mp (eligible (ok.sound (ok.asked clock target).2))).2
  refine .inr ⟨?_,.inl delivered⟩
  intro use j seen rot _ b mem a add
  have pos := actual.positive x l leak
  exact allow.1 use j seen (old_entry eq order rot (pos j seen) seen) b mem a
    (old_entry eq order add (pos b mem) mem)

theorem Valid.schedule (ok : Valid F early t.log p) (real : Learning.Replayed t)
    (actual : Timing.Actual t.dag t.log) (order : t.log.Pairwise Opening.Earlier)
    (clock : t.log.Pairwise Ordered) : Schedule F early t :=
  ⟨ok.sent real clock,ok.notified actual order clock⟩

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
