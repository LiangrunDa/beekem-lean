module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheck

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

namespace Check

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {l : View}

variable {pre post front back : List (Query (User m))}
open Pack (issued)

theorem together {α : Type} {xs : List α} {a b : α}
    (left : a ∈ xs) (right : b ∈ xs) (ne : a ≠ b) :
    (∃ pre post, xs = pre ++ a :: post ∧ b ∈ pre) ∨
    (∃ pre post, xs = pre ++ b :: post ∧ a ∈ pre) := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem left
  rcases List.mem_append.mp right with earlier | later
  · exact .inl ⟨_,_,rfl,earlier⟩
  obtain ⟨more,tail,rfl⟩ := List.append_of_mem ((List.mem_cons.mp later).resolve_left ne.symm)
  exact .inr ⟨pre ++ a :: more,tail,by simp,by simp⟩

theorem earlier_in_prefix (ordered : (pre ++ post).Pairwise Opening.Earlier)
    (leak : Query.compromise x l ∈ pre) {b : Query (User m)}
    (h : b ∈ pre ++ post) (pos : 0 < issued b) (mem : issued b ∈ l) : b ∈ pre := by
  apply (List.mem_append.mp h).resolve_right
  intro after
  have later := (List.pairwise_append.mp ordered).2.2 _ leak b after
  exact (Nat.lt_irrefl _ (later x l rfl pos _ mem)).elim

theorem marked_in_prefix (eq : t.log = pre ++ post)
    (ordered : t.log.Pairwise Opening.Earlier)
    (leak : Query.compromise x l ∈ pre)
    (h : Before F t i x l j) : Earlier F pre i x l j := by
  obtain ⟨lt,yes,seen,up⟩ := h
  rw [Names.label,eq] at yes
  rw [eq] at ordered up
  have mem := earlier_in_prefix ordered leak up (Nat.succ_pos _) seen
  rw [Learning.Journey.cut_before (s := j) post ⟨_,mem,rfl⟩] at yes
  exact ⟨lt,yes,seen,mem⟩

theorem Pair.closed (ok : Pair F early pre i x l)
    (eq : t.log = pre ++ post) (ordered : t.log.Pairwise Opening.Earlier)
    (leak : Query.compromise x l ∈ pre) (pos : ∀ d ∈ l, 0 < d) :
    Empty F (preMark early) t i x l ∨ Received F (preMark early) t i x l := by
  have transfer {a : Wide.Slot q} := marked_in_prefix (F := F) (i := i) (j := a) eq ordered leak
  rcases ok with ⟨yes,none⟩ | ⟨order,d,⟨⟨a,c,hit⟩,pd,y,rot⟩,seen,last⟩
  · exact .inl ⟨not_not.mpr yes,fun j h ↦ none j (transfer h)⟩
  have sub : pre ⊆ t.log := eq.symm ▸ List.subset_append_left pre post
  refine .inr ⟨d,⟨⟨a,c,sub hit⟩,pd,y,sub rot⟩,seen,?_,?_⟩
  · intro use j mem up _ u hu b add
    rw [eq] at ordered up add
    exact order use j mem (earlier_in_prefix ordered leak up (pos _ mem) mem) u hu b
      (earlier_in_prefix ordered leak add (pos _ hu) hu)
  intro j h old
  exact (t.dag.ranked old).not_ge (last j (transfer h))

theorem prior_point (clock : t.log.Pairwise Ordered) (eq : t.log = pre ++ post)
    {u : User m} {c : Nat}
    (asked : Query.challenge u c (i.val+1) ∈ pre) (up : IsUpdate t.log (i.val+1)) :
    Timing.Checkpoint pre (i.val+1) := by
  obtain ⟨a,sent⟩ := up
  refine ⟨⟨u,c,asked⟩,Nat.succ_pos _,a,?_⟩
  rw [eq] at clock sent
  apply (List.mem_append.mp sent).resolve_right
  intro after
  exact Nat.lt_irrefl _ ((List.pairwise_append.mp clock).2.2 _ asked _ after
    u c _ rfl (Nat.succ_pos _))

theorem Steps.reports (ok : Steps F early [] t.log) (actual : Timing.Actual t.dag t.log)
    (ordered : t.log.Pairwise Opening.Earlier) (clock : t.log.Pairwise Ordered) :
    Reports F (preMark early) t := by
  rintro i ⟨⟨u,c,_,asked⟩,up⟩ x l leak
  have yes (pre post : List (Query (User m))) (eq : t.log = pre ++ post)
      (mem : Query.compromise x l ∈ pre) (h : Pair F early pre i x l) :
      Empty F (preMark early) t i x l ∨
        SentBetween F (preMark early) t i x l ∨ Received F (preMark early) t i x l :=
    (h.closed eq ordered mem (actual.positive _ _ leak)).imp_right Or.inr
  rcases together asked leak (by cases ·) with ⟨pre,post,eq,first⟩ | ⟨pre,post,eq,first⟩
  · let now := Query.challenge u c (i.val+1)
    have here : t.log = (pre ++ [now]) ++ post := by simpa [now] using eq
    have earlier : Permit F early pre now := by
      simpa only [List.nil_append] using ok pre _ post eq
    have point := prior_point clock here (u := u) (c := c) (by simp [now]) up
    exact yes _ _ here (List.mem_append_left _ first) (earlier i rfl point x l first)
  let now := Query.compromise x l
  have here : t.log = (pre ++ [now]) ++ post := by simpa [now] using eq
  have earlier : Permit F early pre now := by
    simpa only [List.nil_append] using ok pre _ post eq
  have point := prior_point clock here (List.mem_append_left _ first) up
  exact yes _ _ here (by simp [now]) (earlier i point)

theorem Steps.checked (ok : Steps F early [] t.log) (actual : Timing.Actual t.dag t.log)
    (replayed : Learning.Replayed t) (ordered : t.log.Pairwise Opening.Earlier)
    (clock : t.log.Pairwise Ordered) :
    Checked (r := 0) F (fun _ ↦ flag q (preMark early)) t :=
  certified (ok.direct replayed) (ok.reports actual ordered clock) actual

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
