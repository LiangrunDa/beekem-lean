module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyPair
public import Proofs.BeeKEM.Security.PhaseWindowSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide Wide.Select Wide.Select.Common.Pack

variable {m q e : Nat} {s i : Wide.Slot q} {t v : Transcript (User m)}

def Quiet (t : Transcript (User m)) (s : Wide.Slot q) : Prop :=
  challengeCount (throughRow s t.log) = 0

structure EqualAt (t v : Transcript (User m)) (s : Wide.Slot q) : Prop where
  log : throughRow s t.log = throughRow s v.log
  graph : ∀ j, 0 < j → j ≤ s.val+1 → t.dag.past j = v.dag.past j

theorem EqualAt.symm (h : EqualAt t v s) : EqualAt v t s :=
  ⟨h.log.symm,fun j lo hi ↦ (h.graph j lo hi).symm⟩

theorem EqualAt.issued_iff {r : Query (User m)} (h : EqualAt t v s)
    (first : Serial 1 t.log) (second : Serial 1 v.log)
    (lo : 0 < issued r) (hi : issued r ≤ s.val+1) :
    r ∈ t.log ↔ r ∈ v.log := by
  have both := iff_of_eq (congrArg (r ∈ ·) h.log)
  rwa [first.through_iff lo,second.through_iff lo,and_iff_left hi,and_iff_left hi] at both

namespace Journey

variable {pre tail : List (Query (User m))} {u : User m} {c j : Nat}

theorem cut_before (tail : List (Query (User m))) (found : ∃ z ∈ pre, issued z = s.val+1) :
    throughRow s (pre ++ tail) = throughRow s pre := by
  induction pre with
  | nil => simp at found
  | cons r rs ih =>
    rw [List.cons_append,throughRow,throughRow]
    cases stop : endsAt s r with
    | true => rfl
    | false =>
      obtain ⟨z,mem,eq⟩ := found
      rcases List.mem_cons.mp mem with rfl | later
      · exact (Bool.false_ne_true (stop.symm.trans ((endsAt_iff _ _).mpr eq))).elim
      exact congrArg (r :: ·) (ih ⟨_,later,eq⟩)

theorem cut_after (late : ∀ z ∈ pre, issued z < e) (h : e ≤ s.val+1) :
    Query.challenge u c j ∈ throughRow s (pre ++ .challenge u c j :: tail) := by
  induction pre with
  | nil => exact List.mem_cons_self
  | cons r rs ih =>
    have small := late r List.mem_cons_self
    have no : endsAt s r ≠ true := mt (endsAt_iff _ _).mp (by omega)
    rw [List.cons_append,throughRow,ite_eq_right no]
    exact List.mem_cons_of_mem _ (ih fun _ hit ↦ late _ (List.mem_cons_of_mem _ hit))

theorem CommonPast.quiet_iff (p : CommonPast 1 e t v pre)
    (lit : t.log = pre ++ .challenge u c j :: tail) :
    Quiet t s ↔ s.val+1 < e := by
  rw [Quiet,lit]
  constructor
  · intro h
    by_contra! late
    exact (count_positive (cut_after (u := u) (c := c) (j := j) (tail := tail) p.early late)).ne h.symm
  intro lt
  rw [cut_before _ (p.prior _ (Nat.succ_pos _) lt)]
  obtain ⟨after,split⟩ := through_prefix s pre
  have count := p.quiet
  rw [← split,challengeCount,List.countP_append] at count
  exact Nat.eq_zero_of_add_eq_zero_right count

theorem Paired.earlier (h : Paired 1 t v) (hs : Quiet t s) (le : i ≤ s) : Quiet t i := by
  rcases h with ⟨rfl,z⟩ | ⟨b,qs,u,c,j,l,r,p,lt,fee,gee⟩
  · obtain ⟨after,split⟩ := through_prefix i t.log
    rw [← split,challengeCount,List.countP_append] at z
    exact Nat.eq_zero_of_add_eq_zero_right z
  exact (p.quiet_iff fee).mpr ((Nat.succ_le_succ le).trans_lt ((p.quiet_iff fee).mp hs))

theorem Paired.equal (h : Paired 1 t v) (hs : Quiet t s) : EqualAt t v s := by
  rcases h with ⟨rfl,_⟩ | ⟨b,qs,u,c,j,l,r,p,lt,fee,gee⟩
  · exact ⟨rfl,fun _ _ _ ↦ rfl⟩
  have small := (p.quiet_iff fee).mp hs
  have cut := p.prior _ (Nat.succ_pos _) small
  refine ⟨?_,fun i lo hi ↦ p.fixed i lo (hi.trans_lt small)⟩
  rw [fee,gee,cut_before _ cut,cut_before _ cut]

theorem Paired.quiet (h : Paired 1 t v) (short : challengeCount t.log ≤ 1)
    (ask : Query.challenge u c (i.val+1) ∈ t.log) : Quiet t i := by
  rcases h with ⟨_,z⟩ | ⟨b,qs,x,y,j,l,r,p,lt,fee,gee⟩
  · exact ((count_positive ask).ne z.symm).elim
  have seen : Query.challenge x y j ∈ t.log := fee.symm ▸ List.mem_append_right _ List.mem_cons_self
  have eq := (Query.challenge.inj (unique_challenge short ask seen)).2.2
  exact (p.quiet_iff fee).mpr (eq.trans_lt lt)

theorem Paired.transfer (h : Paired 1 t v) (short : challengeCount t.log ≤ 1)
    (ask : Query.challenge u c j ∈ t.log) : Query.challenge u c j ∈ v.log := by
  rcases h with ⟨rfl,_⟩ | ⟨b,qs,x,y,d,l,r,p,lt,fee,gee⟩
  · exact ask
  have seen : Query.challenge x y d ∈ t.log := fee.symm ▸ List.mem_append_right _ List.mem_cons_self
  rw [unique_challenge short ask seen,gee]
  exact List.mem_append_right _ List.mem_cons_self

end Journey

end Proofs.BeeKEM.Security.Live.Phase.Learning
