module

public import Proofs.BeeKEM.Security.PhaseRenewCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

variable {R : Policy m}

def OpenAt (R : Policy m) (x : User m) (pre : List (Query (User m))) : Prop :=
  R.allowance x = none ∨ ∃ d, R.allowance x = some d ∧ Recent x d pre

def Periods (R : Policy m) (qs : List (Query (User m))) : Prop :=
  ∀ pre post x e, qs = pre ++ .update x e :: post → R.cut < e →
    (Checkpoint qs e → OpenAt R x pre) ∧
    (OpenAt R x pre → ∀ s, Query.compromise x s ∈ qs → e ∈ s →
      ∃ c ∈ s, Checkpoint qs c ∧ e ≤ c)

def Ordered (R : Policy m) (qs : List (Query (User m))) : Prop :=
  ∀ pre post x e, qs = pre ++ .update x e :: post → R.cut < e → OpenAt R x pre →
    ∀ left right y j, qs = left ++ .update y j :: right →
    y ≠ x → R.cut < j → j < e → OpenAt R y left

theorem eligible_late (late : R.cut < e) (up : Query.update x e ∈ qs) :
    Eligible R qs x e ↔
      ∃ pre post, qs = pre ++ .update x e :: post ∧ OpenAt R x pre := by
  constructor
  · rintro (early | full | ⟨d,pre,post,limit,eq,near⟩)
    · exact (late.not_ge early).elim
    · obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp up
      exact ⟨pre,post,eq,.inl full⟩
    exact ⟨pre,post,eq,.inr ⟨d,limit,near⟩⟩
  · rintro ⟨pre,post,eq,full | ⟨d,limit,near⟩⟩
    · exact .inr (.inl full)
    exact .inr (.inr ⟨d,pre,post,limit,eq,near⟩)

theorem Periods.requests (h : Periods R qs) : Requests R qs := by
  intro e hit x up
  rcases le_or_gt e R.cut with early | late
  · exact .inl early
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp up
  exact (eligible_late late up).mpr ⟨pre,post,eq,(h _ _ _ _ eq late).1 hit⟩

theorem Periods.received (h : Periods R qs) (arrived : Branch.Arrived R.cut qs) :
    Received R qs := by
  intro x s leak
  obtain ⟨c,point,seen,cap,joins⟩ := arrived x s leak
  let found := s ∩ Scan.points qs
  have base : c ∈ found := Finset.mem_inter.mpr ⟨seen,Scan.mem_points.mpr point⟩
  have nonempty : found.Nonempty := ⟨_,base⟩
  have mem := Finset.mem_inter.mp (found.max'_mem nonempty)
  have high := Finset.le_max' found c base
  refine ⟨_,Scan.mem_points.mp mem.2,mem.1,fun j old u add ↦ (joins j old u add).trans high,?_⟩
  intro e inView up marked
  rcases le_or_gt e R.cut with early | late
  · exact early.trans (cap.trans high)
  obtain ⟨pre,post,eq,on⟩ := (eligible_late late up).mp marked
  obtain ⟨p,got,asked,le⟩ := (h _ _ _ _ eq late).2 on s leak inView
  exact le.trans (Finset.le_max' found _ (Finset.mem_inter.mpr ⟨got,Scan.mem_points.mpr asked⟩))

theorem Ordered.peers (order : Ordered R qs) (g : DAG) : Peers R g qs := by
  intro e _ a up openA b ne _ j old rot _
  rcases le_or_gt j R.cut with early | late
  · exact .inl early
  have lt := g.ranked old
  obtain ⟨pre,post,eq,on⟩ := (eligible_late (late.trans lt) up).mp openA
  obtain ⟨left,right,other⟩ := List.mem_iff_append.mp rot
  exact (eligible_late late rot).mpr
    ⟨left,right,other,order _ _ _ _ eq (late.trans lt) on _ _ _ _ other ne late lt⟩

theorem Ordered.of_solo (solo : Branch.Solo R.cut qs x) : Ordered R qs := by
  intro pre post a e eq late _ left right b j other ne old _
  have ha := solo _ late a (List.mem_iff_append.mpr ⟨_,_,eq⟩)
  have hb := solo _ old b (List.mem_iff_append.mpr ⟨_,_,other⟩)
  exact (ne (hb.trans ha.symm)).elim

theorem Periods.trace (h : Periods R qs) (arrived : Branch.Arrived R.cut qs)
    (order : Ordered R qs) (g : DAG) : Trace R g qs :=
  ⟨h.requests,order.peers g,h.received arrived⟩

theorem Periods.solo (h : Periods R qs) (arrived : Branch.Arrived R.cut qs)
    (only : Branch.Solo R.cut qs x) (g : DAG) : Trace R g qs :=
  h.trace arrived (.of_solo only) g

end Renew
end Proofs.BeeKEM.Security.Live.Phase
