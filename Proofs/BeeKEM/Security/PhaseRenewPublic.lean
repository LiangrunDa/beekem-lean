module

public import Proofs.BeeKEM.Security.PhaseRenewPeriods

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

variable {R : Policy m}

def Chronology (R : Policy m) (qs : List (Query (User m))) : Prop :=
  ∀ a e, Query.update a e ∈ qs → Eligible R qs a e →
    ∀ b j, Query.update b j ∈ qs → b ≠ a → j < e → Eligible R qs b j

theorem Ordered.chronology (h : Ordered R qs) : Chronology R qs := by
  intro a e up active b j rot ne lt
  rcases le_or_gt j R.cut with early | late
  · exact .inl early
  obtain ⟨pre,post,eq,on⟩ := (eligible_late (late.trans lt) up).mp active
  obtain ⟨left,right,other⟩ := List.mem_iff_append.mp rot
  exact (eligible_late late rot).mpr
    ⟨left,right,other,h _ _ _ _ eq (late.trans lt) on _ _ _ _ other ne late lt⟩

def sorted (R : Policy m) (qs : List (Query (User m))) : Bool :=
  (Scan.updates qs).all fun x ↦ decide (timely R qs x.1 x.2 = true →
    (Scan.updates qs).all (fun y ↦ decide (y.1 ≠ x.1 → y.2 < x.2 → timely R qs y.1 y.2 = true))
      = true)

theorem sorted_iff : sorted R qs = true ↔ Chronology R qs := by
  simp only [sorted,List.all_eq_true,Prod.forall,Scan.mem_updates,decide_eq_true_eq,
    timely_iff,Chronology]

def verifyLog (R : Policy m) (qs : List (Query (User m))) : Bool :=
  requestedOnTime R qs && sorted R qs && confirmed R qs

theorem verifyLog_iff : verifyLog R qs = true ↔ Requests R qs ∧ Chronology R qs ∧ Received R qs := by
  simp only [verifyLog,Bool.and_eq_true,requestedOnTime_iff,sorted_iff,confirmed_iff,and_assoc]

theorem of_log (ok : verifyLog R qs = true) (g : DAG) : Trace R g qs := by
  obtain ⟨req,order,arr⟩ := verifyLog_iff.mp ok
  exact ⟨req,fun _ _ a up active b ne _ j mem rot _ ↦
    order a _ up active b j rot ne (g.ranked mem),arr⟩

theorem Periods.checked (h : Periods R qs) (arrived : Branch.Arrived R.cut qs)
    (order : Ordered R qs) : verifyLog R qs = true :=
  verifyLog_iff.mpr ⟨h.requests,order.chronology,h.received arrived⟩

theorem checked_solo (requests : Requests R qs) (received : Received R qs)
    (only : Branch.Solo R.cut qs x) : verifyLog R qs = true :=
  verifyLog_iff.mpr ⟨requests,(Ordered.of_solo only).chronology,received⟩

theorem admitted_of_log (ok : verifyLog R t.log = true) (order : Serial 1 t.log)
    (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    (((program R q).planWith throughRow).earliest (by decide) k use).ok t = true :=
  (of_log ok t.dag).admitted order real safe

end Renew
end Proofs.BeeKEM.Security.Live.Phase
