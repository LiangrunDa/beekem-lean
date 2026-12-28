module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common.Pack

variable {m q d : Nat} {i j : Wide.Slot q} {b : User m} {t v : Transcript (User m)}
    {qs : List (Query (User m))}

namespace Journal

def direct (i : Wide.Slot q) (xs : List (Query (User m))) : Mask m q where
  initial b := (List.finRange (m+1)).any fun a ↦
    decide ((a,i.val+1) ∈ Scan.updates xs ∧ b ≠ a ∧
      Roster.source (decode xs) xs (i.val+1) b = some none)
  row := Scan.rosterRow (decode xs) xs i

theorem initial_iff (ok : Replayed t) :
    (direct i (word i t)).initial b = true ↔ RosterInitial t.dag t.log i b := by
  simp only [direct,List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq,
    Scan.mem_updates,kept (i := i) ok.serial (Nat.succ_pos _) le_rfl]
  constructor
  · rintro ⟨u,hit,ne,src⟩
    have old := (ok.source_eq (i := i) ⟨_,hit⟩ b).trans src
    exact ⟨⟨u,hit,ne,ok.cold _ (Nat.succ_pos _) ⟨_,hit⟩ b old⟩,old⟩
  rintro ⟨⟨u,hit,ne,_⟩,old⟩
  exact ⟨u,hit,ne,(ok.source_eq (i := i) ⟨_,hit⟩ b).symm.trans old⟩

theorem row_iff (ok : Replayed t) :
    (direct i (word i t)).row j = true ↔ RosterRow t.dag t.log i j := by
  rw [direct,Scan.rosterRow_iff,RosterRow,RosterRow,← ok.past i]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [kept ok.serial (Nat.succ_pos _) le_rfl]
  refine and_congr_right fun hit ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun prior ↦ ?_
  have up : IsUpdate t.log (i.val+1) := ⟨_,hit⟩
  have earlier : j.val+1 ≤ i.val+1 := (t.dag.ranked prior).le
  rw [kept ok.serial (Nat.succ_pos _) earlier,ok.latest_iff up,ok.source_eq up]

theorem take (order : Serial d qs) (small : d ≤ j.val+1) (lt : j < i) :
    throughRow j (throughRow i qs) = throughRow j qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    have no : endsAt i r ≠ true := by
      intro yes
      have eq := (endsAt_iff i r).mp yes
      have before : j.val < i.val := lt
      rcases order with ⟨off,_⟩ | ⟨on,_⟩ <;> omega
    rw [throughRow,ite_eq_right no,throughRow,throughRow]
    cases same : endsAt j r with
    | true => rfl
    | false =>
      obtain ⟨_,d',next,tail⟩ := order.skip small same
      exact congrArg (r :: ·) (ih tail next)

theorem filtered (j : Wide.Slot q) (qs : List (Query (User m))) :
    throughRow j (key qs) = key (throughRow j qs) := by
  induction qs with
  | nil => rfl
  | cons r rs ih =>
    rw [throughRow,key,List.filter_cons]
    cases on : keep r with
    | true =>
      rw [ite_eq_left rfl,throughRow,key,List.filter_cons,ite_eq_left on]
      cases endsAt j r with
      | true => rfl
      | false => exact congrArg (r :: ·) ih
    | false =>
      have off : endsAt j r ≠ true := fun yes ↦
        Bool.false_ne_true (on.symm.trans (keep_of_pos
          ((Nat.succ_pos _).trans_eq ((endsAt_iff j r).mp yes).symm)))
      rw [ite_eq_right Bool.false_ne_true,ite_eq_right off,key,List.filter_cons,
        ite_eq_right (Bool.eq_false_iff.mp on)]
      exact ih

theorem child (ok : Replayed t) (lt : j < i) :
    throughRow j (word i t) = word j t := by
  rw [word,filtered,take ok.serial (Nat.succ_pos _) lt,word]

theorem earlier (l : Replayed t) (r : Replayed v) (same : word i t = word i v) (lt : j < i) :
    word j t = word j v := by
  rw [← child l lt,← child r lt,same]

end Journal

end Proofs.BeeKEM.Security.Live.Phase.Learning
