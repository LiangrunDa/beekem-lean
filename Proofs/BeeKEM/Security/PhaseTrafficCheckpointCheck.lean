module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointSignals
public import Proofs.BeeKEM.Security.PhaseTrafficGuardPrefix
public import Proofs.BeeKEM.Security.PhaseTrafficPlayer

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
abbrev preMark (early : User m → Bool) := fun x ↦ early x ≠ true

def Earlier (F : Feature m q 2) (qs : List (Query (User m))) (i : Wide.Slot q)
    (x : User m) (l : View) (j : Wide.Slot q) : Prop :=
  j < i ∧ F.get j (throughRow j qs) = 1 ∧ j.val+1 ∈ l ∧ Query.update x (j.val+1) ∈ qs

def Pair (F : Feature m q 2) (early : User m → Bool) (qs : List (Query (User m)))
    (i : Wide.Slot q) (x : User m) (l : View) : Prop :=
  (early x = true ∧ ∀ j, ¬ Earlier F qs i x l j) ∨
  ((early x ≠ true → Timing.InOrder qs l x) ∧
   ∃ d, Timing.Checkpoint qs d ∧ d ∈ l ∧ ∀ j, Earlier F qs i x l j → j.val+1 ≤ d)

def AtSend (F : Feature m q 2) (early : User m → Bool) (xs : List (Query (User m)))
    (i : Wide.Slot q) (a : User m) : Prop :=
  ∀ y, y ≠ a →
    let src := Roster.source (Bands.decode xs) (Guard.complete xs) (i.val+1) y
    (src = some none → early y ≠ true) ∧
    ∀ j : Wide.Slot q, j < i → src = some (some (j.val+1)) →
      F.get j (throughRow j xs) = 1

def Permit (F : Feature m q 2) (early : User m → Bool) (pre : List (Query (User m)))
    (r : Query (User m)) : Prop :=
  let xs := pre ++ [r]
  match r with
  | .update a e => ∀ i : Wide.Slot q, e = i.val+1 → AtSend F early xs i a
  | .challenge _ _ e => ∀ i : Wide.Slot q, e = i.val+1 →
      Timing.Checkpoint xs e →
      ∀ x l, Query.compromise x l ∈ pre → Pair F early xs i x l
  | .compromise x l =>
      ∀ i : Wide.Slot q, Timing.Checkpoint xs (i.val+1) → Pair F early xs i x l
  | _ => True

def Steps (F : Feature m q 2) (early : User m → Bool) (pre xs : List (Query (User m))) :=
  ∀ left r right, xs = left ++ r :: right → Permit F early (pre ++ left) r

variable {r₁ : Query (User m)}

theorem step : Steps F early pre (r₁ :: post) ↔
    Permit F early pre r₁ ∧ Steps F early (pre ++ [r₁]) post := by
  constructor
  · intro h
    refine ⟨by simpa using h [] r₁ post rfl,?_⟩
    intro left b right eq
    simpa [List.append_assoc] using h (r₁ :: left) b right (by simp [eq])
  · rintro ⟨now,later⟩ (_|⟨u,left⟩) b right eq
    · obtain ⟨rfl,_⟩ := List.cons.inj eq
      simpa using now
    · obtain ⟨rfl,rest⟩ := List.cons.inj eq
      simpa [List.append_assoc] using later left b right rest

theorem current (log : Serial d (pre ++ r₁ :: post)) (cut : issued r₁ = i.val+1) :
    throughRow i (pre ++ r₁ :: post) = pre ++ [r₁] := by
  induction pre generalizing d with
  | nil => simp [throughRow,(Pack.endsAt_iff _ _).mpr cut]
  | cons a xs ih =>
    rw [List.cons_append] at log
    have smaller := log.lt_tail (List.mem_append_right xs (List.mem_cons_self (a := r₁)
      (l := post))) (cut.symm ▸ Nat.succ_pos _)
    have no : Pack.endsAt i a ≠ true :=
      fun yes ↦ smaller.ne (((Pack.endsAt_iff ..).mp yes).trans cut.symm)
    have tail : ∃ d, Serial d (xs ++ r₁ :: post) :=
      log.elim (fun h ↦ ⟨_,h.2⟩) (fun h ↦ ⟨_,h.2⟩)
    rw [List.cons_append,throughRow,ite_eq_right no,ih tail.choose_spec,List.cons_append]

theorem Steps.posted (ok : Steps F early [] t.log) (actual : Learning.Replayed t)
    (up : Query.update x (i.val+1) ∈ t.log) :
    AtSend F early (throughRow i t.log) i x := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem up
  have now : Permit F early pre (.update x (i.val+1)) := by
    simpa only [List.nil_append] using ok pre _ post eq
  have order : Serial 1 (pre ++ Query.update x (i.val+1) :: post) := eq ▸ actual.serial
  rw [eq,current order rfl]
  exact now i rfl

theorem Steps.direct (ok : Steps F early [] t.log) (actual : Learning.Replayed t) :
    Direct F (preMark early) t := by
  constructor
  · rintro i y ⟨⟨x,up,other,_⟩,tag⟩
    have eq := Guard.source_eq (i := i) (j := i) actual ⟨x,up⟩ le_rfl y
    exact ((ok.posted actual up) y other).1 (eq.symm.trans tag)
  intro i j edge
  have lt := edge.lt
  obtain ⟨x,y,up,other,_,_,_,tag⟩ := edge
  have eq := Guard.source_eq (i := i) (j := i) actual ⟨x,up⟩ le_rfl y
  have yes := ((ok.posted actual up) y other).2 j lt (eq.symm.trans tag)
  rw [Guard.shorter actual.serial (Nat.succ_pos _) lt.le] at yes
  exact yes

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
