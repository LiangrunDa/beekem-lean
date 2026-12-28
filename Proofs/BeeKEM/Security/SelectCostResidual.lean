module

public import Proofs.BeeKEM.Security.ResidualOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick ViewBound scanBound scan_poly)
open Residual (requiredScreen requiredScreen_iff requiredRules splitPlan)

namespace Log

open Cost (someOf someOf_steps checkBound check_poly)
open Cost.Selected (post post_iff post_steps)

variable {m q L : Nat} (C : Menu m q L) (k : Nat) (tr : Transcript (User m))
    (r : Tables m) (i : Slot q)

def position : Tick Bool :=
  let ch := someOf tr.log fun z ↦ ⟨Screen.challengeAt (i.val+1) z, 3⟩
  let up := someOf tr.log fun z ↦ ⟨Screen.updateAt (i.val+1) z, 3⟩
  ch.both up

theorem position_iff : (position tr i).value = true ↔ Screen.Marked i.val tr := by
  simp only [position, Tick.both, some_value, Screen.marked_iff]

def positionBound (q : Nat) := scanBound (q+1) 3 + scanBound (q+1) 3 + 1

theorem position_steps (len : tr.log.length ≤ q+1) :
    (position tr i).steps ≤ positionBound q := by
  simp only [position, positionBound, Tick.both]
  apply Nat.add_le_add_right _ 1
  exact Nat.add_le_add (someOf_steps (p := 3) len fun _ _ ↦ le_rfl)
    (someOf_steps (p := 3) len fun _ _ ↦ le_rfl)

def review : Tick Bool :=
  let hit := position tr i
  if hit.value then
    let found := first (testRequired C k i tr.dag r tr.log) (List.finRange L)
    ⟨found.value.isSome, hit.steps + 3*L + found.steps + 4⟩
  else ⟨true, hit.steps + 2⟩

theorem review_iff :
    (review C k tr (records tr.log) i).value = true ↔
      (Screen.Marked i.val tr → C.CoversRequired k i tr) := by
  rw [← position_iff tr i]
  simp only [review]
  split
  · rename_i hit
    simp only [hit, true_implies, first_value, testRequired_value, List.find?_isSome,
      List.mem_finRange, true_and, Menu.CoversRequired, Scan.requiredRule_iff]
  · rename_i miss
    exact ⟨fun _ h ↦ (miss h).elim, fun _ ↦ rfl⟩

def reviewBound (m q L : Nat) :=
  positionBound q + 3*L + scanBound L (requiredRuleBound m q (q+1)) + 4

theorem review_steps (len : tr.log.length ≤ q+1) (ok : Fits r (q+1)) :
    (review C k tr r i).steps ≤ reviewBound m q L := by
  have hit := position_steps tr i len
  simp only [review, reviewBound]
  split
  · apply Nat.add_le_add_right _ 4
    apply Nat.add_le_add (Nat.add_le_add_right hit _)
    exact first_steps List.length_finRange.le fun a _ ↦ testRequired_steps C k i tr.dag r tr.log len ok a
  · dsimp only
    omega

def screen : Tick Bool :=
  let score := post k (some tr)
  if score.value then
    let log := extract tr.log
    let ok := testAll (q+1) (review C k tr log.value)
    ⟨ok.value, score.steps + log.steps + ok.steps + 4⟩
  else ⟨true, score.steps + 2⟩

theorem screen_value : (screen C k tr).value = requiredScreen C k tr := by
  rw [Bool.eq_iff_iff, requiredScreen_iff]
  simp only [screen]
  split
  · rename_i yes
    simp only [testAll_value, List.all_eq_true, List.mem_finRange, true_implies,
      extract_value, review_iff, Screen.Accept, (post_iff k tr).mp yes, true_and]
  · rename_i no
    exact ⟨fun _ _ h ↦ (no ((post_iff k tr).mpr h.1)).elim, fun _ ↦ rfl⟩

def screenBound (m q L : Nat) :=
  checkBound (q+1) (q+1) + 2 + extractBound (q+1) + testBound (q+1) (reviewBound m q L) + 4

theorem screen_steps (len : tr.log.length ≤ q+1) (views : ViewBound tr.log (q+1)) :
    (screen C k tr).steps ≤ screenBound m q L := by
  have paid : (post k (some tr)).steps ≤ checkBound (q+1) (q+1) + 2 :=
    post_steps fun _ eq ↦ by cases eq; exact ⟨len, views⟩
  simp only [screen, screenBound]
  split
  · apply Nat.add_le_add_right _ 4
    apply Nat.add_le_add (Nat.add_le_add paid (extract_steps len))
    have ok : Fits (extract tr.log).value (q+1) := by rw [extract_value]; exact fits len views
    exact testAll_steps (fun e ↦ review_steps C k tr _ e len ok)
  · dsimp only
    omega

theorem screen_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ screenBound (m z) (q z) (L z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let four := PolyBound.const 4
  let n := pq.add one
  let log := scan_poly n three
  let hit := (log.add log).add one
  let rule := (((required_poly pm pq n).add (timed_poly pm pq n)).add one).add four
  let review := (((hit.add (three.mul pl)).add (scan_poly pl rule)).add four)
  let start := ((check_poly n n).add (PolyBound.const 2)).add (extract_poly n)
  (start.add (test_poly n review)).add four

end Log

section Single

variable {m q L : Nat} (C : Menu m q L) (k : Nat) (i : Slot q) (tr : Transcript (User m))

def splitGroup : Tick (Fin (L+1)) :=
  let ok := Log.screen C k tr
  if ok.value then
    let selected := (requiredClassifier C k).run i tr
    ⟨selected.value.succ, ok.steps + selected.steps + 3⟩
  else ⟨0, ok.steps + 2⟩

theorem splitGroup_value :
    (splitGroup C k i tr).value = (splitPlan (C.byRequired k) (requiredScreen C k)).part i tr := by
  simp only [splitGroup, Log.screen_value, splitPlan]
  split
  · exact congrArg Fin.succ (Classifier.correct (requiredClassifier C k) i tr)
  · rfl

def residualClassifier : Classifier (splitPlan (C.byRequired k) (requiredScreen C k)).part where
  run := splitGroup C k
  correct := splitGroup_value C k

def splitBound (m q L : Nat) := Log.screenBound m q L + Log.pickRequiredBound m q L (q+1) + 3

theorem residualClassifier_within : (residualClassifier C k).Within (splitBound m q L) := by
  intro j t len views
  have test := Log.screen_steps C k t len views
  simp only [residualClassifier, splitGroup, splitBound]
  split
  · exact Nat.add_le_add_right
      (Nat.add_le_add test (requiredClassifier_within C k j t len views)) 3
  · dsimp only
    omega

end Single

variable {m q L : Nat → Nat} (C : Menus m q L)

def residualPlans : Strategies m q (fun z ↦ L z+1) :=
  fun z k ↦ splitPlan (requiredPlans C z k) (requiredRules C z k)

def residualClassifiers : Classifiers (residualPlans C) :=
  fun z k ↦ residualClassifier (C z k) k

abbrev residualBound (m q L : Nat → Nat) := fun z ↦ splitBound (m z) (q z) (L z)

theorem residual_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (residualBound m q L) :=
  ((Log.screen_poly pm pq pl).add (required_poly pm pq pl)).add (PolyBound.const 3)

theorem residual_bounded : Bounded (residualClassifiers C) (residualBound m q L) :=
  fun z k _ ↦ residualClassifier_within (C z k) k

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
