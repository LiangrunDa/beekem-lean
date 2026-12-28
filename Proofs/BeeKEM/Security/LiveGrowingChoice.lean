module

public import Proofs.BeeKEM.Security.LiveGrowingSparseFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open IdealSecret SingleChallenge Wide

section Branch

variable {U Ω : Type} {P : Suite} {n : Nat} {a b : U} {xs : List U}

def lead (a b : U) (j : Fin 2) := if j = 0 then a else b

theorem swap (good : (a :: b :: xs).Nodup) (j : Fin 2) :
    (lead a b j :: lead b a j :: xs).Nodup := by
  unfold lead
  split
  · exact good
  · exact (List.Perm.swap b a xs).nodup_iff.mp good

abbrev Decide (U : Type) (P : Suite) := (U → P.PK) → Fin 2
abbrev Judges (U : Type) (P : Suite) (n : Nat) := Fin 2 → Live.Wave.Round.Judge U P n

def branch (a b : U) (xs : List U) (r : Nat) (guess : Judges U P n) (j : Fin 2) :=
  Recovery.player (lead a b j) (lead b a j) xs r (guess j)

def player (a b : U) (xs : List U) (r : Nat) (pick : Decide U P) (guess : Judges U P n) :
    Game.Player U (Archive.Response U P n) :=
  fun reply ↦
    let j := match reply with
      | .inl (.ready table) => pick table
      | _ => 0
    branch a b xs r guess j reply

variable (a b xs) (r : Nat) (pick : Decide U P) (guess : Judges U P n)

theorem bound : Game.QueryBound (player a b xs r pick guess) (cost xs.length r + 2) := by
  intro reply
  unfold player
  exact Recovery.bound _ _ _ _ _ reply

theorem first_log (sa sb : View) :
    ∃ tail, log a b xs r sa sb = Query.create a 0 :: tail := by
  have start : ∃ tail, setupLog a b xs = Query.create a 0 :: tail := by
    induction xs with
    | nil => exact ⟨_, rfl⟩
    | cons u xs ih =>
      obtain ⟨_, hist⟩ := ih
      rw [setupLog, hist]
      exact ⟨_, rfl⟩
  obtain ⟨_, hist⟩ := start
  rw [log, Growing.log, firstLog, hist]
  exact ⟨_, rfl⟩

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n))

def part (a : U) (tr : Transcript U) : Fin 2 :=
  match tr.log with
  | .create u _ :: _ => if u = a then 0 else 1
  | _ => 0

theorem actual :
    (D.derived f).game.run (player a b xs r pick guess) k w ω =
      (D.derived f).game.run (branch a b xs r guess (pick (D.initial ω.1))) k w ω := rfl

theorem unchanged :
    D.derivedFinal f (player a b xs r pick guess) k w ω =
      D.derivedFinal f (branch a b xs r guess (pick (D.initial ω.1))) k w ω := rfl

theorem public_tree (I : Public.Inputs U P) :
    I.tree (player a b xs r pick guess) k = I.tree (branch a b xs r guess (pick I.initial)) k :=
  rfl

variable {a b xs} (good : (a :: b :: xs).Nodup)
include good

theorem derived :
    let j := pick (D.initial ω.1)
    let tr := (D.derived f).game.run (player a b xs r pick guess) k w ω
    Reached (lead a b j) (lead b a j) xs k r tr.dag tr.log ∧ part a tr = j := by
  intro j tr
  have record : Reached (lead a b j) (lead b a j) xs k r tr.dag tr.log :=
    Recovery.derived D f k r (swap good j) w ω (guess j)
  refine ⟨record, ?_⟩
  obtain ⟨sa, sb, hist⟩ := record.shapes
  obtain ⟨tail, start⟩ := first_log (lead a b j) (lead b a j) xs r sa sb
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
  rw [part, hist, start]
  by_cases left : j = 0
  · simp [lead, left]
  · have right : j = 1 := by omega
    simp [lead, right, ne]

theorem original :
    let j := pick (D.initial ω.1)
    let tr := D.controller.source.game.run (player a b xs r pick guess) k w ω
    Reached (lead a b j) (lead b a j) xs k r tr.dag tr.log ∧ part a tr = j := by
  rw [← D.original]
  exact derived r pick guess D Data.unchanged k w ω good

theorem scored (pos : 0 < k) (le : k ≤ r) :
    let B := player a b xs r pick (fun _ _ ↦ true)
    let tr := (D.derived f).game.run B k w ω
    Screen.Accept k (xs.length+3) tr ∧ Screen.Accept k (xs.length+4) tr :=
  Recovery.scored D f k r (swap good (pick (D.initial ω.1))) w ω pos le

end Branch

section Groups

variable {P : Suite} {n m q h : Nat} {a b : User m} {xs : List (User m)}

def scheme (a b : User m) (q : Nat) : Select.Plan m q 2 where
  part _ := part a
  mask i j := Four.mark (lead a b j) i
  active _ _ := Four.active _ _

theorem different (ne : a ≠ b) (i : Wide.Slot q) :
    (scheme a b q).mask i 0 ≠ (scheme a b q).mask i 1 := by
  intro eq
  have bad := congrArg (fun M ↦ M.initial a) eq
  simp [scheme, Four.mark, lead, ne] at bad

def table (a b : User m) (l q : Nat) (enough : l+5 ≤ q+1) :
    Select.Sparse (scheme a b q) 2 2 (l+5) where
  targets := candidates l q enough
  rows i j := (Four.table (lead a b j) l q enough).rows i 0
  ordered i j := (Four.table (lead a b j) l q enough).ordered i 0
  covers i j := (Four.table (lead a b j) l q enough).covers i 0

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)
    (f : Transform (Draw P m q h) n) (k r : Nat)
    (pick : Decide (User m) P) (guess : Judges (User m) P n) (good : (a :: b :: xs).Nodup)
    (room : Nat.clog 2 (q+2) < h) (limit : cost xs.length r + 1 ≤ q)

include good

theorem covered (enough : xs.length+5 ≤ q+1) :
    (table a b xs.length q enough).targets.Covers (player a b xs r pick guess) k := by
  intro I read policy u c i hit
  let j := pick I.initial
  exact Four.covered k r (guess j) (swap good j) enough I read policy u c i hit

include room limit in
theorem ready :
    Select.Ready (scheme a b q) hh K e f (player a b xs r pick guess) k x := by
  let D := generate m q h hh K e
  let j := pick (D.initial x)
  have fixed := Four.ready hh K e x f k r (guess j) (swap good j) room limit
  intro i group y _ accept
  have eq : j = group :=
    (derived r pick guess D f k (fun _ ↦ false) (x,y) good).2.symm.trans accept.2
  subst group
  exact fixed i 0 y ⟨accept.1, rfl⟩

end Groups

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
