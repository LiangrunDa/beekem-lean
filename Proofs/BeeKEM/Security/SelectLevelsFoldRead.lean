module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFind

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Cost (Tick ViewBound scanBound scan_poly)

variable {L p : Nat} (B : Fin L → Mask m q) (hh : 0 < h) (k : Nat) (i : Slot q)
    (f : Transcript (User m) → Tick Bool) (a : Fin L) (t : Transcript (User m))

def read : Tick Bool :=
  let good := Cost.check t.dag k t.log
  let marked := Grow.marked i t
  let gate := f t
  let r := find hh k i t B
  ⟨(good.value && t.guess) && marked.value && gate.value && decide (r.value = some a),
    good.steps + marked.steps + gate.steps + r.steps + 9⟩

def list : Listing m q L where
  mask := B
  test a t := (read B hh k i f a t).value

theorem read_iff :
    (list B hh k i f).test a t = true ↔
      Screen.Accept k i.val t ∧ (f t).value = true ∧ (find hh k i t B).value = some a := by
  simp only [list,read,Bool.and_eq_true,Cost.check_iff,Grow.marked_iff,decide_eq_true_eq,
    Screen.Accept,Game.Accept,and_assoc]

theorem sound : (list B hh k i f).Sound k i :=
  fun a t hit ↦ ((read_iff B hh k i f a t).mp hit).1

theorem unique : (list B hh k i f).Unique := by
  intro t a b ha hb
  have ea := ((read_iff B hh k i f a t).mp ha).2.2
  have eb := ((read_iff B hh k i f b t).mp hb).2.2
  exact Option.some.inj (ea.symm.trans eb)

theorem covered_iff (run : Replay.RealLog q hh k t) :
    (list B hh k i f).covered hh k i t ↔
      Screen.Accept k i.val t ∧ (f t).value = true ∧ ∃ a, Covers (B a) hh k i t := by
  constructor
  · rintro ⟨a,yes,safe⟩
    obtain ⟨hit,test,_⟩ := (read_iff B hh k i f a t).mp yes
    exact ⟨hit,test,a,safe⟩
  rintro ⟨hit,test,witness⟩
  have has := (find_iff hh k i t B run hit).mpr witness
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp has
  exact ⟨a,(read_iff B hh k i f a t).mpr ⟨hit,test,eq⟩,found hh k i t B run hit eq⟩

def markFee (q : Nat) := scanBound (q+1) 4 + scanBound (q+1) 4 + 1

theorem mark_steps (len : t.log.length ≤ q+1) : (Grow.marked i t).steps ≤ markFee q := by
  unfold Grow.marked Tick.both markFee
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add <;> exact Cost.someOf_steps len (fun _ _ ↦ le_rfl)

def readFee (m q h L p : Nat) :=
  Cost.checkBound (q+1) (q+1) + markFee q + p + findFee m q h L + 9

def checks : Checks (list B hh k i f) := fun a ↦ ⟨read B hh k i f a,fun _ ↦ rfl⟩

theorem read_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1))
    (fast : (f t).steps ≤ p) : (read B hh k i f a t).steps ≤ readFee m q h L p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Cost.check_steps len views) (mark_steps i t len)) fast)
      (find_steps hh k i t B len views)) 9

theorem read_poly {m q h L p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pp : PolyBound p) :
    PolyBound (fun z ↦ readFee (m z) (q z) (h z) (L z) (p z)) :=
  let n := pq.add (PolyBound.const 1)
  let mark := scan_poly n (PolyBound.const 4)
  let check := (Cost.check_poly n n).add ((mark.add mark).add (PolyBound.const 1))
  ((check.add pp).add (find_poly pm pq ph pl)).add (PolyBound.const 9)

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
