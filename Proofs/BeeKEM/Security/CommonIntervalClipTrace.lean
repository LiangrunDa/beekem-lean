module

public import Proofs.BeeKEM.Security.CommonIntervalClipActive
public import Proofs.BeeKEM.Security.LiveBroadcastCommonPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

open IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery
open Growing.RepeatedRecovery.Broadcast
open Growing.RepeatedRecovery.Broadcast.Adaptive

variable {P : Suite} {n m q h p more : Nat} {a b : User m}

def others (a : User m) : User m → Bool := fun b ↦ decide (b ≠ a)

def counter (P : Suite) (n m : Nat) : Auto.Observer P n m Nat where
  start _ := 0
  stop _ r := match r with | .add .. => true | _ => false
  step z r _ := match r with | .update .. => z+1 | _ => z

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)
    (a : User m) (lock : User m → Bool) (read : Choice (User m) P n)
    (tail : Live.Wave.Tail (User m) P n)

local notation "I" => D.publicInputs x
local notation "State" => Public.State (User m) P
local notation "Rs" => List (Request (User m))
local notation "Hs" => List (Live.Wave.Response (User m) P n)

def look (j : Nat) (s : State) (z : Nat) (rs : Rs) (hist : Hs) : Nat × Nat :=
  Auto.scan (others a) (counter P n m) z
    (Auto.follow D f x t w k j s (Broadcast.Adaptive.execute lock read tail rs hist)).1

local notation "visit" => look D f x t w k a lock read tail

theorem look_add (s : State) (j z : Nat) (rs : Rs) (hist : Hs) (b : User m) :
    visit j s z (.add a b :: rs) hist = (z,0) := rfl

theorem look_first (rs : Rs) (hist : Hs) :
    ∃ j hs, visit 0 (none,∅) 0 (.create a [] :: rs) hist =
      visit j (some (solo I a 0),∅) 0 rs hs := by
  unfold look
  simp only [Broadcast.Adaptive.execute, Broadcast.Adaptive.choose, Auto.follow, Auto.scan, Auto.barrier, counter,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, required, Nat.zero_max]
  exact ⟨_, _, rfl⟩

theorem look_step (l j : Nat) (rs : Rs) (hist : Hs) (room : l+1 ≤ q+1) :
    ∃ j' hs, let y := visit j' (some (solo I a (l+1)),∅) (l+1) rs hs
      visit j (some (solo I a l),∅) l (.update a :: rs) hist = (y.1, max (l+1) y.2) := by
  have ready := (solo_leader I a l).member
  have step : (actual D f x t w k j (some (solo I a l),∅) (.update a)).1 =
      (some (solo I a (l+1)),∅) :=
    (Growing.update I k ∅ ready).state
  have need : required q (some (solo I a l),∅) (.update a) = l+1 := by
    simp only [required, Option.elim_some, Option.isSome_iff_exists.mpr ready, ↓reduceIte,
      solo_rank, Repeated.slot_val room, Nat.add_sub_cancel]
  unfold look
  simp only [Broadcast.Adaptive.execute, Broadcast.Adaptive.choose, Auto.follow, Auto.scan, Auto.barrier, counter,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, step, need]
  exact ⟨_, _, rfl⟩

theorem look_leak (l j : Nat) (rs : Rs) (hist : Hs) (room : l ≤ q+1) :
    ∃ j' hs, let y := visit j' (some (solo I a l),∅) l rs hs
      visit j (some (solo I a l),∅) l (.compromise a :: rs) hist = (y.1, max l y.2) := by
  have need : required q (some (solo I a l),∅) (.compromise a) = l := by
    simp only [required, Option.elim_some, solo_rank, Nat.add_sub_cancel, min_eq_right room]
  unfold look
  simp only [Broadcast.Adaptive.execute, Broadcast.Adaptive.choose, Auto.follow, Auto.scan, Auto.barrier, counter, others,
    ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, need]
  exact ⟨_, _, rfl⟩

theorem look_warm (watch : Watch) (l : Nat) (rs : Rs) (hist : Hs) (room : l ≤ q+1) :
    ∃ j hs, let y := visit j (some (solo I a l),∅) l rs hs
      visit 0 (none,∅) 0 (warm a watch l ++ rs) hist = (y.1, max l y.2) := by
  induction l generalizing rs with
  | zero =>
    obtain ⟨j, hs, eq⟩ := look_first D f x t w k a lock read tail rs hist
    exact ⟨j, hs, by simpa only [warm, List.singleton_append, Nat.zero_max, Prod.mk.eta] using eq⟩
  | succ l ih =>
    rw [warm, List.append_assoc, List.append_assoc, List.singleton_append]
    obtain ⟨j, hs, eq⟩ := ih _ (Nat.le_of_succ_le room)
    obtain ⟨j', hs', next⟩ := look_step D f x t w k a lock read tail l j _ hs room
    rw [eq, next]
    cases seen : watch (l+1) with
    | false =>
      refine ⟨j', hs', ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ← max_assoc,
        max_eq_right (Nat.le_succ _)]
    | true =>
      obtain ⟨j'', hs'', extra⟩ := look_leak D f x t w k a lock read tail (l+1) j' rs hs' room
      refine ⟨j'', hs'', ?_⟩
      simp only [↓reduceIte, List.singleton_append, extra, ← max_assoc, max_self,
        max_eq_right (Nat.le_succ _)]

theorem observed (watch : Watch) (l : Nat) (rs : Rs) (hist : Hs) (b : User m) (room : l ≤ q+1) :
    visit 0 (none,∅) 0 (warm a watch l ++ .add a b :: rs) hist = (l,l) := by
  obtain ⟨j, hs, eq⟩ := look_warm D f x t w k a lock read tail watch l (.add a b :: rs) hist room
  rw [eq, look_add]
  simp

theorem starts (a b : User m) (p : Nat) (watch : Watch) (xs : List (User m)) :
    ∃ rs, setup a b p watch xs =
      warm a (Growing.RepeatedRecovery.observe p watch) (p+1) ++ .add a b :: rs := by
  induction xs with
  | nil =>
    simp only [setup, base, Growing.added, List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩
  | cons u us ih =>
    obtain ⟨_, eq⟩ := ih
    rw [setup, eq, List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩

theorem summary (A : Player P n m) (ok : CommonRound.Policy a p more A)
    (room : p+1 ≤ q+1) :
    Auto.summary (others a) (counter P n m) D f x k A = (p+1,p+1) := by
  obtain ⟨b, xs, watch, s, _, _, _, _, eq⟩ := ok (D.initial x)
  obtain ⟨_, shape⟩ := starts a b p watch xs
  unfold Auto.summary Auto.position Auto.run
  rw [eq]
  unfold Broadcast.Adaptive.Continuation.player Broadcast.Adaptive.initial
  dsimp only
  rw [shape, List.append_assoc, List.cons_append]
  exact observed D f x _ _ k a _ _ _ _ _ _ _ _ room

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
