module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverReplies
public import Proofs.BeeKEM.Security.LiveSparseFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Four

open IdealSecret SingleChallenge Wide

variable {P : Suite} {m n q h r k : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {g d : Public.Group (User m) P}
    {v : BeeKEM.Sample (User m) P}

def mark (a : User m) (i : Wide.Slot q) : Select.Mask m q where
  initial u := decide (u ≠ a)
  row j := decide (j.val = 2 ∨ j = i)

theorem active (a : User m) (i : Wide.Slot q) : (mark a i).row i = true := by
  simp [mark]

def scheme (a : User m) (q : Nat) := Select.Plan.single (q := q) (mark a) (active a)

theorem shrink (late : 2 ≤ i.val) {j : Wide.Slot q} (picked : (mark a i).row j = true) :
    (choose a i).row j = true := by
  rw [selected a i j late]
  simp only [mark, decide_eq_true_eq, Fin.ext_iff] at picked
  omega

def table (a : User m) (l q : Nat) (enough : l+5 ≤ q+1) :
    Select.Sparse (scheme a q) 2 2 (l+5) where
  targets := candidates l q enough
  rows s _ j := if j.val = 0 then ⟨2, by omega⟩ else (candidates l q enough).index s
  ordered s _ := by
    intro i j lt
    have left : i.val = 0 := by omega
    have right : j.val ≠ 0 := by omega
    simp only [ite_eq_left left, ite_eq_right right]
    change 2 < l+3+s.val
    omega
  covers s _ j yes := by
    have keys : j.val = 2 ∨ j = (candidates l q enough).index s := of_decide_eq_true yes
    rcases keys with first | rfl
    · exact ⟨0, Fin.ext first.symm⟩
    · exact ⟨1, rfl⟩

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "z" => Growing.finish (Data.publicInputs D x) a b d r
local notation "hist" => log a b xs r (Public.Group.inbox z a) (Public.Group.inbox z b)

theorem two_rows (trace : Timeline D x r a b xs g d) (net : v.net = (z).net)
    (within : Origin.Allocated hh x v)
    (logged : ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → Query.update a op ∈ hist)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    (mark a i).Registered hh x v := by
  intro op mem u τ up picked t j lt p hp
  have late : 2 ≤ i.val := by omega
  obtain ⟨pos, lim⟩ := within.bound op mem
  have old := shrink late picked
  simp only [mark, decide_eq_true_eq, Fin.ext_iff, Repeated.slot_val lim] at picked
  rcases picked with healing | current
  · rcases registered hh K e x trace net within logged which op mem u τ up old j lt p hp with
      init | dummy | ⟨e', l, start, earlier, chosen, _⟩
    · exact .inl init
    · exact .inr (.inl dummy)
    · have lo := ((selected _ _ _ late).mp chosen).1
      rw [Repeated.slot_val (earlier.le.trans lim)] at lo
      omega
  · have both : op = xs.length+4 ∨ op = xs.length+5 := by omega
    have lev : Levels (Source D x a) t := by
      unfold t
      rw [net]
      exact trace.shared both
    rcases lev.peers (materialize_fits _ _).perfect lt hp with
        dummy | ⟨l, le, init | source⟩
    · exact .inr (.inl dummy)
    · obtain ⟨u, ne, eq⟩ := init
      exact .inl ⟨u, decide_eq_true ne, eq⟩
    · have earlier : 3 < op := by omega
      have chosen : (mark a i).row (Repeated.slot q 3) = true := by
        simp [mark, Repeated.slot_val (earlier.le.trans lim)]
      exact .inr (.inr ⟨3, l, by decide, earlier, chosen,
        le.trans_lt (lt.trans (within.row op mem u τ up).1), source⟩)

variable (f : Transform (Draw P m q h) n) (k r : Nat)
    (guess : Live.Wave.Round.Judge (User m) P n) (good : (a :: b :: xs).Nodup)
    (room : Nat.clog 2 (q+2) < h) (limit : cost xs.length r + 1 ≤ q)

include good in
theorem covered (enough : xs.length+5 ≤ q+1) :
    (table a xs.length q enough).targets.Covers (player a b xs r guess) k := by
  intro I read policy u c i hit
  obtain ⟨_, _, _, tr⟩ := run I k r good
  rw [player, log_any I k read policy (splice I k r tr)] at hit
  rcases challenge good hit with first | second
  · refine ⟨0, Fin.ext ?_⟩
    change xs.length+3+0 = i.val
    omega
  · refine ⟨1, Fin.ext ?_⟩
    change xs.length+3+1 = i.val
    omega

include good room limit

theorem ready :
    Select.Ready (scheme a q) hh K e f (player a b xs r guess) k x := by
  let B := player a b xs r guess
  have queries : Game.QueryBound B (q+1) :=
    (bound _ _ _ _ _).mono (Nat.succ_le_succ limit)
  refine Select.ready_single hh K e f B k x (mark a) (active a) queries room ?_
  intro i y score
  let w := fun _ : Nat ↦ false
  let tr := ((D).derived f).game.run B k w (x,y)
  let v := (D).derivedFinal f B k w (x,y)
  obtain ⟨g, d, history, run⟩ := timeline D x k r good
  let endGroup := Growing.finish ((D).publicInputs x) a b d r
  have record : tr.log = log a b xs r (endGroup.inbox a) (endGroup.inbox b) :=
    congrArg Transcript.log (run.derived y w D f x guess)
  obtain ⟨u, c, hit⟩ := score.2.1
  change Query.challenge u c (i.val+1) ∈ tr.log at hit
  rw [record] at hit
  have logged (op : Nat) (mem : op ∈ v.seen) (sender : User m) (τ : Tape P)
      (update : v.ops op = .update sender τ) :
      Query.update sender op ∈ log a b xs r (endGroup.inbox a) (endGroup.inbox b) := by
    rw [← record]
    exact sent D f B k w (x,y) mem update
  have which := challenge good hit
  refine ⟨two_rows hh K e x history (final k D f (x,y) w _ guess run).1
    (Select.allocated_derived hh K e f k x y w B queries room) logged which, ?_⟩
  change (mark a i).Safe tr.dag tr.log k (i.val+1)
  rw [record]
  have ok := mask_safe (g := tr.dag) (k := k) good (received _ _ history.synced) hit
  exact ⟨ok.1, fun j yes ↦ ok.2 j (shrink (by omega) yes)⟩

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Four
