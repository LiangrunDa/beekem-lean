module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsLatest
public import Proofs.BeeKEM.Security.LivePrefixSafe
public import Proofs.BeeKEM.Security.PhaseCostCap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Only

open List
open IdealSecret SingleChallenge Wide
open Phase (cap pred_cap accept_cap)

variable {P : Suite} {Ω R : Type} {m q n : Nat}

def test (m d : Nat) : Probe (User m) := fun g qs ↦ Cost.check g d qs

def policy (m d : Nat) {R : Type} : Live.Monitor.Policy (User m) R (State (User m)) :=
  protect (test m d)

def player (d : Nat) (A : Wide.Player P n m) : Wide.Player P n m :=
  (policy m d).apply false A

theorem within (R : Type) (m d l : Nat) :
    (policy m d (R := R)).Within l (protectCharge l (Cost.checkBound l l)) :=
  protect_pred R d l

theorem latest_cap (k : Nat) {qs : List (Query (User m))} (len : qs.length ≤ q) :
    latest (cap q k) qs = latest k qs := by
  have left := latest_pre (cap q k) qs
  have right := latest_pre k qs
  exact (latest_top left ((pred_cap _ k (left.length_le.trans len)).mpr (latest_safe _ _))).eq_of_length_le
    (latest_top right ((pred_cap _ k (right.length_le.trans len)).mp (latest_safe _ _))).length_le

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (d : Nat)

theorem kept (front : List (Query (User m))) :
    front <+: ((D.derived f).game.run (player d A) k w ω).log ↔
      front <+: ((D.derived f).game.run A k w ω).log ∧ BeePred (replay front) d front := by
  refine (protect_kept D f k ω w A (test m d) false front).trans ?_
  refine and_congr_right fun sub ↦ ⟨?_,?_⟩
  · intro ok
    by_cases e : front = []
    · subst front
      exact fun _ _ _ hit ↦ (List.not_mem_nil hit).elim
    exact (Cost.check_iff ..).mp (ok front (prefix_refl _) e)
  exact fun valid s pre _ ↦ (Cost.check_iff ..).mpr ((stable_between D f k ω w A pre sub).safe valid)

theorem log :
    ((D.derived f).game.run (player d A) k w ω).log =
      latest d ((D.derived f).game.run A k w ω).log := by
  have sub := (kept D f k ω w A d _).mp (prefix_refl _)
  exact (latest_top sub.1 sub.2).eq_of_length_le
    ((kept D f k ω w A d _).mpr ⟨latest_pre _ _,latest_safe _ _⟩).length_le

theorem unchanged :
    let t := (D.derived f).game.run A k w ω
    (D.derived f).game.run (player d A) k w ω = t ↔ BeePred t.dag d t.log := by
  intro t
  have dag : t.dag = replay t.log := replay_derived D k ω w A f
  rw [dag]
  constructor
  · intro same
    exact ((kept D f k ω w A d t.log).mp (by rw [same])).2
  intro safe
  apply (protect_iff D f k ω w A (test m d) false).mpr
  exact fun s sub _ ↦ (Cost.check_iff ..).mpr
    ((stable_between D f k ω w A sub (prefix_refl _)).safe safe)

theorem accept :
    Game.Accept d true ((D.derived f).game.run (player d A) k w ω) ↔
      Game.Accept d true ((D.derived f).game.run A k w ω) := by
  constructor
  · intro win
    have out : Monitor.Outcome ((D.derived f).game.run A k w ω)
        (fun b ↦ (D.derived f).game.run ((policy m d).apply b A) k w ω) :=
      (policy m d).outcome (D.derived f).game k ω w 0 _ _ _
    rcases out with same | ⟨_,_,_,eq⟩
    · exact (same false) ▸ win
    change Game.Accept d true ((D.derived f).game.run ((policy m d).apply false A) k w ω) at win
    dsimp only at eq
    rw [eq] at win
    exact (Bool.false_ne_true win.2).elim
  intro win
  rwa [(unchanged D f k ω w A d).mpr win.1]

theorem run :
    let t := (D.derived f).game.run A k w ω
    let v := (D.derived f).game.run (player d A) k w ω
    v.log = latest d t.log ∧ v.dag = replay v.log ∧
      (Game.Accept d true v ↔ Game.Accept d true t) :=
  ⟨log D f k ω w A d,replay_derived D k ω w _ f,accept D f k ω w A d⟩

theorem capped (lim : Game.QueryBound A (q+1)) :
    let t := (D.derived f).game.run A k w ω
    let v := (D.derived f).game.run (player (cap (q+1) k) A) k w ω
    v.log = latest k t.log ∧ v.dag = replay v.log ∧
      (Game.Accept k true v ↔ Game.Accept k true t) := by
  intro t v
  have len : t.log.length ≤ q+1 := lim.length _ _ _ _
  obtain ⟨eq,dag,hit⟩ := run D f k ω w A (cap (q+1) k)
  have sub : v.log <+: t.log := applied_prefix _ _ _ _ _ _ _
  exact ⟨eq.trans (latest_cap k len),dag,(accept_cap k true (sub.length_le.trans len)).trans
    (hit.trans (accept_cap k true len).symm)⟩

end Observe.Windows.Only

end Proofs.BeeKEM.Security.Live.Agreement
