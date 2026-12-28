module

public import Proofs.BeeKEM.Security.SelectLevelsFoldListing
public import Proofs.BeeKEM.Security.SelectLevelsRegistrationEmpty
public import Proofs.BeeKEM.Security.SelectLevelsAuthorsRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Groups (originalRate repeats)
open Registration (active)

namespace Listing

variable {L : Nat} (G : Listing m q L) (hh : 0 < h) (k : Nat) (i : Slot q)

def Sound : Prop := ∀ r t, G.test r t = true → Screen.Accept k i.val t

def covered (t : Transcript (User m)) : Prop :=
  ∃ r, G.test r t = true ∧ Covers (G.mask r) hh k i t

theorem positive (ok : G.Sound k i) : G.Positive := fun r t hit ↦ (ok r t hit).1.2

variable (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

theorem event_iff (x : Draw P m q h) (inj : Function.Injective (table x))
    (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)
    (lim : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) (ok : G.Sound k i) :
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run B k w (x,y))
    G.event hh k i x t ↔ G.covered hh k i t := by
  intro D t
  apply exists_congr
  intro r
  let c := pick (G.mask r) hh t
  constructor
  · rintro ⟨hit,high,good⟩
    have valid := (Profile.admitted_iff_valid hh c.profile k K e f x y w B lim room
      (fun _ _ same ↦ congrArg _ (inj same))).mp good
    rw [← Evidence.byLog_eq inj] at valid
    have free := (TracePlan.valid_iff.mp valid).2
    rw [Code.leaves] at free
    exact ⟨hit,free,((pick_full hh).mp high).2⟩
  rintro ⟨hit,cover⟩
  exact retained_of_cover _ _ hh K e f k i inj y w B lim room hit (ok _ _ hit).2.2 cover

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem error (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (ok : G.Sound k i) (unique : G.Unique)
    (p : Transcript (User m) → Prop)
    (eq : ∀ t, Replay.RealLog q hh k t → (p t ↔ G.covered hh k i t)) :
    ENNReal.ofReal |diff (G.value hh k i K e f A S) - diff (originalRate hh K e f k A S (fun _ ↦ p))|
      ≤ active n (repeats S m q h) + active n (repeats S m q h) := by
  rw [G.value_eq hh k i K e f A S unique]
  by_cases zero : n = 0
  · rw [Replay.diff_empty hh K e f k A S _ zero,Replay.diff_empty hh K e f k A S _ zero]
    simp [active,zero]
  simp only [active,ite_eq_right zero]
  apply Replay.error_of_iff hh K e f k A S
  intro b v inj
  exact (eq _ (Replay.real_endpoint hh K e f k A limit room b v inj)).trans
    (G.event_iff hh k i K e f v.1 inj v.2 (fun _ ↦ b) (A (Derived.tags v.1)) (limit _) room ok).symm

end Listing

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
