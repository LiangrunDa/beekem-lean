module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFound
public import Proofs.BeeKEM.Security.LiveWave

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)

variable {s : GroupAt m P} {g : Public.Group (User m) P} {qs : List (Query (User m))}
    {z : Roster.Event (User m)} {u : User m} {d k a : Nat}

def Line (qs : List (Query (User m))) (d : Nat) (msg : Message (User m) P) : Prop :=
  ∀ y, ((∃ x, Query.add x y d ∈ qs) ↔ msg.Adds y) ∧
    (Query.update y d ∈ qs ↔ msg.Rotates y)

def Story (qs : List (Query (User m))) (s : GroupAt m P) : Prop :=
  ∀ g, s = some g → ∀ d ∈ g.seen, Line qs d (g.net.msg d)

def Only (qs : List (Query (User m))) (d : Nat) (z : Roster.Event (User m)) : Prop :=
  ∀ w, (d,w) ∈ Roster.events qs ↔ w = z

theorem Only.add {x y : User m} (one : Only qs d (.add x y)) (p : P.PK) :
    Line qs d (.add y p) := by
  intro t
  simp only [← Roster.add_log,← Roster.update_log,one _,Message.Adds,Message.Rotates]
  simp

theorem Only.remove {x y : User m} (one : Only qs d (.remove x y)) (ds : _) :
    Line qs d (P := P) (.remove y ds) := by
  intro t
  simp only [← Roster.add_log,← Roster.update_log,one _,Message.Adds,Message.Rotates]
  simp

theorem Only.update {x : User m} (one : Only qs d (.update x)) (p : Patch P) (ds : _) :
    Line qs d (.update x p ds) := by
  intro t
  simp only [← Roster.add_log,← Roster.update_log,one _,Message.Adds,Message.Rotates]
  simp [eq_comm]

theorem Story.issue (log : Story qs (some g)) (u : User m) (msg : Message (User m) P)
    (now : Line qs g.rank msg) : Story qs (g.issue u msg).state := by
  intro t ht j hg
  obtain rfl : g.publish u msg = t := Option.some.inj ht
  change Line qs j ((g.network u msg).msg j)
  rcases Finset.mem_insert.mp hg with rfl | old
  · simpa only [Public.Group.network,↓reduceIte] using now
  rw [(g.unchanged u msg).msg _ old]
  exact log _ rfl _ old

theorem Story.create (u : User m) (p : P.PK) :
    Story qs (some (Public.Group.create u p)) := by
  rintro g h j mem
  obtain rfl := Option.some.inj h
  exact (Finset.notMem_empty _ mem).elim

theorem Story.deliver (log : Story qs (some g)) (u : User m) (c : Nat) (y : User m) :
    Story qs (g.deliver u c y).state := by
  unfold Public.Group.deliver
  split
  · exact log
  split
  · split
    · intro t ht j mem
      obtain rfl := Option.some.inj ht
      exact log _ rfl _ mem
    exact log
  exact log

theorem Story.step (I : Public.Inputs (User m) P) (k : Nat)
    (s : Public.State (User m) P) (log : Story qs s.1) (r : Request (User m))
    (one : ∀ z, Roster.item (r.record (I.plain k s r)) = some (boundary s.1,z) →
      Only qs (boundary s.1) z) :
    Story qs (I.plain k s r).state.1 := by
  rcases s with ⟨s,used⟩
  cases r with
  | challenge | reveal | compromise => exact log
  | create x xs =>
    cases s with
    | some => cases xs <;> exact log
    | none =>
      cases xs with
      | cons => exact log
      | nil => exact create _ _
  | deliver u c y =>
    cases s with
    | some => exact deliver log u c y
    | none => exact log
  | add | remove | update =>
    cases s with
    | none => exact log
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,Roster.item] at one ⊢
      split <;> rename_i guard
      all_goals simp only [guard,↓reduceIte] at one
      all_goals first
        | exact log
        | exact issue log _ _ ((one _ rfl).add _)
        | exact issue log _ _ ((one _ rfl).remove _)
        | exact issue log _ _ ((one _ rfl).update _ _)

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
