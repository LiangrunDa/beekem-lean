module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

abbrev Word (m a : Nat) := List (Query (User m)) × (Fin (a+1) → View)

def word (a : Nat) (t : Transcript (User m)) : Word m a :=
  (untilOp a t.log, fun z ↦ t.dag.past z.val)

theorem word_eq (same : Joint a r t) : word a r = word a t :=
  Prod.ext same.log (funext fun z ↦ same.part.past _ (Nat.le_of_lt_succ z.isLt))

theorem joint_of_word (left : Replay.RealLog q hh k r) (right : Replay.RealLog q hh k t)
    (pos : 0 < a) (same : word a r = word a t) : Joint a r t := by
  have log : untilOp a r.log = untilOp a t.log := congrArg Prod.fst same
  have past : ∀ c ≤ a, r.dag.past c = t.dag.past c :=
    fun c le ↦ congrArg (fun w ↦ w.2 ⟨c,Nat.lt_succ_of_le le⟩) same
  have l := trim left pos
  have u := trim right pos
  refine ⟨⟨?_,l.bound,past,?_⟩,log⟩
  · rw [l.head,u.head,log]
  intro p hp
  rw [l.search p hp,u.search p hp,log]

theorem joint_iff (left : Replay.RealLog q hh k r) (right : Replay.RealLog q hh k t)
    (pos : 0 < a) : Joint a r t ↔ word a r = word a t :=
  ⟨word_eq,joint_of_word left right pos⟩

theorem shorter (a : Nat) (xs : List (Query (User m))) : untilOp a xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_refl _
  | cons y ys ih =>
    rw [untilOp]
    refine List.cons_prefix_cons.mpr ⟨rfl,?_⟩
    split
    · exact List.nil_prefix
    exact ih

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
