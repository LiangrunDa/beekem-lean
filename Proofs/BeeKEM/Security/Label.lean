module

public import Proofs.BeeKEM.Security.PrefixLog

@[expose] public section

namespace Proofs.BeeKEM.Security.UpdateGuess

open IdealSecret SingleChallenge MeasureTheory

variable {U Ω S R K : Type} {n i j : Nat}

def label (i : Nat) (t : Transcript U) : Option Nat :=
  let ids := Game.updateIds (history i t.log)
  match target i t with
  | some (.challenge _ _ e) => if e ∈ ids then some (ids.idxOf e) else none
  | _ => none

theorem labeled {t : Transcript U} {u : U} {ctr e : Nat}
    (hit : target i t = some (.challenge u ctr e))
    (prior : IsUpdate (history i t.log) e) :
    let ids := Game.updateIds (history i t.log)
    ∃ j < (Game.updateIds t.log).length, label i t = some j ∧
      ids[j]? = some e ∧ (Game.updateIds t.log)[j]? = some e := by
  let ids := Game.updateIds (history i t.log)
  obtain ⟨x, mem⟩ := prior
  have old : e ∈ ids := List.mem_filterMap.mpr ⟨.update x e, mem, rfl⟩
  have pre : ids.IsPrefix (Game.updateIds t.log) := (history_prefix i t.log).filterMap _
  refine ⟨ids.idxOf e, (List.idxOf_lt_length_of_mem old).trans_le pre.length_le,
    ?_, List.getElem?_idxOf old, ?_⟩
  · simp only [label, hit, show e ∈ Game.updateIds (history i t.log) from old, ite_true]
    rfl
  · rw [pre.idxOf_eq_of_mem old]
    exact List.getElem?_idxOf (pre.subset old)

variable (D : Source U Ω S R K) (A : Game.Player U R) (k : Nat)

theorem label_prefix (i : Nat) {x y : Coins Ω K} {w v : Nat → Bool}
    (past : Before i x y) (same : ∀ j < i, w j = v j) :
    label i (D.game.run A k w x) = label i (D.game.run A k v y) := by
  obtain ⟨pre, hit⟩ := history_past D A k i past same
  simp only [label, pre, hit]

theorem label_independent (c i : Nat) (b d : Bool) (x : Coins Ω K) :
    label i (D.run A c k i b x).trace = label i (D.run A c k i d x).trace := by
  rw [D.run_eq, D.run_eq]
  exact label_prefix D A k i ⟨rfl, fun _ _ ↦ rfl⟩ (fun _ lt ↦ by simp [world, lt])

section Secret

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem label_uniform (μ : Measure Ω) (Q : Source U Ω S R (Bits n)) (w : Nat → Bool)
    (i j : Nat) (z : Bits n) :
    let E := {x | label i (Q.game.run A k w x) = some j}
    law μ (uniform n) (E ∩ {x | x.2 i = z}) = law μ (uniform n) E * (1 / 2 ^ n) := by
  have p : Past i {x | label i (Q.game.run A k w x) = some j} := by
    intro x y past
    simp only [Set.mem_ofPred_eq, label_prefix Q A k i past (fun _ _ ↦ rfl : ∀ a < i, w a = w a)]
  exact past_singleton μ p.measurableSet p z

end Secret

def Observe (k i j : Nat) (t : Transcript U) : Prop := Game.Accept k true t ∧ label i t = some j

def event (c k i j : Nat) (b : Bool) : Set (Coins Ω K) :=
  {ω | Observe k i j (D.run A c k i b ω).trace}

theorem event_eq (c i j : Nat) (b : Bool) :
    event D A c k i j b = {ω | Observe k i j (D.game.run A k (world c i b) ω)} := by
  ext x
  simp only [event, Set.mem_ofPred_eq, D.run_eq]

end Proofs.BeeKEM.Security.UpdateGuess
