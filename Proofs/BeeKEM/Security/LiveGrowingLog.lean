module

public import Proofs.BeeKEM.Security.LiveGrowingFinal
public import Proofs.BeeKEM.Security.GeneralCutLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

variable {U : Type} {P : Suite} {a b x : U} {xs : List U} {v sa sb : View}
    {i j e r k : Nat}

def Early (a : U) (e : Nat) : Query U → Prop
  | .add _ u d => u ≠ a ∧ d < e
  | .update u _ => u = a
  | .challenge .. | .compromise .. => False
  | _ => True

def Entries (a b : U) (e : Nat) (sa sb : View) : Query U → Prop
  | .add _ u d => u ≠ a ∧ d < e
  | .update u d => u = a ∨ e ≤ d
  | .challenge _ _ d => d = e ∨ d = e+1
  | .compromise u s => (u = a ∧ s = sa) ∨ (u = b ∧ s = sb)
  | _ => True

theorem early (good : (a :: b :: xs).Nodup) :
    ∀ q ∈ setupLog a b xs, Early a (xs.length+4) q := by
  induction xs with
  | nil =>
    have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    simp [setupLog, beginLog, sentLog, addedLog, deliveries, Early, ne]
  | cons x xs ih =>
    have previous : (a :: b :: xs).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨⟨good.1.1, good.1.2.2⟩, good.2.1.2, good.2.2.2⟩
    have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    intro q hq
    rw [setupLog, List.mem_append] at hq
    rcases hq with old | new
    · have ok := ih previous q old
      cases q <;> simp only [Early, List.length_cons] at ok ⊢ <;> first | exact ok | exact ⟨ok.1, Nat.lt_succ_of_lt ok.2⟩
    · rcases List.mem_cons.mp new with rfl | sent
      · exact ⟨ne, by simp⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
        trivial

theorem first_entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ firstLog a b xs) : Entries a b (xs.length+4) sa sb q := by
  simp only [firstLog, List.mem_append] at mem
  rcases mem with (prefixMem | pairMem) | sent
  · have ok := early good q prefixMem
    cases q <;> simp only [Early, Entries] at ok ⊢ <;> first | exact ok | exact .inl ok
  · simp only [pairLog, receipt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at pairMem
    rcases pairMem with (rfl | rfl) | (rfl | rfl) <;> simp [Entries]
  · rcases List.mem_append.mp sent with left | right
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
      trivial

theorem entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ log a b xs r sa sb) : Entries a b (xs.length+4) sa sb q := by
  simp only [log, List.mem_append] at mem
  rcases mem with ((before | left) | right) | comp
  · exact first_entries good before
  · obtain ⟨_, _, rfl⟩ := turns_only _ _ _ left
    exact .inl rfl
  · obtain ⟨_, le, rfl⟩ := turns_only _ _ _ right
    exact .inr (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at comp
    rcases comp with rfl | rfl <;> simp [Entries]

theorem enroll (good : (a :: b :: xs).Nodup) :
    Archive.EnrollOrder (log a b xs r sa sb) := by
  intro u x i j add update _
  obtain ⟨ne, lt⟩ := entries good add
  exact lt.trans_le ((entries good update).resolve_left ne)

theorem aTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update a (xs.length+6+j) ∈ log a b xs r sa sb :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (turns_mem _ _ lt)))

theorem bTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update b (xs.length+6+r+j) ∈ log a b xs r sa sb :=
  List.mem_append_left _ (List.mem_append_right _ (turns_mem _ _ lt))

theorem challengeA (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge a (xs.length+5) (xs.length+4) ∈ log a b xs r sa sb := by
  simp [log, firstLog, pairLog, receipt]

theorem challengeB (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge b 1 (xs.length+5) ∈ log a b xs r sa sb := by
  simp [log, firstLog, pairLog, receipt]

theorem compromised (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.compromise a sa ∈ log a b xs r sa sb ∧
    Query.compromise b sb ∈ log a b xs r sa sb := by simp [log]

variable [DecidableEq U] (I : Public.Inputs U P) (r : Nat) {g : Public.Group U P}
    (h : Joined a b xs v (xs.length+4) g)

local notation "d" => finish I a b g r
local notation "qs" => log a b xs r (Public.Group.inbox d a) (Public.Group.inbox d b)

include h

theorem received : Archive.AllReceived qs := by
  intro u c i target _ x s compromise
  have mem : i ∈ g.seen := (entries h.distinct target).elim
    (fun e ↦ e.symm ▸ h.firstMem) (fun e ↦ e.symm ▸ h.secondMem)
  rcases entries h.distinct compromise with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rw [(finish.aWindow I r h).view]
    exact Finset.mem_union_left _ mem
  · rw [(finish.bWindow I r h).view]
    exact Finset.mem_union_left _ mem

theorem cut {u : U} {c i : Nat} (target : Query.challenge u c i ∈ qs) (pos : 0 < i) :
    Archive.CutLog qs i :=
  .of_order (received I r h) (enroll h.distinct) target pos

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred (d).net.dag k qs := by
  intro u c i target x s compromise o recent
  have mem : i ∈ g.seen := (entries h.distinct target).elim
    (fun e ↦ e.symm ▸ h.firstMem) (fun e ↦ e.symm ▸ h.secondMem)
  left
  rcases entries h.distinct compromise with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (finish.aWindow I r h).forward (fun _ ↦ aTurns _ _ _) pos le mem recent
  · exact (finish.bWindow I r h).forward (fun _ ↦ bTurns _ _ _) pos le mem recent

end Proofs.BeeKEM.Security.Live.Growing
