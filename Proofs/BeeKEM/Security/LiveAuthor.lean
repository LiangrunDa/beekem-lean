module

public import Proofs.BeeKEM.Security.LivePublicRoot
public import Proofs.BeeKEM.Security.PositionInput

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω T : Type} {P : Suite} {n q i : Nat}

theorem Public.Program.locate_prefix (tree : Public.Program U P n T)
    (out : ∀ p : Public.Root U P, p.op - 1 ≠ i → Bits n) {t v : Nat → Bits n}
    (same : ∀ j < i, t j = v j) :
    tree.locate i out t = tree.locate i out v := by
  induction tree with
  | stop => rfl
  | reveal p _ ih =>
    rw [locate, locate]
    split
    · rfl
    · exact ih _
  | ask p _ _ ih =>
    rw [locate, locate]
    split
    · rfl
    · split
      · rename_i lt
        rw [same _ lt]
        exact ih _
      · exact ih _

namespace Data

variable [DecidableEq U] (D : Data U Ω P n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)

def targetAuthor (i : Nat) (x : Ω) (t : Nat → Bits n) : Option U :=
  (D.targetRoot x k A i t).map Public.Root.author

theorem targetAuthor_prefix (x : Ω) {t v : Nat → Bits n} (same : ∀ j < i, t j = v j) :
    D.targetAuthor A k i x t = D.targetAuthor A k i x v := by
  unfold targetAuthor targetRoot
  rw [Public.Program.locate_prefix _ _ same]

theorem targetAuthor_none (i : Nat) (x : Ω) (t : Nat → Bits n) :
    D.targetAuthor A k i x t = none ↔ (D.controller.tree A k x).probe i t = none := by
  have ht := D.target_value x k A i t
  apply Iff.trans _ (show (D.controller.tree A k x).value i t = none ↔ _ from
    Option.map_eq_none_iff)
  rw [ht]
  simp [targetAuthor]

theorem targetAuthor_spec {x : Ω} {t : Nat → Bits n} {u : U}
    (h : D.targetAuthor A k i x t = some u) :
    ∃ p, D.targetRoot x k A i t = some p ∧ p.author = u ∧ p.op = i+1 ∧ D.Hit x p := by
  obtain ⟨p, hp, au⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨op, hit, _⟩ := D.target_spec x k A i t hp
  exact ⟨p, hp, au, op, hit⟩

theorem targetAuthor_pad {i q : Nat} (hi : i ≤ q) (x : Ω)
    (t : Position.Prefix (Bits n) q) (pad z : Bits n) :
    D.targetAuthor A k i x (Position.extend t pad) =
      D.targetAuthor A k i x (Position.extend t z) := by
  apply D.targetAuthor_prefix
  intro j hj
  simp [Position.extend, hj.trans_le hi]

def authorSelect (u : U) (pad : Bits n) (x : Position.Input Ω (Bits n) q) :
    Position.Choice (Bits n) (Transcript U) :=
  if D.targetAuthor A k x.1 x.2.1 (Position.extend x.2.2 pad) = some u then
    Position.select (D.controller.tree A k) Public.visible pad x
  else none

theorem authorSelect_pad (u : U) (x : Position.Input Ω (Bits n) q) (pad z : Bits n) :
    D.authorSelect A k u pad x = D.authorSelect A k u z x := by
  by_cases h : x.1 < q
  · unfold authorSelect
    rw [D.targetAuthor_pad A k h.le _ _ pad z, Position.pad_eq _ _ _ pad z]
  · simp [authorSelect, Position.select, h]

def authorEvent (i : Nat) (u : U) (b : Bool) : Set (Coins Ω (Bits n)) :=
  {x | D.targetAuthor A k i x.1 x.2 = some u ∧
    x ∈ Position.event (D.controller.tree A k) (Game.Accept k true) i b}

def authorSingle (q i : Nat) (u : U) (b : Bool) :
    Set ((Ω × Position.Prefix (Bits n) q) × Bits n) :=
  {x | D.targetAuthor A k i x.1.1 (Position.extend x.1.2 x.2) = some u ∧
    x ∈ Position.single (D.controller.tree A k) (Game.Accept k true) q i b}

theorem authorEvent_past (i : Nat) (u : U) (b : Bool) :
    Past (i+1) (D.authorEvent A k i u b) := by
  intro x y eq
  have same := D.targetAuthor_prefix A k x.1 (i := i) (t := x.2) (v := y.2)
    fun j hj ↦ eq.2 j (by omega)
  exact and_congr (by rw [same, eq.1]) (Position.event_past _ _ i b x y eq)

theorem authorSingle_iff (u : U) (pad : Bits n) (x : Position.Input Ω (Bits n) q)
    (lt : x.1 < q) (z : Bits n) (b : Bool) {F : Transcript U → Prop}
    (correct : ∀ t, F (Public.visible t) ↔ Game.Accept k true t) :
    (x.2, z) ∈ D.authorSingle A k q x.1 u b ↔
      Position.observe F b z (D.authorSelect A k u pad x) := by
  have yes := Position.trial_iff (D.controller.tree A k) correct pad b x z
  change x.1 < q ∧ (x.2, z) ∈ Position.single _ _ q x.1 b ↔ _ at yes
  rw [and_iff_right lt] at yes
  simp only [authorSingle, Set.mem_ofPred_eq, authorSelect]
  rw [D.targetAuthor_pad A k lt.le _ _ z pad, yes]
  split
  · exact and_iff_right ‹_›
  · rename_i ne
    simp only [ne, false_and, Position.observe]

theorem authorEvent_unique {b : Bool} {x : Coins Ω (Bits n)}
    (h : x ∈ Position.event (D.controller.tree A k) (Game.Accept k true) i b) :
    ∃! u, x ∈ D.authorEvent A k i u b := by
  cases author : D.targetAuthor A k i x.1 x.2 with
  | none =>
    have miss := (D.targetAuthor_none A k i x.1 x.2).mp author
    simp [Position.event, miss, Position.observe] at h
  | some u =>
    exact ⟨u, ⟨author, h⟩, fun _ got ↦ Option.some.inj (got.1.symm.trans author)⟩

theorem authorSingle_unique {b : Bool} {x : (Ω × Position.Prefix (Bits n) q) × Bits n}
    (h : x ∈ Position.single (D.controller.tree A k) (Game.Accept k true) q i b) :
    ∃! u, x ∈ D.authorSingle A k q i u b := by
  cases author : D.targetAuthor A k i x.1.1 (Position.extend x.1.2 x.2) with
  | none =>
    have miss := (D.targetAuthor_none A k i x.1.1 _).mp author
    simp [Position.single, miss, Position.observe] at h
  | some u =>
    exact ⟨u, ⟨author, h⟩, fun _ got ↦ Option.some.inj (got.1.symm.trans author)⟩

end Data
end Proofs.BeeKEM.Security.Live
