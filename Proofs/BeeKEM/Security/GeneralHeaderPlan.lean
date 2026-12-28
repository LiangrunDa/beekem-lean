module

public import Proofs.BeeKEM.Security.GeneralHeaderBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Header

variable {U L : Type} [DecidableEq L] {P : Suite} {t : Tree U P}
  (f : P.PK → L) {τ : Tape P} {σ : Tape (labels L)}

theorem perfect (ok : t.Perfect) : (tree f t).Perfect := by
  induction t with
  | node a b w ia ib =>
    rw [tree, Tree.Perfect, depth, depth]
    exact ⟨ia ok.1, ib ok.2.1, ok.2.2⟩
  | _ => trivial

theorem targets (d : P.PK) (ps : List P.PK) :
    (Version.targets d ps).map f = Version.targets (P := labels L) (f d) (ps.map f) := by
  cases ps <;> rfl

theorem wrap (a b : P.PK) (sa sb : P.SK) (ps : List P.PK) (coins : P.PK → P.Coins) :
    version f (Version.wrap a sa b sb ps coins) =
      Version.wrap (P := labels L) (f a) () (f b) () (ps.map f) (fun _ ↦ ()) := by
  simp only [version, Version.wrap, List.map_map]
  rfl

variable [DecidableEq U]

theorem peers (u : U) {j : Nat} (dummy : f (τ.dummy (j+1)) = σ.dummy (j+1)) :
    (layerPeers t u τ j).map f = layerPeers (tree f t) u σ j := by
  rw [layerPeers, layerPeers, sibling, resolve, targets, dummy]

theorem path (ok : t.Perfect) (K : Keys P) (u : U)
    (actual : ∀ l ≤ t.depth, f (τ.key l) = σ.key l)
    (extra : ∀ j < t.depth, f (τ.dummy (j+1)) = σ.dummy (j+1)) :
    patch f (t.plan K u τ).path = ((tree f t).plan (keys L) u σ).path := by
  have ht := perfect f ok
  suffices layers : (t.plan K u τ).path.layers.map (version f) =
      ((tree f t).plan (keys L) u σ).path.layers by
    rw [patch, Tree.plan_personal, layers, actual 0 (Nat.zero_le _),
      ← Tree.plan_personal (t := tree f t) (K := keys L) u]
  apply List.reverse_injective
  rw [← List.map_reverse]
  apply List.ext_getElem?
  intro j
  by_cases lt : j < t.depth
  · have lt' : j < (tree f t).depth := by rwa [depth]
    rw [List.getElem?_map, plan_layer ok K u τ lt, plan_layer ht (keys L) u σ lt',
      Option.map_some, wrap, actual j lt.le, actual (j+1) lt, peers f u (extra _ lt)]
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simpa only [List.length_reverse, Tree.plan_length ht, depth] using le_of_not_gt lt
    · simpa only [List.length_map, List.length_reverse, Tree.plan_length ok] using le_of_not_gt lt

theorem update (ok : t.Perfect) (K : Keys P) (u : U)
    (actual : ∀ l ≤ t.depth, f (τ.key l) = σ.key l)
    (extra : ∀ j < t.depth, f (τ.dummy (j+1)) = σ.dummy (j+1)) :
    message f ((Action.update u τ).send K t) =
      (Action.update u σ).send (keys L) (tree f t) := by
  rw [Action.send, Action.send, message, path f ok K u actual extra, direct]

end Proofs.BeeKEM.Security.Live.Header
