module

public import Proofs.BeeKEM.Security.GeneralGateFlow
public import Proofs.BeeKEM.Security.LayerShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Gate

variable {U : Type} {P : Suite} (check : Nat → P.PK → Bool)

def peers (m : Patch P) : List P.PK := m.layers.flatMap fun v ↦ v.boxes.map Prod.fst

theorem pass_iff (op : Nat) (m : Patch P) :
    Pass check op m ↔ ∀ p ∈ peers m, check op p = true := by
  constructor
  · intro ok p hp
    obtain ⟨v, mem, used⟩ := List.mem_flatMap.mp hp
    exact ok v mem p used
  · exact fun ok v mem p used ↦ ok p (List.mem_flatMap.mpr ⟨v, mem, used⟩)

theorem pass_congr (op : Nat) {m b : Patch P} (same : peers m = peers b) :
    Pass check op m ↔ Pass check op b := by
  rw [pass_iff, pass_iff, same]

theorem pass_of_subset (op : Nat) {m b : Patch P} (sub : ∀ p ∈ peers m, p ∈ peers b)
    (ok : Pass check op b) : Pass check op m :=
  (pass_iff check op m).mpr fun p mem ↦ (pass_iff check op b).mp ok p (sub p mem)

variable [DecidableEq U]

theorem pass_plan_iff (op : Nat) {t : Tree U P} (ht : t.Perfect)
    (K : Keys P) (u : U) (τ : Tape P) :
    Pass check op (t.plan K u τ).path ↔
      ∀ j < t.depth, ∀ p ∈ layerPeers t u τ j, check op p = true := by
  constructor
  · intro ok j lt p mem
    have atLayer := plan_layer ht K u τ lt
    have inside := List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨j, atLayer⟩)
    exact ok _ inside p (by simpa [Version.wrap, Function.comp_def] using mem)
  · intro ok v mem p used
    obtain ⟨j, index⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr mem)
    have lt := (List.getElem?_eq_some_iff.mp index).choose
    rw [List.length_reverse, Tree.plan_length ht] at lt
    obtain rfl := Option.some.inj (index.symm.trans (plan_layer ht K u τ lt))
    exact ok j lt p (by simpa [Version.wrap, Function.comp_def] using used)

theorem passed_iff (y : Sample U P) :
    Passed check y ↔ ∀ i ∈ y.seen, ∀ u τ, y.ops i = .update u τ →
      let t := y.net.materialize (y.net.dag.past i)
      ∀ j < t.depth, ∀ p ∈ layerPeers t u τ j, check i p = true := by
  constructor
  · intro ok i hi u τ up
    apply (pass_plan_iff check i (materialize_fits _ _).perfect y.keys u τ).mp
    exact ok i hi u _ _ (by rw [(y.honest i hi).2, up, Action.send])
  · intro ok i hi u m ds sent
    rw [(y.honest i hi).2] at sent
    cases eq : y.ops i with
    | update a τ =>
      rw [eq, Action.send] at sent
      obtain ⟨rfl, rfl, rfl⟩ := Message.update.inj sent
      exact (pass_plan_iff check i (materialize_fits _ _).perfect y.keys a τ).mpr (ok i hi a τ eq)
    | _ => rw [eq] at sent; contradiction

end Proofs.BeeKEM.Security.Live.Gate
