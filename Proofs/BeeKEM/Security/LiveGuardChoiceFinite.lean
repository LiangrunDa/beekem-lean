module

public import Proofs.BeeKEM.Security.LiveGuardChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Series

variable {P : Suite} {n q : Nat} (K : Keys P) (e : P.SK ↪ Bits n)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat)
    (u : Bool) (i : Slot q) (r : Earlier i) (b : Bool)

def partSingle : Set ((Draw P q × Position.Prefix (Bits n) (i.val+1)) × Bits n) :=
  {ω | (∃ p, (generate q K e).targetRoot ω.1.1 k A i.val (Position.extend ω.1.2 ω.2) = some p ∧
      choose ω.1.1 u i r p = true) ∧
    ω ∈ Position.single ((generate q K e).controller.tree A k) (Game.Accept k true)
      (i.val+1) i.val b}

section Law

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem part_single_eq (μ : Measure (Draw P q)) [SFinite μ] :
    (law μ (uniform n)).real (partEvent K e A k u i r b) =
      (Position.finiteLaw μ (uniform n) (i.val+1)).real (partSingle K e A k u i r b) := by
  have : Countable (Draw P q) := by infer_instance
  have L := (MeasurePreserving.id μ).prod (FreshTape.preserving (uniform n) i.val)
  have R := Position.scatter_preserving μ (uniform n) (i.val+1)
  change (μ.prod (FreshTape.series (uniform n))).real _ = _
  rw [← L.measureReal_preimage (partEvent_past K e A k u i r b).measurableSet.nullMeasurableSet,
    ← R.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (Measure.real _)
  ext z
  have before : ∀ j < i.val, FreshTape.replace i.val z.2 j =
      Position.extend (Position.restrict (i.val+1) z.2.2) z.2.1 j := by
    intro j hj
    rw [FreshTape.replace, Function.update_of_ne hj.ne,
      Position.read_prefix _ _ _ j (hj.trans (Nat.lt_succ_self _))]
  have tree := ((generate q K e).controller.tree A k z.1).probe_prefix before
  have addr := target_prefix K e A k i (x := z.1) before
  simp only [Set.mem_preimage, partEvent, partSingle, Position.event, Position.single,
    Set.mem_ofPred_eq, Position.scatter, Prod.map_fst, Prod.map_snd, id_eq, tree, addr]
  simp [FreshTape.replace]

end Law

variable (x : Draw P q) (t : Position.Prefix (Bits n) (i.val+1)) (pad outside real : Bits n)

theorem partSingle_iff
    (value : ∀ p, (generate q K e).targetRoot x k A i.val (Position.extend t pad) = some p →
      choose x u i r p = true → (generate q K e).rootOutput x p = real) :
    ((x, t), outside) ∈ partSingle K e A k u i r b ↔
      Public.accept k (if b then real else outside)
        (((generate q K e).controller.tree A k x).continuation i.val (Position.extend t pad)) ∧
      ∃ p, (generate q K e).targetRoot x k A i.val (Position.extend t pad) = some p ∧
        choose x u i r p = true := by
  let D := generate q K e
  have before : ∀ j < i.val, Position.extend t outside j = Position.extend t pad j := by
    intro j hj
    simp [Position.extend, hj.trans (Nat.lt_succ_self _)]
  have tree := (D.controller.tree A k x).probe_prefix before
  have addr := target_prefix K e A k i (x := x) before
  simp only [partSingle, Position.single, Set.mem_ofPred_eq, addr, ReadTree.continuation]
  rw [tree, and_comm]
  apply and_congr_left
  rintro ⟨p, hit, pick⟩
  have val := (D.target_spec x k A i.val (Position.extend t pad) hit).2.2
  rw [value p hit pick, ReadTree.value] at val
  cases hp : (D.controller.tree A k x).probe i.val (Position.extend t pad) with
  | none => rw [hp] at val; contradiction
  | some pair =>
    rw [hp, Option.map_some, Option.some.injEq] at val
    simp [Public.accept, Position.observe, val]

variable {tail : Fork.Tail P n} {give : Bool → P.PK → Bool}

theorem partSingle_guard (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q+1)) (schedule : Scheduled u tail)
    (value : ∀ p, Root x p → p.author = u → p.op - 1 = i.val →
      (generate q K e).rootOutput x p = real)
    (available : ∀ a j, (a, j) ≠ (u, i.succ) → (a, j) ≠ (!u, early i r) →
      give a (key x a j) = true) :
    let D := generate q K e
    ((x, t), outside) ∈ partSingle K e (player tail) k u i r b ↔
      ∃ tr, (D.publicInputs x).guarded k i.val (Position.extend t pad) pad
        (if b then real else outside) (fun p _ ↦ D.rootOutput x p) (choose x u i r) give
        (player tail) = some tr ∧ Game.Accept k true tr := by
  intro D
  refine Iff.trans (partSingle_iff K e (player tail) k u i r b x t pad outside real ?_)
    (guard_accept_iff K e k x _ _ _ ok queries schedule r (choose x u i r)
      (fun _ _ h ↦ choose_key h) available).symm
  intro p hit chosen
  have many := (open_real_bounded D x k ok queries).roots_mono
    (fun _ valid ↦ peer_mem K e x valid)
  obtain ⟨pos, valid⟩ := Data.open_hit (D := D) many hit
  exact value p valid (choose_key chosen).1 pos

end Proofs.BeeKEM.Security.Live.Repeated
