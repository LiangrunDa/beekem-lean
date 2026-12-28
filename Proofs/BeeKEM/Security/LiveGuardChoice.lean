module

public import Proofs.BeeKEM.Security.LiveGuardEntry
public import Proofs.BeeKEM.Security.LiveAuthorSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Series

variable {P : Suite} {n q : Nat}

def choose (x : Draw P q) (u : Bool) (i : Slot q) (r : Earlier i)
    (p : Public.Root Bool P) : Bool :=
  decide (p.author = u) &&
    match p.tree.key (!u) with
    | none => false
    | some pk =>
      if mem : pk ∈ List.ofFn (peers x u i) then
        decide (Batch.Pool.first (peers x u i) pk mem = r)
      else false

variable {x : Draw P q} {u : Bool} {i : Slot q} {r : Earlier i} {p : Public.Root Bool P}

theorem choose_iff : choose x u i r p = true ↔
    p.author = u ∧ ∃ pk, p.tree.key (!u) = some pk ∧
      ∃ mem : pk ∈ List.ofFn (peers x u i), Batch.Pool.first (peers x u i) pk mem = r := by
  rw [choose, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ ↦ ?_
  cases key : p.tree.key (!u) with
  | none => simp
  | some pk =>
    simp

theorem choose_key (h : choose x u i r p = true) :
    p.author = u ∧ p.tree.key (!u) = some (peers x u i r) := by
  obtain ⟨owner, pk, key, mem, rfl⟩ := choose_iff.mp h
  rw [Batch.Pool.first_eq (peers x u i) pk mem]
  exact ⟨owner, key⟩

theorem choose_unique {v : Earlier i} (h : choose x u i r p = true)
    (h' : choose x u i v p = true) : r = v := by
  obtain ⟨_, pk, key, mem, rfl⟩ := choose_iff.mp h
  obtain ⟨_, pk', key', mem', rfl⟩ := choose_iff.mp h'
  obtain rfl := Option.some.inj (key.symm.trans key')
  rfl

theorem choose_exists (root : Root x p) (pos : p.op = i.val + 1) (owner : p.author = u) :
    ∃! r : Earlier i, choose x u i r p = true := by
  obtain ⟨_, upper, _, peer, key, mem⟩ := root
  have eq : slot q p.op = i := Fin.ext (by rw [slot_val upper, pos]; omega)
  rw [owner] at key
  rw [owner, eq] at mem
  let r := Batch.Pool.first (peers x u i) peer mem
  have yes : choose x u i r p = true := choose_iff.mpr ⟨owner, peer, key, mem, rfl⟩
  exact ⟨r, yes, fun _ h ↦ choose_unique h yes⟩

variable (K : Keys P) (e : P.SK ↪ Bits n) (A : Game.Player Bool (Pair.Response P n))
    (k : Nat) (u : Bool) (i : Slot q) (r : Earlier i) (b : Bool)

def partEvent : Set (Coins (Draw P q) (Bits n)) :=
  {ω | (∃ p, (generate q K e).targetRoot ω.1 k A i.val ω.2 = some p ∧
      choose ω.1 u i r p = true) ∧
    ω ∈ Position.event ((generate q K e).controller.tree A k) (Game.Accept k true) i.val b}

theorem target_prefix {t v : Nat → Bits n} (same : ∀ j < i.val, t j = v j) :
    (generate q K e).targetRoot x k A i.val t = (generate q K e).targetRoot x k A i.val v := by
  unfold Data.targetRoot
  rw [Public.Program.locate_prefix _ _ same]

theorem partEvent_past : Past (i.val+1) (partEvent K e A k u i r b) := by
  intro ω τ same
  have eq := target_prefix K e A k i (x := ω.1) (t := ω.2) (v := τ.2)
    (fun _ hj ↦ same.2 _ (hj.trans (Nat.lt_succ_self _)))
  exact and_congr (by rw [eq, same.1]) (Position.event_past _ _ i.val b ω τ same)

theorem part_subset : partEvent K e A k u i r b ⊆ (generate q K e).authorEvent A k i.val u b := by
  rintro ω ⟨⟨p, hit, selected⟩, yes⟩
  exact ⟨Option.map_eq_some_iff.mpr ⟨p, hit, (choose_key selected).1⟩, yes⟩

variable {tail : Fork.Tail P n}

theorem part_unique (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q+1)) {ω : Coins (Draw P q) (Bits n)}
    (h : ω ∈ (generate q K e).authorEvent (player tail) k i.val u b) :
    ∃! r, ω ∈ partEvent K e (player tail) k u i r b := by
  let D := generate q K e
  obtain ⟨p, hit, owner, pos, _⟩ := D.targetAuthor_spec _ _ h.1
  have valid := (Data.open_hit (open_real_bounded D ω.1 k ok queries) hit).2
  obtain ⟨v, sel, uniq⟩ := choose_exists (peer_mem K e ω.1 valid) pos owner
  refine ⟨v, ⟨⟨p, hit, sel⟩, h.2⟩, ?_⟩
  rintro j ⟨⟨p', hit', selected⟩, _⟩
  obtain rfl := Option.some.inj (hit.symm.trans hit')
  exact uniq j selected

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem author_parts (ρ : Measure (Coins (Draw P q) (Bits n))) [IsFiniteMeasure ρ]
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q+1)) :
    ρ.real ((generate q K e).authorEvent (player tail) k i.val u b) =
      ∑ r, ρ.real (partEvent K e (player tail) k u i r b) := by
  let f := fun j ↦ partEvent K e (player tail) k u i j b
  have wrap (j) := part_subset K e (player tail) k u i j b
  have all : (generate q K e).authorEvent (player tail) k i.val u b = ⋃ j, f j :=
    Set.Subset.antisymm
      (fun _ h ↦ Set.mem_iUnion.mpr (part_unique K e k u i b ok queries h).exists)
      (Set.iUnion_subset wrap)
  rw [all]
  exact measureReal_iUnion_fintype (fun j _ ne ↦ Set.disjoint_left.mpr fun _ h h' ↦
    ne ((part_unique K e k u i b ok queries (wrap j h)).unique h h'))
    (fun j ↦ (partEvent_past K e (player tail) k u i j b).measurableSet)

theorem ki_parts (μ : Measure (Draw P q)) [IsProbabilityMeasure μ]
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q+1)) :
    (generate q K e).controller.source.game.ki (law μ (uniform n)) (player tail) k =
      |∑ j : Slot q, ∑ a : Bool, ∑ v : Earlier j,
        ((law μ (uniform n)).real (partEvent K e (player tail) k a j v true) -
         (law μ (uniform n)).real (partEvent K e (player tail) k a j v false))| := by
  rw [(generate q K e).ki_author_sum _ k μ queries]
  apply congrArg abs
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [author_parts K e k a j true _ ok queries, author_parts K e k a j false _ ok queries,
    Finset.sum_sub_distrib]

end Proofs.BeeKEM.Security.Live.Repeated
