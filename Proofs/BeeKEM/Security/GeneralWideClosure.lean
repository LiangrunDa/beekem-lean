module

public import Proofs.BeeKEM.Security.GeneralWideOrigins
public import Proofs.BeeKEM.Security.GeneralWideRange
public import Proofs.BeeKEM.Security.LiveOpenCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h i j c d : Nat} {u : User m} {τ : Tape P} {p : P.PK}
  {hh : 0 < h} {x : Draw P m q h} {y : BeeKEM.Sample (User m) P}
  {a : Security.Slot (User m)} {dst : Address m q h} {b : User m} {σ : Tape P}

structure Allocated (hh : 0 < h) (x : Draw P m q h) (y : BeeKEM.Sample (User m) P) : Prop where
  bound : Bounded q y
  row : ∀ i ∈ y.seen, ∀ u τ, y.ops i = .update u τ →
    (y.net.materialize (y.net.dag.past i)).depth < h ∧
    τ = tape hh x (Repeated.slot q i)
  leaf : ∀ u idx p, idx ∈ y.net.issued y.seen u → y.net.personal u idx = some p →
    p = table x (personal q hh u (Archive.entry y.net idx))

theorem allocated (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (k : Nat) (ω : Coins (Draw P m q h) (Bits n)) (w : Nat → Bool) {A : Player P n m}
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Allocated hh ω.1 ((generate m q h hh K e).controller.final A k w ω) := by
  let D := generate m q h hh K e
  refine ⟨bounded D k ω w queries, ?_, ?_⟩
  · intro i hi u τ up
    obtain ⟨⟨_, lt, _⟩, eq⟩ := D.open_update k ω w
      (open_range hh K e ω.1 k queries room) hi up
    exact ⟨lt, eq⟩
  · intro u idx p issued key
    exact (Archive.issued_value D k ω w A issued key).2.trans (personal_value hh K e _ _ _)

namespace Allocated

theorem lookup (ok : Allocated hh x y) (src : IssuedAt y.net y.ops y.seen p a) :
    ∃ dst, place q hh y.net a = some dst ∧ table x dst = p := by
  cases a with
  | person b idx => exact ⟨_, rfl, (ok.leaf b idx p src.1 src.2).symm⟩
  | layer i d =>
    obtain ⟨u, σ, up, _, key⟩ := src.2.issuer y.honest src.1
    obtain ⟨lt, rfl⟩ := ok.row i src.1 u σ up
    have small := (Nat.sub_le _ d).trans_lt lt
    simp only [place, dite_eq_left small]
    exact ⟨_, rfl, by simpa only [tape, dite_eq_left small] using key.symm⟩
  | spare i d =>
    obtain ⟨mem, u, σ, up, _, le, rfl⟩ := src
    obtain ⟨lt, rfl⟩ := ok.row i mem u σ up
    have small := ((Nat.sub_le d 1).trans le).trans_lt lt
    simp only [place, dite_eq_left small, tape, dummyAt]
    exact ⟨_, rfl, rfl⟩

theorem old_peer (ok : Allocated hh x y) (hi : i ∈ y.seen)
    (src : PeerOrigin y.net i u τ j p a) (eq : place q hh y.net a = some dst) :
    old (Repeated.slot q i) dst := by
  cases a with
  | person b idx =>
    obtain ⟨_, _, current⟩ := src
    obtain rfl := Option.some.inj eq
    cases he : Archive.entry y.net idx with
    | none => trivial
    | some e =>
      have index := current.issued
      rw [Archive.entry_some he] at index
      have past := (issued_succ_iff.mp index).1
      exact ok.bound.before (y.closed _ hi past) hi (y.net.dag.ranked past)
  | layer e d =>
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      exact ok.bound.before (y.closed _ hi src.1) hi (y.net.dag.ranked src.1)
    · contradiction
  | spare e d =>
    rw [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      trivial
    · contradiction

theorem path_place (ok : Allocated hh x y) (hi : i ∈ y.seen)
    (up : y.ops i = .update u τ)
    (le : j ≤ (y.net.materialize (y.net.dag.past i)).depth) :
    place q hh y.net (pathSlot u i (y.net.materialize (y.net.dag.past i)).depth j) =
      some (focus (Repeated.slot q i) ⟨j, le.trans_lt (ok.row i hi u τ up).1⟩) := by
  cases j with
  | zero =>
    have msg := (y.honest i hi).2
    rw [up, Action.send] at msg
    simp [pathSlot, place, Archive.entry, Network.isUpdate, msg, personal]
  | succ j =>
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)]
    simp only [place, Nat.sub_sub_self le,
      dite_eq_left (le.trans_lt (ok.row i hi u τ up).1)]

theorem root (ok : Allocated hh x y) (hi : c ∈ y.seen)
    (up : y.ops c = .update u τ) :
    Reserved hh y c (focus (Repeated.slot q c)
      ⟨(y.net.materialize (y.net.dag.past c)).depth, (ok.row c hi u τ up).1⟩) := by
  refine ⟨_, Ancestor.focus y.honest hi up le_rfl, ok.path_place hi up le_rfl⟩

theorem inputs (ok : Allocated hh x y) (hi : i ∈ y.seen)
    (up : y.ops i = .update u τ)
    (lt : j < (y.net.materialize (y.net.dag.past i)).depth)
    (path : Ancestor y.net y.ops y.seen
      (pathSlot u i (y.net.materialize (y.net.dag.past i)).depth (j+1)) (.layer c 0)) :
    Reserved hh y c (focus (Repeated.slot q i) ⟨j, lt.trans (ok.row i hi u τ up).1⟩) ∧
    ∀ r ∈ layerPeers (y.net.materialize (y.net.dag.past i)) u τ j,
      ∃ dst : Address m q h, old (Repeated.slot q i) dst ∧ Reserved hh y c dst ∧
        table x dst = r := by
  refine ⟨⟨_, Relation.ReflTransGen.head ⟨i, hi, u, τ, up, j, lt, rfl,
    .inl rfl⟩ path, ok.path_place hi up lt.le⟩, ?_⟩
  intro r mem
  obtain ⟨a, src⟩ := peer_input y.closed y.honest hi lt mem
  obtain ⟨dst, eq, key⟩ := ok.lookup (src.1.issued y.closed hi up lt)
  have older := ok.old_peer hi src.1 eq
  exact ⟨dst, older, ⟨a, Relation.ReflTransGen.head
    ⟨i, hi, u, τ, up, j, lt, rfl, .inr ⟨r, mem, src⟩⟩ path, eq⟩, key⟩

theorem chosen (ok : Allocated hh x y) (hc : c ∈ y.seen) (target : y.ops c = .update b σ)
    (hi : i ∈ y.seen) (u : User m) {bound : j+1 < h}
    (reserved : Reserved hh y c (focus (Repeated.slot q i) ⟨j+1, bound⟩)) :
    Ancestor y.net y.ops y.seen
      (pathSlot u i (y.net.materialize (y.net.dag.past i)).depth (j+1)) (.layer c 0) := by
  obtain ⟨a, path, eq⟩ := reserved
  obtain ⟨_, issued, _⟩ := path.to_root y.closed y.honest hc target
  cases a with
  | person x idx =>
    simp only [place] at eq
    cases he : Archive.entry y.net idx <;> simp [he, personal, init, focus] at eq
  | spare e d =>
    rw [place] at eq
    split at eq <;> simp [focus, spare] at eq
  | layer e d =>
    simp only [place] at eq
    split at eq
    · have both := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq)))
      obtain rfl := ok.bound.same issued.1 hi both.1
      have level : (y.net.materialize (y.net.dag.past e)).depth - d = j+1 :=
        congrArg Fin.val both.2
      rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _),
        show (y.net.materialize (y.net.dag.past e)).depth - (j+1) = d by omega]
      exact path
    · contradiction

theorem recursive (ok : Allocated hh x y) (hc : c ∈ y.seen) (target : y.ops c = .update b σ)
    (hi : i ∈ y.seen) (up : y.ops i = .update u τ)
    (lt : j < (y.net.materialize (y.net.dag.past i)).depth)
    (reserved : Reserved hh y c (focus (Repeated.slot q i)
      ⟨j+1, Nat.lt_of_le_of_lt lt (ok.row i hi u τ up).1⟩)) :
    Reserved hh y c (focus (Repeated.slot q i) ⟨j, lt.trans (ok.row i hi u τ up).1⟩) ∧
    ∀ r ∈ layerPeers (y.net.materialize (y.net.dag.past i)) u τ j,
      ∃ dst : Address m q h, old (Repeated.slot q i) dst ∧ Reserved hh y c dst ∧ table x dst = r :=
  ok.inputs hi up lt (ok.chosen hc target hi u reserved)

end Allocated

end Proofs.BeeKEM.Security.Live.Wide.Origin
