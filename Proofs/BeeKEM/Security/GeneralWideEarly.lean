module

public import Proofs.BeeKEM.Security.GeneralAncestorTime
public import Proofs.BeeKEM.Security.GeneralWideClosure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h c i j r : Nat}
  {x : Draw P m q h} {y : BeeKEM.Sample (User m) P} {hh : 0 < h}
  {u a b : User m} {τ σ : Tape P} {dst : Address m q h}

def Clear (y : BeeKEM.Sample (User m) P) (b : User m) (r : Nat) :
    Address m q h → Prop
  | .inl a => a ≠ b
  | .inr (.inl _) => True
  | .inr (.inr (i, l)) =>
    r ≤ i.val ∨ 0 < l.val ∨ ¬ (y.net.msg (i.val + 1)).Rotates b

theorem Bounded.number (bound : Bounded q y) (hi : i ∈ y.seen) :
    (Repeated.slot q i).val + 1 = i := by
  obtain ⟨pos, le⟩ := bound _ hi
  rw [Repeated.slot_val le]
  omega

theorem Reserved.clear (reserved : Reserved hh y c dst) (bound : Bounded q y)
    (hc : c ∈ y.seen) (target : y.ops c = .update u τ)
    (recent : Archive.RecentInputs y.net y.ops y.seen c b r) : Clear y b r dst := by
  obtain ⟨src, path, eq⟩ := reserved
  obtain ⟨_, issued, _⟩ := Ancestor.to_root path y.closed y.honest hc target
  cases src with
  | person a idx =>
    obtain rfl := Option.some.inj eq
    have used := used_of_issued issued.1
    cases entry : Archive.entry y.net idx with
    | none =>
      intro same
      subst a
      obtain ⟨_, _, _, _, hit⟩ := recent.after y.closed y.honest hc target path
      rw [entry] at hit
      contradiction
    | some j =>
      rw [entry] at used
      have number := bound.number used.1
      change r ≤ (Repeated.slot q j).val ∨ 0 < 0 ∨
        ¬ (y.net.msg ((Repeated.slot q j).val + 1)).Rotates b
      rw [number]
      by_cases same : a = b
      · subst a
        obtain ⟨m, _, lt, _, hit⟩ := recent.after y.closed y.honest hc target path
        obtain rfl := Option.some.inj (entry.symm.trans hit)
        exact .inl (by omega)
      · refine .inr (.inr ?_)
        intro other
        have row := used.2
        cases msg : y.net.msg j <;> simp [msg, Message.Rotates] at row other
        exact same (row.trans other.symm)
  | layer i d =>
    obtain ⟨_, _, _, lt, _⟩ := issued.2.issuer y.honest issued.1
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      exact .inr (.inl (Nat.sub_pos_of_lt lt))
    · contradiction
  | spare i d =>
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      trivial
    · contradiction

namespace Allocated

theorem clear_peers (ok : Allocated hh x y) (hc : c ∈ y.seen)
    (target : y.ops c = .update u τ)
    (recent : Archive.RecentInputs y.net y.ops y.seen c b r)
    (hi : i ∈ y.seen) (row : y.ops i = .update a σ)
    (lt : j < (y.net.materialize (y.net.dag.past i)).depth)
    (path : Ancestor y.net y.ops y.seen
      (pathSlot a i (y.net.materialize (y.net.dag.past i)).depth (j+1)) (.layer c 0)) :
    let l : Fin h := ⟨j, lt.trans (ok.row i hi a σ row).1⟩
    Clear y b r (focus (Repeated.slot q i) l) ∧
      ∀ p ∈ layerPeers (y.net.materialize (y.net.dag.past i)) a σ j,
        ∃ dst : Address m q h, old (Repeated.slot q i) dst ∧ Reserved hh y c dst ∧
          Clear y b r dst ∧ table x dst = p := by
  obtain ⟨sender, peers⟩ := ok.inputs hi row lt path
  refine ⟨sender.clear ok.bound hc target recent, ?_⟩
  intro p hp
  obtain ⟨dst, old, used, key⟩ := peers p hp
  exact ⟨dst, old, used, used.clear ok.bound hc target recent, key⟩

theorem clear_target (ok : Allocated hh x y) (hc : c ∈ y.seen)
    (target : y.ops c = .update u τ)
    (recent : Archive.RecentInputs y.net y.ops y.seen c b r)
    (lt : j < (y.net.materialize (y.net.dag.past c)).depth) :
    let l : Fin h := ⟨j, lt.trans (ok.row c hc u τ target).1⟩
    Clear y b r (focus (Repeated.slot q c) l) ∧
      ∀ p ∈ layerPeers (y.net.materialize (y.net.dag.past c)) u τ j,
        ∃ dst : Address m q h, old (Repeated.slot q c) dst ∧ Reserved hh y c dst ∧
          Clear y b r dst ∧ table x dst = p :=
  ok.clear_peers hc target recent hc target lt (Ancestor.focus y.honest hc target lt)

theorem clear_recursive (ok : Allocated hh x y) (hc : c ∈ y.seen)
    (target : y.ops c = .update u τ)
    (recent : Archive.RecentInputs y.net y.ops y.seen c b r)
    (hi : i ∈ y.seen) (row : y.ops i = .update a σ)
    (lt : j < (y.net.materialize (y.net.dag.past i)).depth)
    (reserved : Reserved hh y c (focus (Repeated.slot q i)
      ⟨j+1, Nat.lt_of_le_of_lt lt (ok.row i hi a σ row).1⟩)) :
    let l : Fin h := ⟨j, lt.trans (ok.row i hi a σ row).1⟩
    Clear y b r (focus (Repeated.slot q i) l) ∧
      ∀ p ∈ layerPeers (y.net.materialize (y.net.dag.past i)) a σ j,
        ∃ dst : Address m q h, old (Repeated.slot q i) dst ∧ Reserved hh y c dst ∧
          Clear y b r dst ∧ table x dst = p :=
  ok.clear_peers hc target recent hi row lt (ok.chosen hc target hi a reserved)

end Allocated

variable {z : Snapshot (User m) P} {p : P.PK}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_early (queries : Game.QueryBound A (q+1))
    (answer : (b,z) ∈ Archive.snapshots D k ω w B)
    (early : Archive.Early (run).log z.seen b r)
    (hp : p ∈ z.held.map Prod.fst) :
    ∃ dst : Address m q h, table ω.1 dst = p ∧
      ¬ Clear ((D).derivedFinal f A k w ω) b r dst := by
  rw [Data.adapt_run] at early
  rw [Data.adapt_final]
  rcases Archive.held_before_cut D k ω w B answer early hp with
      first | ⟨op, _, _, le, mem, rot, value⟩
  · exact ⟨init b, first.symm, fun ne ↦ ne rfl⟩
  · have number := (bounded D k ω w ((D).adapt_bound f k ω.1 w queries)).number mem
    refine ⟨focus (Repeated.slot q op) ⟨0, hh⟩, ?_, ?_⟩
    · simpa only [generate, tape, dite_eq_left hh] using value.symm
    · rintro (late | upper | diff)
      · omega
      · exact (Nat.lt_irrefl _ upper)
      · exact diff (by rwa [number])

local notation "Y" => Data.derivedFinal D f A k w ω

theorem held_early_off (queries : Game.QueryBound A (q+1))
    (hc : c ∈ (Y).seen) (target : (Y).ops c = .update u τ)
    (recent : Archive.RecentInputs (Y).net (Y).ops (Y).seen c b r)
    (answer : (b,z) ∈ Archive.snapshots D k ω w B)
    (early : Archive.Early (run).log z.seen b r)
    (hp : p ∈ z.held.map Prod.fst) :
    ∃ dst : Address m q h, table ω.1 dst = p ∧ ¬ Reserved hh (Y) c dst := by
  obtain ⟨dst, eq, leak⟩ := held_early hh K e f k ω w A queries answer early hp
  have bound : Bounded q (Y) := by
    rw [Data.adapt_final]
    exact bounded D k ω w ((D).adapt_bound f k ω.1 w queries)
  exact ⟨dst, eq, fun chosen ↦ leak (chosen.clear bound hc target recent)⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin
