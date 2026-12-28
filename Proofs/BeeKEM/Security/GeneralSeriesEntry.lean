module

public import Proofs.BeeKEM.Security.GeneralSeriesHeld
public import Proofs.BeeKEM.Security.LiveGuardSnapshot
public import Proofs.BeeKEM.Security.RepeatedDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open SingleChallenge IdealSecret Series

variable {P : Suite} {n q : Nat} (K : Keys P) (encode : P.SK ↪ Bits n)

theorem entry_key (x : Draw P q) (u : Bool) (j : Entry q) :
    key x u j = if j.val = 0 then (generate q K encode).initial x u
      else personal (generate q K encode) x u j.val := by
  split
  · rename_i first
    have zero : j = 0 := Fin.ext first
    subst j
    rfl
  · rename_i ne
    have le : j.val ≤ q + 1 := Nat.le_of_lt_succ j.isLt
    have eq : (slot q j.val).succ = j := by
      apply Fin.ext
      rw [Fin.val_succ, slot_val le]
      omega
    change key x u j = key x u (slot q j.val).succ
    rw [eq]

variable (k : Nat) (ω : Coins (Draw P q) (Bits n)) (w : Nat → Bool)
  {tail : Fork.Tail P n} {i : Slot q} {u a : Bool} {ctr : Nat} {τ : Tape P}

theorem held_entry (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q + 1))
    (safe : let t := (generate q K encode).controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (present : i.val + 1 ∈ ((generate q K encode).controller.final (player tail) k w ω).seen)
    (up : ((generate q K encode).controller.final (player tail) k w ω).ops (i.val + 1) =
      .update u τ)
    (hc : Query.challenge a ctr (i.val + 1) ∈
      ((generate q K encode).controller.source.game.run (player tail) k w ω).log)
    (r : Earlier i)
    (other : let N := ((generate q K encode).controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past (i.val + 1))).key (!u) = some (peers ω.1 u i r))
    (prior : let D := (generate q K encode).controller
      PeerReady (D.final (player tail) k w ω).net
        (D.source.game.run (player tail) k w ω).log k (i.val + 1) u) :
    ∀ x z, (x, z) ∈ snapshots (generate q K encode) k ω w (player tail) →
      ∀ p ∈ z.held.map Prod.fst, ∃ j : Entry q, p = key ω.1 x j ∧
        (x, j) ≠ (u, i.succ) ∧ (x, j) ≠ (!u, early i r) := by
  have selected := entry_key K encode ω.1 (!u) (early i r)
  have held := held_away (generate q K encode) k ω w ok queries safe present up hc
    other prior r.val selected
  intro x z hz p hp
  obtain ⟨j, le, eq, author, partner⟩ := held x z hz p hp
  let slot' : Entry q := ⟨j, Nat.lt_succ_of_le le⟩
  refine ⟨slot', eq.trans (entry_key K encode ω.1 x slot').symm, ?_, ?_⟩
  · intro same
    exact author (congrArg (fun p : Bool × Entry q ↦ (p.1, p.2.val)) same)
  · intro same
    exact partner (congrArg (fun p : Bool × Entry q ↦ (p.1, p.2.val)) same)

theorem given_of_entries {t : Nat → Bits n} {dummy z : Bits n}
    {out : Public.Root Bool P → Bits n} {give : Bool → P.PK → Bool}
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q + 1))
    (safe : let tr := (generate q K encode).controller.source.game.run (player tail) k w ω
      BeePred tr.dag k tr.log)
    (present : i.val + 1 ∈ ((generate q K encode).controller.final (player tail) k w ω).seen)
    (up : ((generate q K encode).controller.final (player tail) k w ω).ops (i.val + 1) =
      .update u τ)
    (hc : Query.challenge a ctr (i.val + 1) ∈
      ((generate q K encode).controller.source.game.run (player tail) k w ω).log)
    (r : Earlier i)
    (other : let N := ((generate q K encode).controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past (i.val + 1))).key (!u) = some (peers ω.1 u i r))
    (prior : let D := (generate q K encode).controller
      PeerReady (D.final (player tail) k w ω).net
        (D.source.game.run (player tail) k w ω).log k (i.val + 1) u)
    (same : (generate q K encode).LinesUp k i.val t dummy z out ω w (player tail))
    (available : ∀ x j, (x, j) ≠ (u, i.succ) → (x, j) ≠ (!u, early i r) →
      give x (key ω.1 x j) = true) :
    Public.Given (P := P) give (((generate q K encode).publicInputs ω.1).wallets
      k i.val t dummy z out (player tail)) := by
  apply same.given
  intro x snap hs p hp
  obtain ⟨j, rfl, away, otherKey⟩ :=
    held_entry K encode k ω w ok queries safe present up hc r other prior x snap hs p hp
  exact available x j away otherKey

end Proofs.BeeKEM.Security.Live.Repeated
