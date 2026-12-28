module

public import Proofs.BeeKEM.Security.GeneralEntryIsolation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {x u a : U} {c ctr idx : Nat} {p : P.PK} {τ : Tape P} {z : Snapshot U P}

def value (D : Data U Ω P n) (seed : Ω) (x : U) : Option Nat → P.PK
  | none => D.initial seed x
  | some i => (D.tape seed x i).key 0

def Used (y : Sample U P) (x : U) : Option Nat → Prop
  | none => True
  | some i => i ∈ y.seen ∧ (y.net.msg i).Rotates x

def PathEntry (N : Network U P) (c : Nat) (u : U) (τ : Tape P)
    (x : U) (address : Option Nat) (p : P.PK) : Prop :=
  ∃ idx, entry N idx = address ∧ PathOrigin N c u τ p (.person x idx)

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem issued_value (issued : let y := D.controller.final A k w ω
      idx ∈ y.net.issued y.seen x)
    (key : (D.controller.final A k w ω).net.personal x idx = some p) :
    let y := D.controller.final A k w ω
    Used y x (entry y.net idx) ∧ p = value D ω.1 x (entry y.net idx) := by
  let y := D.controller.final A k w ω
  change y.net.personal x idx = some p at key
  change Used y x (entry y.net idx) ∧ p = value D ω.1 x (entry y.net idx)
  have src := D.final_sourced k ω w A
  cases idx with
  | zero =>
    rw [Network.personal] at key
    split at key
    · rename_i eq
      exact ⟨trivial, (Option.some.inj key).symm.trans (src.2.1.trans
        (congrArg (D.initial ω.1) eq.symm))⟩
    · contradiction
  | succ i =>
    have hi := (issued_succ_iff.mp issued).1
    have sent := (y.honest i hi).2
    have given : D.supplied ω.1 i (y.ops i) := src.2.2 i hi
    cases op : y.ops i with
    | add b t pk =>
      rw [op, Action.send] at sent
      rw [op] at given
      simp only [Network.personal, sent, Message.fresh, Option.bind_some] at key
      split at key
      · rename_i owner
        rw [entry, Network.isUpdate, sent]
        exact ⟨trivial, (Option.some.inj key).symm.trans
          ((show pk = D.initial ω.1 t from given).trans (congrArg (D.initial ω.1) owner))⟩
      · contradiction
    | remove =>
      rw [op, Action.send] at sent
      simp [Network.personal, sent, Message.fresh] at key
    | update b σ =>
      rw [op, Action.send] at sent
      rw [op] at given
      obtain rfl : σ = D.tape ω.1 b i := given
      simp only [Network.personal, sent, Message.fresh, Option.bind_some, Tree.plan_personal] at key
      split at key
      · rename_i owner
        obtain rfl : b = x := owner
        rw [entry, Network.isUpdate, sent, ite_eq_left rfl]
        exact ⟨⟨hi, by rw [sent]; rfl⟩, (Option.some.inj key).symm⟩
      · contradiction

theorem held_source (answer : (x, z) ∈ snapshots D k ω w A)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ address, Used y x address ∧ p = value D ω.1 x address ∧
      Retained y.net z.seen x k address := by
  let y := D.controller.final A k w ω
  have capture := (recorded D k ω w A).capture x z answer
  rw [capture.held, heldAt] at hp
  split at hp
  · rename_i empty
    cases k with
    | zero => contradiction
    | succ k =>
      exact ⟨none, trivial, by simpa [Data.pending, value] using hp, .inl ⟨rfl, empty, Nat.succ_pos _⟩⟩
  · rw [Network.wallet, List.map_map] at hp
    obtain ⟨q, archived, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, kept, key⟩ := List.mem_filterMap.mp archived
    obtain ⟨used, same⟩ := issued_value D k ω w A
      (issued_subset _ _ capture.subset (issued_of_kept kept)) key
    exact ⟨_, used, same, .inr ⟨i, kept, rfl⟩⟩

theorem held_off_path
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (ready : PathReady (D.controller.final A k w ω).net
      (D.controller.source.game.run A k w ω).log k c u)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (enrolled : let y := D.controller.final A k w ω
      EnrolledFirst y.net y.seen x) (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ address, Used y x address ∧ p = value D ω.1 x address ∧
      ∀ r, ¬ PathEntry y.net c u τ x address r := by
  let y := D.controller.final A k w ω
  have safe' : BeePred y.net.dag k (D.controller.source.game.run A k w ω).log := by
    rw [D.controller.final_graph]
    exact safe
  obtain ⟨address, used, key, kept⟩ := held_source D k ω w A answer hp
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have hist := record D k ω w A logged enrolled
  refine ⟨address, used, key, ?_⟩
  rintro r ⟨i, rfl, src⟩
  exact kept.off_path (safe'.operations y.closed) hist (ready.operations y.seen)
    y.closed y.honest hi up (operationLog.challenge.mpr ⟨challenge, hi⟩) src

end Proofs.BeeKEM.Security.Live.Archive
