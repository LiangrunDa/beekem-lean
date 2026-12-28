module

public import Proofs.BeeKEM.PPT.Frontier.ScreenCodeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Levels Levels.Family Agreement
open Oracle.RandomBits (clipped clipped_le clipped_pos)

namespace ScreenLog

variable {P : Suite} {U Ω σ : Type} {n d l k Q : Nat}

def Keeps (C : Actor U (Response U P n) σ) (fill : P.SK) (p : Veil.Plan U) (k Q : Nat) :=
  ∀ d s, C.Reached d s → d < Q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ v : Snapshot U P, v.held.length ≤ k → (p d x).value < v.held.length →
      C.compile (Q-(d+1)) (C.resume s (.inl (.snapshot
        {v with held := Redact.cover fill (p d x).value v.held}))).value =
      C.compile (Q-(d+1)) (C.resume s (.inl (.snapshot v))).value

variable {C : Actor U (Response U P n) σ} {fill : P.SK} {p : Veil.Plan U}

theorem Keeps.of_public (ok : Redact.PublicOnly C Q) : Keeps C fill p k Q := by
  intro d s reach lt x go v _ _
  rw [ok d s reach lt x go v _ (Redact.keys _ _ _)]

theorem Keeps.of_full (full : ∀ d < Q, ∀ x, k ≤ (p d x).value) : Keeps C fill p k Q := by
  intro d s _ lt x _ v le short
  exact (short.not_ge (le.trans (full d lt x))).elim

variable [DecidableEq U]
    (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem Keeps.reply (ok : Keeps C fill p k Q) {s : σ} {r : Request U}
    (reach : C.Reached d s) (lt : d < Q) (go : (C.move s).value = .inr r)
    (st : Backend U Ω P) (b : Bool) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    C.compile (Q-(d+1)) (C.resume s (Redact.deliver fill p d r y)).value =
      C.compile (Q-(d+1)) (C.resume s y).value := by
  cases r with
  | compromise x =>
    let v := D.snapshot st.1.1 k x
    rcases lt_or_ge (p d x).value v.held.length with small | enough
    · exact ok d s reach lt x go v (D.snapshot_bound st.1.1 k x) small
    change C.compile _ (C.resume s (.inl (.snapshot
      {v with held := Redact.cover fill (p d x).value v.held}))).value = _
    rw [Redact.finished _ _ _ enough]
    rfl
  | _ => rfl

theorem Keeps.execute (ok : Keeps C fill p k Q) {s : σ} (reach : C.Reached d s)
    (room : d+l = Q) (j : Nat) (st : Backend U Ω P) :
    (D.derived f).game.execute k ω w j st (Redact.adapt fill p d (C.compile l s)) =
      (D.derived f).game.execute k ω w j st (C.compile l s) := by
  induction l generalizing s d j st with
  | zero => rfl
  | succ l ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      rw [Redact.adapt,Game.execute,Game.execute]
      dsimp only
      have eq := ok.reply D f ω reach (by omega) go st (w j)
      rw [show Q-(d+1) = l by omega] at eq
      dsimp only [resulting] at eq
      rw [eq,ih (.after reach go _) (by omega)]

theorem Keeps.actual (ok : Keeps C fill p k Q) :
    (D.derived f).game.run (Redact.player fill p (C.player Q)) k w ω =
      (D.derived f).game.run (C.player Q) k w ω :=
  ok.execute D f ω w (.start _) (Nat.zero_add Q) _ _

end ScreenLog

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
