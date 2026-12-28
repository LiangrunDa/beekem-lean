module

public import Proofs.BeeKEM.Security.PhaseRenewPlayer
public import Proofs.BeeKEM.Security.PhaseRenewPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open IdealSecret SingleChallenge

variable {Ω : Type} {P : Suite} {n : Nat} {R : Policy m}

def gate (R : Policy m) : Diary.Test (User m) :=
  fun g qs b ↦ b && verify R g qs

def screen (R : Policy m) (A : Wide.Player P n m) : Wide.Player P n m :=
  Diary.player (gate R) A

theorem screen_bound {A : Wide.Player P n m} (limit : Game.QueryBound A q) :
    Game.QueryBound (screen R A) q :=
  Diary.bound _ limit

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (A : Wide.Player P n m)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem screened (R : Policy m) :
    let G := (D.derived f).game
    let t := G.run A k w ω
    G.run (screen R A) k w ω = {t with guess := t.guess && verify R t.dag t.log} :=
  Diary.run _ _ _ _ _ _ _

theorem screen_state (R : Policy m) :
    D.derivedFinal f (screen R A) k w ω = D.derivedFinal f A k w ω := by
  unfold Data.derivedFinal screen
  rw [Diary.final]

theorem screen_accept (R : Policy m) :
    let G := (D.derived f).game
    let t := G.run A k w ω
    Game.Accept k true (G.run (screen R A) k w ω) ↔
      Game.Accept k true t ∧ Trace R t.dag t.log := by
  dsimp only
  rw [screened]
  simp only [Game.Accept,Bool.and_eq_true,verify_iff,and_assoc]

theorem screen_scored (R : Policy m) :
    let t := (D.derived f).game.run (screen R A) k w ω
    Game.Accept k true t → Trace R t.dag t.log :=
  fun h ↦ by
    have ok := ((screen_accept D f A k w ω R).mp h).2
    rw [screened]
    exact ok

theorem screen_equiv (ok : let t := (D.derived f).game.run A k w ω
    Game.Accept k true t → Trace R t.dag t.log) (b : Bool) :
    let G := (D.derived f).game
    (Game.Accept k b (G.run (screen R A) k w ω) ↔ Game.Accept k b (G.run A k w ω)) ∧
    (Game.Wins k b (G.run (screen R A) k w ω) ↔ Game.Wins k b (G.run A k w ω)) := by
  dsimp only
  rw [screened]
  let t := (D.derived f).game.run A k w ω
  change (BeePred t.dag k t.log ∧ (t.guess && verify R t.dag t.log) = b ↔
      BeePred t.dag k t.log ∧ t.guess = b) ∧
    (BeePred t.dag k t.log ∧ (t.autoWin = true ∨ (t.guess && verify R t.dag t.log) = b) ↔
      BeePred t.dag k t.log ∧ (t.autoWin = true ∨ t.guess = b))
  have same (safe : BeePred t.dag k t.log) : (t.guess && verify R t.dag t.log) = t.guess := by
    cases h : t.guess with
    | false => rfl
    | true => exact verify_iff.mpr (ok ⟨safe,h⟩)
  exact ⟨and_congr_right fun h ↦ by rw [same h],and_congr_right fun h ↦ by rw [same h]⟩

theorem applicable (ok : let t := (D.derived f).game.run A k w ω
    Game.Accept k true t → Trace R t.dag t.log) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    Game.Accept k true t →
      Common.ValidMask use k t (((program R q).planWith throughRow).selected 0 t) := by
  intro t accepted
  have trace : Trace R t.dag t.log := ok accepted
  exact trace.valid (serial_derived D f A k w ω) (actual_derived D k ω w A f) accepted.1

end Renew
end Proofs.BeeKEM.Security.Live.Phase
