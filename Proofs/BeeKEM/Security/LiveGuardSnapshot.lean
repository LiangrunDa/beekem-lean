module

public import Proofs.BeeKEM.Security.LiveGuardMoves
public import Proofs.BeeKEM.Security.GeneralSeriesReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open IdealSecret SingleChallenge Series

variable {Ω : Type} {P : Suite} {n k i j : Nat} {D : Data Bool Ω P n}
    {t : Nat → Bits n} {dummy z : Bits n} {out : Public.Root Bool P → Bits n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {st : LiveState Ω P} {passed : Bool}
    {a : Strategy Bool (Pair.Response P n)} {A : Game.Player Bool (Pair.Response P n)}

def labels (e : Bool × Snapshot Bool P) : Bool × List P.PK := (e.1, e.2.held.map Prod.fst)

theorem snapshot_labels (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (r : Request Bool) (v : Option Bool) :
    (D.publicInputs ω.1).release k (project st.1).1 r =
      (snapshotReply r (D.controller.source.game.call k ω st r v).reply).map labels := by
  cases r with
  | compromise x =>
    have snap := D.snapshot_project st.1.1 (reach.sourced (D.empty_sourced ω.1)) k x
    rw [reach.seed] at snap
    rw [(compromise_answer D k ω st v x).1, ← snap]
    simp only [Public.Inputs.release, snapshotReply, List.map_cons, List.map_nil, labels,
      Public.Inputs.snapshot, publicInputs, project, List.map_map, Function.comp_def, List.map_id_fun', id_eq]
  | _ => rfl

theorem SameMoves.releases (same : D.SameMoves k i t dummy z out ω w j st passed a)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1) :
    (D.publicInputs ω.1).releases k i t dummy z out passed (project st.1) a =
      (snapshotsFrom D k ω w j st a).map labels := by
  induction a generalizing st passed j with
  | stop => rfl
  | ask r _ ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    obtain ⟨b, move, rest⟩ := same
    rw [Public.Inputs.releases, snapshotsFrom, List.map_append]
    dsimp only
    rw [move, snapshot_labels reach r v, projected D k ω (s := st) reach r v]
    exact congrArg (List.append _) (ih ans.reply rest (reach.trans (D.call_progress k ω st r v)))

theorem LinesUp.wallets (same : D.LinesUp k i t dummy z out ω w A) :
    (D.publicInputs ω.1).wallets k i t dummy z out A = (snapshots D k ω w A).map labels :=
  SameMoves.releases same (Progress.refl _ _)

theorem LinesUp.given (same : D.LinesUp k i t dummy z out ω w A)
    {give : Bool → P.PK → Bool}
    (valid : ∀ x s, (x, s) ∈ snapshots D k ω w A → ∀ p ∈ s.held.map Prod.fst, give x p = true) :
    Public.Given (P := P) give ((D.publicInputs ω.1).wallets k i t dummy z out A) := by
  rw [same.wallets]
  intro x ps mem
  obtain ⟨⟨a, s⟩, h, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact valid a s h

end Proofs.BeeKEM.Security.Live.Data
