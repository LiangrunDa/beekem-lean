module

public import Proofs.BeeKEM.Security.SelectLevelsCollectBag

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat)

theorem same_probe (v : Observe.State U) (r : Request U) (y : Response U P n) :
    probe c r (Narrow.deliver fill c 1 v r y) = probe c r y := by
  cases r <;> rfl

theorem same_keys (t : P.PK → P.SK) (v : Observe.State U) (r : Request U) (y : Response U P n) :
    FirstKey.answer t r (Narrow.deliver fill c 1 v r y) = FirstKey.answer t r y := by
  cases r with
  | compromise x =>
    rcases y with y|_
    · cases y with
      | snapshot z =>
        have h := congrArg (List.map (fun p ↦ (p,t p)))
          (Redact.keys fill (Narrow.width c 1 v x z) z.held)
        rw [List.map_map,List.map_map] at h
        exact congrArg (fun l ↦ Sum.inl (Reply.snapshot {z with held := l})) h
      | _ => rfl
    · rfl
  | _ => rfl

theorem mapped (sk : P.PK → P.SK) (l ps : List P.PK) :
    let pairs := ps.map fun x ↦ (x,sk x)
    pairs.map (fun x ↦ (x.1,cached fill (book sk l) x.1)) =
      pairs.map (FirstKey.expose fill l.toFinset) := by
  simp only [recalled,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p _
  dsimp only [FirstKey.table,FirstKey.expose]
  split <;> rfl

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem one (st : Backend U Ω P) (v : Observe.State U) (r : Request U) (b : Bool)
    (l : List P.PK) (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    FirstKey.answer (cached fill (book (D.keys st.1.1.seed).sk l)) r
      (Narrow.deliver fill c 1 v r y) = masked fill l r y := by
  dsimp only
  rw [same_keys]
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change FirstKey.answer _ (.compromise x) y = masked fill l (.compromise x) y
    dsimp only [y,FirstKey.answer,masked]
    rw [← D.snapshot_project _ src]
    exact congrArg (fun l ↦ Sum.inl (Reply.snapshot
      { (D.publicInputs st.1.1.seed).snapshot st.1.1.project k x with held := l }))
        (mapped fill (D.keys st.1.1.seed).sk l
          ((D.publicInputs st.1.1.seed).retained st.1.1.project k x))
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
