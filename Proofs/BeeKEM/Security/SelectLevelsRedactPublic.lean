module

public import Proofs.BeeKEM.Security.SelectLevelsRedactList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def publicKeys (pki : U → P.PK) (k : Nat) (g : Veil.Cache U P) (x : U) : List P.PK :=
  let pending := [pki x].take k
  match g with
  | none => pending
  | some t =>
    if t.net.issued (t.inbox x) x = ∅ then pending
    else t.net.archive (t.inbox x) x (.last k)

theorem published (D : Data U Ω P n) (s : Live.State U Ω P) (k : Nat) (x : U)
    (src : D.Sourced s) :
    publicKeys (D.initial s.seed) k s.project x = (D.snapshot s k x).held.map Prod.fst := by
  rw [← D.snapshot_project s src k x]
  have same : publicKeys (D.initial s.seed) k s.project x =
      (D.publicInputs s.seed).retained s.project k x := by
    cases s.project <;> rfl
  rw [same]
  change (D.publicInputs s.seed).retained s.project k x =
    (((D.publicInputs s.seed).retained s.project k x).map
      (fun p ↦ (p,(D.keys s.seed).sk p))).map Prod.fst
  simp [List.map_map,Function.comp_def]

variable (fill : P.SK) (k : Nat)

def rebuild (hello : Response U P n) (g : Veil.Cache U P) :
    Request U → Response U P n → Response U P n
  | .compromise x, .inl (.snapshot s) =>
    match hello with
    | .inl (.ready pki) =>
      let ks := publicKeys pki k g x
      .inl (.snapshot {s with held := restore fill k ks s.held})
    | _ => .inl (.snapshot s)
  | _, y => y

theorem record_trim (p : Veil.Plan U) (d : Nat) (g : Veil.Cache U P)
    (r : Request U) (y : Response U P n) :
    Veil.record g r (Veil.trim p d r y) = Veil.record g r y := by
  cases r with
  | compromise =>
    rcases y with y|_
    · cases y <;> cases g <;> rfl
    · rfl
  | _ => rfl

theorem one (p : Veil.Plan U) (d : Nat) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (st : Backend U Ω P) (r : Request U) (b : Bool)
    (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project r
      (Veil.trim p d r y) = deliver fill p d r y := by
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project
      (.compromise x) (Veil.trim p d (.compromise x) y) = deliver fill p d (.compromise x) y
    dsimp only [y,Veil.trim,rebuild,deliver]
    rw [published _ _ _ _ src,restored _ _ _ (D.snapshot_bound st.1.1 k x)]
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
