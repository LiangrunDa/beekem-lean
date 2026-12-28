module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK)

def table (sk : P.PK → P.SK) (S : Finset P.PK) (x : P.PK) := if x ∈ S then sk x else fill

def answer (sk : P.PK → P.SK) : Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot s) =>
    .inl (.snapshot {s with held := s.held.map fun x ↦ (x.1,sk x.1)})
  | _, y => y

def replay (sk : P.PK → P.SK) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop c => .stop c
  | .ask r next => .ask r fun y ↦ replay sk (next (answer sk r y))

def fixedTable (sk : P.PK → P.SK) (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ replay sk (A y)

theorem mapped (sk : P.PK → P.SK) (l : List P.PK) (b : Nat)
    (history xs : List P.PK) :
    let orig := l.map (fun x ↦ (x,sk x))
    let ks := history ++ orig.map Prod.fst
    orig.map (expose fill (known b ks)) =
      orig.map (fun x ↦ (x.1,table fill sk (known b (ks ++ xs)) x.1)) := by
  dsimp only
  simp only [List.map_map,Function.comp_def,List.map_id_fun',id_eq]
  apply List.map_congr_left
  intro x hx
  have seen : x ∈ history ++ l := List.mem_append_right _ hx
  dsimp only [table,expose]
  simp only [stable _ _ _ seen]
  split <;> rfl

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem via_table (st : Backend U Ω P) (r : Request U) (c : Bool) (b : Nat)
    (history xs : List P.PK) (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r c)).reply
    let ks := history ++ offered r y
    respond fill k b history r y =
      answer (table fill (D.keys st.1.1.seed).sk (known b (ks ++ xs))) r y := by
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change respond fill k b history (.compromise x) y =
      answer (table fill (D.keys st.1.1.seed).sk
        (known b ((history ++ offered (.compromise x) y) ++ xs))) (.compromise x) y
    dsimp only [y,respond,answer,offered]
    rw [List.take_of_length_le (D.snapshot_bound st.1.1 k x),← D.snapshot_project _ src]
    exact congrArg (fun l ↦ Sum.inl (Reply.snapshot
      { (D.publicInputs st.1.1.seed).snapshot st.1.1.project k x with held := l }))
        (mapped fill (D.keys st.1.1.seed).sk
          ((D.publicInputs st.1.1.seed).retained st.1.1.project k x) b history xs)
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
