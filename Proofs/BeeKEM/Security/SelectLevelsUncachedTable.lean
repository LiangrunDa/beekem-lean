module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def fetch (t : P.PK → P.SK) (l : List P.PK) (e : P.PK × P.SK) :=
  if e.1 ∈ l then e else (e.1,t e.1)

def answer (t : P.PK → P.SK) (l : List P.PK) :
    Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot s) =>
    .inl (.snapshot {s with held := s.held.map (fetch t l)})
  | _, y => y

def replay (t : P.PK → P.SK) (c : Nat) (l : List P.PK) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop v => .stop v
  | .ask r next =>
    .ask r fun y ↦ replay t c (Collect.advance c l r y) (next (answer t l r y))

def fixedTable (t : P.PK → P.SK) (c : Nat) (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ replay t c [] (A y)

variable (fill : P.SK)

theorem mapped (sk : P.PK → P.SK) (ps : List P.PK) (b : Nat)
    (l history xs : List P.PK) :
    let orig := ps.map (fun x ↦ (x,sk x))
    let ks := history ++ missing l (orig.map Prod.fst)
    orig.map (FirstKey.expose fill (l.toFinset ∪ FirstKey.known b ks)) =
      orig.map (fetch (FirstKey.table fill sk (FirstKey.known b (ks ++ xs))) l) := by
  dsimp only
  simp only [List.map_map,Function.comp_def,List.map_id_fun',id_eq]
  apply List.map_congr_left
  intro x hx
  by_cases hit : x ∈ l
  · simp [fetch,FirstKey.expose,hit]
  have seen : x ∈ history ++ missing l ps :=
    List.mem_append_right _ (mem_missing.mpr ⟨hx,hit⟩)
  simp only [fetch,FirstKey.table,FirstKey.expose,Finset.mem_union,List.mem_toFinset,
    hit,false_or,ite_false,FirstKey.stable _ _ _ seen]
  split <;> rfl

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem via_table (st : Backend U Ω P) (r : Request U) (u : Bool) (b : Nat)
    (l history xs : List P.PK) (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r u)).reply
    let ks := history ++ missing l (FirstKey.offered r y)
    respond fill k b l history r y =
      answer (FirstKey.table fill (D.keys st.1.1.seed).sk (FirstKey.known b (ks ++ xs))) l r y := by
  cases r with
  | compromise x =>
    let y : Response U P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change respond fill k b l history (.compromise x) y =
      answer (FirstKey.table fill (D.keys st.1.1.seed).sk
        (FirstKey.known b ((history ++ missing l (FirstKey.offered (.compromise x) y)) ++ xs))) l
        (.compromise x) y
    dsimp only [y,respond,answer,FirstKey.offered]
    rw [List.take_of_length_le (D.snapshot_bound st.1.1 k x),← D.snapshot_project _ src]
    exact congrArg (fun v ↦ Sum.inl (Reply.snapshot
      { (D.publicInputs st.1.1.seed).snapshot st.1.1.project k x with held := v }))
        (mapped fill (D.keys st.1.1.seed).sk
          ((D.publicInputs st.1.1.seed).retained st.1.1.project k x) b l history xs)
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
