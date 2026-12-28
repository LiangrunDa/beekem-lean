module

public import Proofs.BeeKEM.Security.LiveSeriesAccess
public import Proofs.BeeKEM.Security.LiveOpenAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {Ω : Type} {n q k m : Nat} {u : Bool} {tail : Fork.Tail P n}

def beforeUpdate (early : Bool) : Request Bool → Bool
  | .update _ => false
  | _ => early

def InTime (u early : Bool) : Request Bool → Prop
  | .compromise x => x = u ∧ early = true
  | _ => True

def Timed (u early : Bool) : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => InTime u early r ∧ ∀ z, Timed u (beforeUpdate early r) (next z)

structure Early (u : Bool) (tail : Fork.Tail P n) : Prop where
  policy : PolicyOpen tail
  sole : Sole u (player tail)
  timed : ∀ h, Timed u true (tail h)

variable {I : Public.Inputs Bool P} {s : Public.State Bool P} {early : Bool}

theorem before_rank {r : Request Bool} (ok : AllowOpen r)
    (start : early = true → Public.boundary s.1 ≤ 2)
    (still : beforeUpdate early r = true) :
    Public.boundary (I.plain k s r).state.1 ≤ 2 := by
  cases r with
  | update => contradiction
  | deliver a c x =>
    have le := start still
    change Public.boundary (I.process k s.1 (.deliver a c x)).state ≤ 2
    cases e : s.1 with
    | none => exact Nat.le_succ 1
    | some g =>
      rw [e] at le
      exact (g.deliver_rank a c x).trans_le le
  | compromise | challenge | reveal => exact start still
  | _ => contradiction

theorem Timed.checks {a : Strategy Bool (Pair.Response P n)} (time : Timed u early a)
    (ok : AdmissibleOpen a) (start : early = true → Public.boundary s.1 ≤ 2) :
    Checks I k u m s a := by
  induction a generalizing early s with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨?_, fun y ↦ ih y (time.2 y) (ok.2 y) (before_rank ok.1 start)⟩
    cases r with
    | compromise x =>
      obtain ⟨rfl, first⟩ := time.1
      intro g here
      have le := start first
      rw [here] at le
      exact access_initial k m x g le
    | _ => trivial

theorem Early.permits (ok : Early u tail) (I : Public.Inputs Bool P) (k m : Nat) :
    Permits I k u m tail :=
  fun h ↦ (ok.timed h).checks (ok.policy h) (fun _ ↦ le_rfl)

theorem early_bounded (D : Data Bool Ω P n) (ω : Ω) (k m : Nat)
    (ok : Early u tail) (queries : Game.QueryBound (player tail) q) :
    (D.publicInputs ω).OpenMulti k (player tail)
      (fun p ↦ roots (D.initial ω) (personal D ω) p ∧ p.op ≤ q)
      (Available (D.initial ω) (personal D ω) q u m) :=
  access_bounded D ω k u m ok.policy queries (ok.permits _ _ _)

def initialSnapshot (guess : Fork.Judge P n) : Fork.Tail P n :=
  fun h ↦
    .ask (.compromise false) fun wallet ↦
    .ask (.update false) fun changed ↦
    .ask (.challenge false 3) fun key ↦
    .stop (guess (h ++ [wallet, changed, key]))

theorem initialSnapshot_early (guess : Fork.Judge P n) : Early false (initialSnapshot guess) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦
      ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨rfl, fun _ ↦ trivial⟩⟩⟩⟩⟩⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩⟩

theorem initialSnapshot_bound (guess : Fork.Judge P n) :
    Game.QueryBound (player (initialSnapshot guess)) 6 :=
  query_bound (q := 3) fun _ _ _ _ ↦ trivial

end Proofs.BeeKEM.Security.Live.Series
