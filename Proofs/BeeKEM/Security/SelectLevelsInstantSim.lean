module

public import Proofs.BeeKEM.Security.SelectLevelsInstantRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) {p : Rule U} {a : Option U}

theorem kept {r : Request U} {next : Response U P n → Strategy U (Response U P n)}
    (ok : Ready p a (.ask r next)) (st : Backend U Ω P) (b : Bool) :
    let y := ((D.derived f).game.call 1 ω st r (resulting r b)).reply
    next (Redact.deliver fill (plan a) 0 r y) = next y := by
  cases r with
  | compromise x =>
    let s := D.snapshot st.1.1 1 x
    change next (.inl (.snapshot {s with held := Redact.cover fill (plan a 0 x).value s.held})) = next (.inl (.snapshot s))
    cases a with
    | none =>
      rw [Ready] at ok
      exact ok.2.1 rfl x rfl s _ (Redact.keys _ _ _)
    | some u =>
      rw [Redact.finished fill (plan (some u) 0 x).value s.held (D.snapshot_bound st.1.1 1 x)]
  | _ => rfl

theorem simulate (j : Nat) (st : Backend U Ω P) {s : Strategy U (Response U P n)}
    (ok : Ready p a s) (src : D.Sourced st.1.1) :
    let G := (D.derived f).game
    let hello : Response U P n := .inl (.ready (D.initial st.1.1.seed))
    let c := st.1.1.project
    let t := route p a c (Redact.extend fill 1 hello c s)
    Veil.Aligned (G.execute 1 ω w j st t) (G.execute 1 ω w j st s) := by
  induction s generalizing a j st with
  | stop => exact ⟨rfl,⟨fun _ _ ↦ .rfl,fun _ _ _ h ↦ h,fun _ _ h ↦ h⟩,rfl,rfl⟩
  | ask r next ih =>
    let ans := (D.derived f).game.call 1 ω st r (resulting r (w j))
    let real := send a r
    let alt := (D.derived f).game.call 1 ω st real (resulting real (w j))
    have move : D.Progress st.1.1 ans.state.1.1 := by
      dsimp only [ans,resulting]
      rw [(D.derived_step f 1 ω st r (w j)).1]
      exact D.call_progress 1 ω st r _
    have probes : pending p r alt.reply = pending p r ans.reply := by
      cases r <;> rfl
    have deliver := kept fill D f ω ok st (w j)
    rw [Ready] at ok
    obtain ⟨state,auto,eq,sub⟩ := Veil.same D f 1 ω st r (w j) (plan a) 0
    have h := Veil.keep D f 1 ω st r (w j) (plan a) 0 src
    have read := Redact.one fill 1 (plan a) 0 D f ω st r (w j) src
    have log := Veil.call D f 1 ω st r (w j) src
    have tail := ih ans.reply (a := pending p r ans.reply) (j+r.cost) ans.state
      (ok.2.2 _) (move.sourced src)
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [ans,alt,real,send,resulting] at tail probes deliver state eq h read log
    dsimp only [Redact.extend,route,Game.execute,send,answer,resulting]
    refine Veil.Aligned.record ?_ auto sub
    rw [probes,state,eq,h,Veil.cost,Redact.record_trim,log,read,deliver]
    exact tail

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
