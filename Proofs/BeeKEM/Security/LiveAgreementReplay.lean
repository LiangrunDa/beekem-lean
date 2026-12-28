module

public import Proofs.BeeKEM.Security.LiveAgreementStable
public import Proofs.BeeKEM.Security.PhaseTrafficFrontierPrefix
public import Proofs.BeeKEM.Security.GeneralCutReceipt
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open List IdealSecret SingleChallenge Phase.Learning
open Wide.Select.Common.Pack
open Phase.Traffic.Bands (truncate run_take)

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P)))

def replay (qs : List (Query U)) : DAG :=
  Journal.decode (Journal.key qs)

theorem replay_finish (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (w : Nat → Bool) (y : Nat → Bits n)
    (s : Public.State U P) (j : Nat) (p : Phase.Play U P n) (ok : Journal.Ready s) :
    let t := Journey.finish I k out w y s j p
    t.dag = Syntax.dag ((Journal.key t.log).foldl Journal.read (Journal.trim (Syntax.state s))) := by
  induction p generalizing s j with
  | stop =>
    change Public.graph s = Syntax.dag (Journal.trim (Syntax.state s))
    rw [Journal.trim_dag ok.canonical,Syntax.dag_project]
  | ask r next ih =>
    rw [Journey.finish]
    dsimp only [Transcript.record]
    rw [Journal.fold_step I k ok r]
    exact ih _ _ _ (Journal.forward I k ok r).1

theorem replay_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    t.dag = replay t.log := by
  change (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).dag =
    replay (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log
  rw [Journey.derived]
  exact replay_finish _ _ _ _ _ _ _ _ Journal.begin_state

theorem replay_log :
    let t := D.controller.source.game.run A k w ω
    t.dag = replay t.log := by
  rw [← D.original]
  exact replay_derived D k ω w A _

variable {front qs : List (Query U)} {g d : DAG} {y z : Sample U P}

theorem generated_eq (ok : Roster.Aligned y g qs) : generated qs = y.seen := by
  ext i
  rw [mem_generated]
  constructor
  · rintro ⟨pos,e,mem⟩
    exact ((ok.records i pos e).mp mem).1
  intro hi
  exact ⟨ok.positive i hi,_,(ok.records i (ok.positive i hi) _).mpr ⟨hi,rfl⟩⟩

theorem stable_of_extends (first : Roster.Aligned y g front) (last : Roster.Aligned z d qs)
    (ext : Extends y z) (pr : front <+: qs)
    (leak : ∀ x s, Query.compromise x s ∈ front → s ⊆ y.seen)
    (challenge : ∀ u c i, Query.challenge u c i ∈ front → 0 < i → i ∈ y.seen) :
    StableLog g d front qs := by
  rw [← first.graph,← last.graph]
  constructor
  · exact pr
  · rw [generated_eq first]; exact first.positive
  · rw [generated_eq first]; exact fun i hi ↦ (ext.past i hi).symm
  · rw [generated_eq first]
    intro i hi
    rw [ext.past _ hi]
    exact y.closed i hi
  · rw [generated_eq first]
    intro i hi e mem
    have pos := first.positive i hi
    have eq := ((last.records i pos e).mp mem).2
    rw [ext.op i hi] at eq
    exact (first.records i pos e).mpr ⟨hi,eq⟩
  · rw [generated_eq first]; exact leak
  · rw [generated_eq first]; exact challenge

theorem challenge_finish (j : Nat) (st : Archive.Machine U Ω P)
    (a : Strategy U (Archive.Response U P n)) {u : U} {c i : Nat}
    (asked : Query.challenge u c i ∈ (D.controller.source.game.execute k ω w j st a).log)
    (pos : 0 < i) :
    i ∈ (D.sample (D.controller.source.game.finish k ω w j st a).1.1).seen := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    let ans := Archive.answerAt D k ω w j st r
    rcases List.mem_cons.mp asked with now | tail
    · have idx := (Archive.challenge_result D k ω w j st now pos).2
      exact (D.finish_progress k ω w j st (.ask r next)).extendsSample.retained _
        (D.resolves _ idx).1 |>.1
    exact ih ans.reply _ _ tail

theorem challenge_seen {u : U} {c i : Nat}
    (asked : Query.challenge u c i ∈ (D.controller.source.game.run A k w ω).log)
    (pos : 0 < i) : i ∈ (D.controller.final A k w ω).seen :=
  challenge_finish D k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2) asked pos

theorem truncate_progress (j : Nat) (st : Archive.Machine U Ω P)
    (a : Strategy U (Archive.Response U P n)) (l : Nat) :
    let G := D.controller.source.game
    D.Progress (G.finish k ω w j st (truncate a l)).1.1 (G.finish k ω w j st a).1.1 := by
  induction l generalizing a j st with
  | zero => rw [truncate]; exact D.finish_progress k ω w j st a
  | succ l ih =>
    cases a with
    | stop => exact Data.Progress.refl _ _
    | ask r next =>
      dsimp only [truncate,Game.finish]
      exact ih _ _ _

theorem stable_take (l : Nat) :
    let t := D.controller.source.game.run A k w ω
    StableLog (replay (t.log.take l)) t.dag (t.log.take l) t.log := by
  intro t
  let B := fun b ↦ truncate (A b) l
  have tr := run_take D.controller.source.game A k ω w l
  change (D.controller.source.game.run B k w ω).log = t.log.take l at tr
  have h : Extends (D.controller.final B k w ω) (D.controller.final A k w ω) :=
    (truncate_progress D k ω w 0 (D.controller.source.game.init k ω).1
      (A (D.controller.source.game.init k ω).2) l).extendsSample
  rw [← tr,← replay_log D k ω w B]
  refine stable_of_extends (Roster.aligned D k ω w B) (Roster.aligned D k ω w A) h ?_
    (fun _ _ leak ↦ (Archive.view_of_compromise D k ω w B leak).1)
    (fun _ _ _ asked ↦ challenge_seen D k ω w B asked)
  rw [tr]
  exact List.take_prefix _ _

theorem stable_log (pr : front <+: (D.controller.source.game.run A k w ω).log) :
    let t := D.controller.source.game.run A k w ω
    StableLog (replay front) t.dag front t.log := by
  have kept := stable_take D k ω w A front.length
  dsimp only at kept
  obtain ⟨tail,eq⟩ := pr
  have cut : (D.controller.source.game.run A k w ω).log.take front.length = front := by
    rw [← eq,List.take_left]
  rwa [cut] at kept

theorem stable_log_derived (f : Transform Ω n)
    (pr : front <+: ((D.derived f).game.run A k w ω).log) :
    let t := (D.derived f).game.run A k w ω
    StableLog (replay front) t.dag front t.log := by
  rw [Data.adapt_run] at pr ⊢
  exact stable_log D k ω w _ pr

theorem stable_two {Ω' : Type} {P' : Suite} {n' : Nat}
    (D' : Data U Ω' P' n') (f' : Transform Ω' n') (k' : Nat)
    (ω' : Coins Ω' (Bits n')) (w' : Nat → Bool)
    (B : Game.Player U (Controller.Reply n' (Reply U P'))) (f : Transform Ω n)
    (pr : ((D'.derived f').game.run B k' w' ω').log <+: ((D.derived f).game.run A k w ω).log) :
    let b := (D'.derived f').game.run B k' w' ω'
    let t := (D.derived f).game.run A k w ω
    StableLog b.dag t.dag b.log t.log := by
  dsimp only
  rw [replay_derived D' k' ω' w' B f']
  exact stable_log_derived D k ω w A f pr

theorem stable_of_prefix (B : Game.Player U (Controller.Reply n (Reply U P)))
    (A : Game.Player U (Controller.Reply n (Reply U P)))
    (pr : (D.controller.source.game.run B k w ω).log <+: (D.controller.source.game.run A k w ω).log) :
    let b := D.controller.source.game.run B k w ω
    let t := D.controller.source.game.run A k w ω
    StableLog b.dag t.dag b.log t.log := by
  dsimp only
  rw [replay_log D k ω w B]
  exact stable_log D k ω w A pr

theorem stable_derived_of_prefix (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (B A : Game.Player U (Controller.Reply n (Reply U P)))
    (pr : ((D.derived f).game.run B k w ω).log <+: ((D.derived f).game.run A k w ω).log) :
    let b := (D.derived f).game.run B k w ω
    let t := (D.derived f).game.run A k w ω
    StableLog b.dag t.dag b.log t.log :=
  stable_two D k ω w A D f k ω w B f pr

end Proofs.BeeKEM.Security.Live.Agreement
