module

public import Proofs.BeeKEM.Security.GeneralSelectRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat}

inductive Event (U : Type) where
  | add (a x : U)
  | remove (a x : U)
  | update (a : U)
deriving DecidableEq

def erase : Action U P → Event U
  | .add a x _ => .add a x
  | .remove a x => .remove a x
  | .update a _ => .update a

def item : Query U → Option (Nat × Event U)
  | .add a x i => some (i, .add a x)
  | .remove a x i => some (i, .remove a x)
  | .update a i => some (i, .update a)
  | _ => none

def events (qs : List (Query U)) : List (Nat × Event U) := qs.filterMap item

theorem emitted {r : Query U} {i : Nat} {msg : Message U P} (visible : Published i r msg) :
    ∃ e, item r = some (i,e) := by
  cases msg with
  | add | remove =>
    obtain ⟨_, rfl⟩ := visible
    exact ⟨_, rfl⟩
  | update =>
    rw [Published] at visible
    subst r
    exact ⟨_, rfl⟩

variable [DecidableEq U] {y z : Sample U P} {p : Option (Nat × Event U)}

def Matches (y : Sample U P) : Option (Nat × Event U) → Prop
  | none => True
  | some (i,e) => i = 0 ∨ i ∈ y.seen ∧ erase (y.ops i) = e

theorem Matches.later (h : Matches y p) (later : Extends y z) : Matches z p := by
  rcases p with _ | ⟨i,e⟩
  · trivial
  rcases h with zero | ⟨mem, eq⟩
  · exact .inl zero
  · exact .inr ⟨(later.retained _ mem).1, (congrArg erase (later.op _ mem)).trans eq⟩

structure Aligned (y : Sample U P) (g : DAG) (qs : List (Query U)) : Prop where
  graph : y.net.dag = g
  positive : ∀ i ∈ y.seen, 0 < i
  records : ∀ i, 0 < i → ∀ e, (i,e) ∈ events qs ↔ i ∈ y.seen ∧ erase (y.ops i) = e

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem transition (s : State U Ω P) (r : Request U) :
    let a := (D.transition k s r).answer
    Matches (D.sample a.state) (item (r.record a)) := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | add | remove | update => exact .inl rfl
    | _ => trivial
  · cases r with
    | add a x =>
      dsimp only
      erw [Data.transition, Data.issue]
      split
      · right
        let op := Action.add a x (D.initial seed x)
        change g.rank ∈ insert g.rank g.whole.seen ∧ erase (g.actions op g.rank) = .add a x
        rw [g.actions_new]
        exact ⟨Finset.mem_insert_self .., rfl⟩
      · exact .inl rfl
    | remove a x =>
      dsimp only
      erw [Data.transition, Data.issue]
      split
      · right
        change g.rank ∈ insert g.rank g.whole.seen ∧
          erase (g.actions (.remove a x) g.rank) = .remove a x
        rw [g.actions_new]
        exact ⟨Finset.mem_insert_self .., rfl⟩
      · exact .inl rfl
    | update a =>
      dsimp only
      erw [Data.transition, Data.issue]
      split
      · right
        let op := Action.update a (D.tape seed a g.rank)
        change g.rank ∈ insert g.rank g.whole.seen ∧ erase (g.actions op g.rank) = .update a
        rw [g.actions_new]
        exact ⟨Finset.mem_insert_self .., rfl⟩
      · exact .inl rfl
    | _ => trivial

theorem call (st : Archive.Machine U Ω P) (r : Request U) (v : Option Bool) :
    let a := D.controller.source.game.call k ω st r v
    Matches (D.sample a.state.1.1) (item (r.record a)) := by
  cases r with
  | add a x => rcases v with _ | (_ | _) <;> exact transition D k st.1.1 (.add a x)
  | remove a x => rcases v with _ | (_ | _) <;> exact transition D k st.1.1 (.remove a x)
  | update a => rcases v with _ | (_ | _) <;> exact transition D k st.1.1 (.update a)
  | _ => trivial

theorem execute (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n)) :
    let y := D.sample (D.controller.source.game.finish k ω w j st a).1.1
    ∀ r ∈ (D.controller.source.game.execute k ω w j st a).log, Matches y (item r) := by
  induction a generalizing j st with
  | stop => exact fun _ h ↦ False.elim (List.not_mem_nil h)
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have after := D.finish_progress k ω w (j + r.cost) ans.state (next ans.reply)
    intro y u hu
    rcases List.mem_cons.mp hu with first | later
    · change u = r.record ans at first
      subst u
      exact (call D k ω st r v).later after.extendsSample
    · exact ih ans.reply (j+r.cost) ans.state u later

variable (A : Game.Player U (Archive.Response U P n))

theorem aligned :
    let t := D.controller.source.game.run A k w ω
    Aligned (D.controller.final A k w ω) t.dag t.log := by
  let start := D.controller.source.game.init k ω
  intro t
  have exactLog : ∀ i, 0 < i → ∀ e, (i,e) ∈ events t.log →
      i ∈ (D.controller.final A k w ω).seen ∧ erase ((D.controller.final A k w ω).ops i) = e := by
    intro i pos e mem
    obtain ⟨r, used, entry⟩ := List.mem_filterMap.mp mem
    have precise := execute D k ω w 0 start.1 (A start.2) r used
    rw [entry, Matches] at precise
    exact precise.resolve_left pos.ne'
  refine ⟨D.controller.final_graph A k w ω, fun _ h ↦ (D.numbered.present _ _ h).1, ?_⟩
  intro i pos e
  refine ⟨exactLog i pos e, ?_⟩
  rintro ⟨hi, rfl⟩
  rcases D.publishes.trace k ω w 0 start.1 (A start.2) i hi with ⟨old, _⟩ | ⟨r, mem, made⟩
  · exact (Finset.notMem_empty _ old).elim
  · obtain ⟨ev, eq⟩ := emitted made
    have used : (i,ev) ∈ events t.log := List.mem_filterMap.mpr ⟨r, mem, eq⟩
    rw [(exactLog i pos ev used).2]
    exact used

theorem aligned_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    Aligned (D.derivedFinal f A k w ω) t.dag t.log := by
  rw [Data.adapt_run, Data.adapt_final]
  exact aligned D k ω w _

end Proofs.BeeKEM.Security.Live.Roster
