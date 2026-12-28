module

public import Proofs.BeeKEM.Security.SessionExample
public import Proofs.BeeKEM.Security.Target

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open IdealSecret (Bits)
open SessionExample (Phase seen graph)

deriving instance DecidableEq for SessionExample.Phase

abbrev Reply (P : Suite) := Option P.PK × Option (Version P)

structure Data (Ω : Type) (P : Suite) (n : Nat) where
  initial : Ω → P.PK
  keys : Ω → Keys P
  tape : Ω → Tape P
  encode : P.SK ↪ Bits n

variable {Ω : Type} {P : Suite} {n : Nat}

def stepPublic (v : Version P) : Phase → Request Unit → Answer Phase (Reply P)
  | .ready, .create _ [] => ⟨.created, (none, none), 0, ∅, false⟩
  | .created, .update _ => ⟨.updated, (none, some v), 1, {1}, false⟩
  | s, _ => ⟨s, (none, none), 0, seen s, false⟩

def index (s : Phase) (_ : Unit) (ctr : Nat) : Option Nat :=
  if s = .updated ∧ ctr = 2 then some 1 else none

def lift (ω : Ω) (a : Answer Phase (Reply P)) : Answer (Ω × Phase) (Reply P) :=
  ⟨(ω, a.state), a.reply, a.op, a.seen, a.autoWin⟩

namespace Data

variable (D : Data Ω P n)

def tree (ω : Ω) : Tree Unit P := .createGroup () (D.initial ω)

def ops (ω : Ω) (_ : Nat) : Action Unit P := .update () (D.tape ω)

def net (ω : Ω) : Network Unit P where
  dag := graph
  creator := ()
  initial := D.initial ω
  msg i := (D.ops ω i).send (D.keys ω) (D.tree ω)

def patch (ω : Ω) : Patch P := ((D.tree ω).plan (D.keys ω) () (D.tape ω)).path

def layer (ω : Ω) : RealLayer P := RealLayer.ofPlan (D.tree ω) (D.keys ω) () (D.tape ω) 0

def version (ω : Ω) : Version P := (D.layer ω).version

def secret (ω : Ω) : Bits n := D.encode ((D.keys ω).sk ((D.tape ω).key 1))

theorem layer_count (ω : Ω) : (D.layer ω).count = 1 := rfl

theorem layer_peers (ω : Ω) : (D.layer ω).peers = [(D.tape ω).dummy 1] := rfl

theorem version_eq (ω : Ω) :
    let τ := D.tape ω
    let K := D.keys ω
    D.version ω = Version.wrap (τ.key 0) (K.sk (τ.key 0)) (τ.key 1) (K.sk (τ.key 1))
      [τ.dummy 1] (τ.coins 1) :=
  (D.layer ω).version_wrap

theorem patch_eq (ω : Ω) :
    D.patch ω = ⟨(D.tape ω).key 0, [D.version ω]⟩ := by
  rw [D.version_eq]
  rfl

theorem published (ω : Ω) :
    (D.net ω).msg 1 = .update () ⟨(D.tape ω).key 0, [D.version ω]⟩ [D.initial ω] := by
  rw [← D.patch_eq]
  rfl

def sample (ω : Ω) (s : Phase) : Sample Unit P where
  net := D.net ω
  keys := D.keys ω
  ops := D.ops ω
  seen := seen s
  closed := fun _ _ ↦ Finset.empty_subset _
  honest := by
    intro i _
    rw [show (D.net ω).dag.past i = ∅ from rfl, Network.start]
    exact ⟨⟨D.initial ω, rfl⟩, rfl⟩

def controller : Controller Unit Ω (Ω × Phase) (Reply P) P n where
  init _ ω := ((ω, .ready), (some (D.initial ω), none))
  step _ _ s r := lift s.1 (stepPublic (D.version s.1) s.2 r)
  sample s := D.sample s.1 s.2
  index s := index s.2
  encode := D.encode

theorem init (k : Nat) (ω : Ω) :
    D.controller.init k ω = ((ω, .ready), (some (D.initial ω), none)) := rfl

theorem step (k : Nat) (ξ ω : Ω) (s : Phase) (r : Request Unit) :
    D.controller.step k ξ (ω, s) r = lift ω (stepPublic (D.version ω) s r) := rfl

theorem step_update (k : Nat) (ξ ω : Ω) :
    D.controller.step k ξ (ω, .created) (.update ()) =
      ⟨(ω, .updated), (none, some (D.version ω)), 1, {1}, false⟩ := rfl

theorem index_eq (ω : Ω) (s : Phase) (u : Unit) (ctr : Nat) :
    D.controller.index (ω, s) u ctr = index s u ctr := rfl

theorem lookup (ω : Ω) (s : Phase) (u : Unit) (ctr : Nat) :
    D.controller.lookup (ω, s) u ctr =
      if s = .updated ∧ ctr = 2 then some (D.secret ω) else none := by
  by_cases h : s = .updated ∧ ctr = 2
  · rw [ite_eq_left h]
    obtain ⟨rfl, rfl⟩ := h
    cases u
    have read := Controller.update_read (D := D.controller) (s := ((ω, .updated), ∅))
      (u := ()) (ctr := 2) (i := 1) (τ := D.tape ω) (by simp) rfl
      (Finset.mem_singleton_self 1) rfl
    change D.controller.lookup (ω, .updated) () 2 =
      some (D.encode ((D.keys ω).sk ((D.tape ω).key ((D.net ω).materialize ∅).depth))) at read
    rw [Network.start] at read
    exact read
  · simp [Controller.lookup, D.index_eq, index, h]

theorem publishes : D.controller.Publishes where
  empty _ _ := rfl
  new := by
    rintro _ _ ⟨ω, s⟩ r nc nr
    clear nc nr
    cases s <;> cases r <;> try exact Keeps.refl _ _
    case ready.create _ xs => cases xs <;> exact Keeps.refl _ _
    case created.update =>
      intro a i hi
      obtain rfl := Finset.mem_singleton.mp (show i ∈ ({1} : View) from hi)
      exact .inr rfl

theorem appendOnly : D.controller.AppendOnly := by
  rintro _ _ ⟨ω, s⟩ r nc nr
  clear nc nr
  cases s with
  | ready | created => exact fun _ h ↦ (Finset.notMem_empty _ h).elim
  | updated => cases r <;> exact Controller.Retains.refl _

def trial (ω : Ω) : Trial P :=
  let τ := D.tape ω
  let K := D.keys ω
  ⟨P.share (τ.dummy 1) (K.sk (τ.key 0)), K.sk (τ.key 1), τ.coins 1 (τ.dummy 1)⟩

theorem calls (ω : Ω) (s : Phase) :
    (D.sample ω s).calls = if s = .updated then [D.trial ω] else [] := by
  cases s with
  | updated =>
    change (D.net ω).trials (D.keys ω) (D.ops ω) {1} = [D.trial ω]
    rw [Network.trials, Finset.sort_singleton, List.flatMap_cons,
      show (D.net ω).dag.past 1 = ∅ from rfl, Network.start]
    rfl
  | _ => simp [Sample.calls, sample, Network.trials, seen]

theorem correct (ω : Ω) (s : Phase) (ok : ∀ e ∈ (D.sample ω s).calls, e.ok) :
    (D.sample ω s).Correct :=
  Network.correctness (D.sample ω s).closed (D.sample ω s).honest (Network.ok_iff.mpr ok)

theorem correct_of_trial (ω : Ω) (s : Phase) (ok : (D.trial ω).ok) :
    (D.sample ω s).Correct := by
  apply D.correct
  rw [D.calls]
  split <;> simp [ok]

theorem historical_root (ω : Ω) :
    (((D.net ω).historical {1} 1).secret (D.keys ω)).map D.encode = some (D.secret ω) := by
  have hist := Network.historical_next (D.sample ω .updated).closed (D.sample ω .updated).honest
    (i := 1) (Finset.mem_singleton_self 1)
  change (D.net ω).historical {1} 1 =
    (D.ops ω 1).next (D.keys ω) ((D.net ω).materialize ∅) at hist
  rw [hist, Network.start]
  rfl

theorem delivery (ω : Ω) (ok : (D.trial ω).ok) :
    (D.net ω).Delivery (D.keys ω) {1} 1 () ((D.tape ω).key 1) := by
  have member : ((D.net ω).materialize ((D.net ω).dag.past 1)).Member () := by
    rw [show (D.net ω).dag.past 1 = ∅ from rfl, Network.start]
    exact ⟨D.initial ω, rfl⟩
  have delivered := (D.correct_of_trial ω .updated ok).updates 1
    (Finset.mem_singleton_self 1) () (D.tape ω) rfl () member
  change (D.net ω).Delivery (D.keys ω) {1} 1 ()
    ((D.tape ω).key ((D.net ω).materialize ∅).depth) at delivered
  rw [Network.start] at delivered
  exact delivered

theorem recover (ω : Ω) (ok : (D.trial ω).ok) :
    (D.net ω).recover {1} 1 () ((D.net ω).wallet (D.keys ω) {1} () .all) =
      some ((D.keys ω).sk ((D.tape ω).key 1)) :=
  (D.delivery ω ok).2.1

theorem recover_last (ω : Ω) (ok : (D.trial ω).ok) {k : Nat} (hk : 1 ≤ k) :
    (D.net ω).recover {1} 1 () ((D.net ω).wallet (D.keys ω) {1} () (.last k)) =
      some ((D.keys ω).sk ((D.tape ω).key 1)) := by
  apply (D.delivery ω ok).2.2 k 2
  · exact .inr ⟨1, Finset.mem_insert_self _ _, rfl, rfl⟩
  · have empty : (((D.net ω).issued {1} ()).filter (2 < ·)) = ∅ := by
      ext i
      simp [Network.issued]
      omega
    rw [empty, Finset.card_empty]
    exact hk

open SingleChallenge (Coins)

private theorem finish_seed (k : Nat) (ξ : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Controller.State Unit (Ω × Phase) × Nat)
    (a : Strategy Unit (Controller.Reply n (Reply P))) :
    (D.controller.source.game.finish k ξ w j st a).1.1.1 = st.1.1.1 := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    simp only [Game.finish]
    rw [ih]
    cases r <;> cases w j <;> rfl

theorem final_sample (A : Game.Player Unit (Controller.Reply n (Reply P))) (k : Nat)
    (w : Nat → Bool) (ξ : Coins Ω (Bits n)) :
    D.controller.final A k w ξ =
      D.sample ξ.1 (D.controller.source.game.finalState A k w ξ).1.1.2 := by
  let start := D.controller.source.game.init k ξ
  have keep : (D.controller.source.game.finalState A k w ξ).1.1.1 = ξ.1 :=
    D.finish_seed k ξ w 0 start.1 (A start.2)
  exact congrArg (fun ω ↦ D.sample ω (D.controller.source.game.finalState A k w ξ).1.1.2) keep

theorem final_ok (A : Game.Player Unit (Controller.Reply n (Reply P))) (k : Nat)
    (w : Nat → Bool) (ξ : Coins Ω (Bits n)) (ok : (D.trial ξ.1).ok) :
    ∀ e ∈ (D.controller.final A k w ξ).calls, e.ok := by
  rw [D.final_sample, D.calls]
  split <;> simp [ok]

theorem final_correct (A : Game.Player Unit (Controller.Reply n (Reply P))) (k : Nat)
    (w : Nat → Bool) (ξ : Coins Ω (Bits n)) (ok : (D.trial ξ.1).ok) :
    (D.controller.final A k w ξ).Correct := by
  rw [D.final_sample]
  exact D.correct_of_trial _ _ ok

end Data
end Proofs.BeeKEM.Security.OneSession
