module

public import Proofs.BeeKEM.Security.IdealSecret
public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security

open IdealSecret SingleChallenge

structure Controller (U Ω S R : Type) [DecidableEq U] (P : Suite) (n : Nat) where
  init : Nat → Ω → S × R
  step : Nat → Ω → S → Request U → Answer S R
  sample : S → Sample U P
  index : S → U → Nat → Option Nat
  encode : P.SK ↪ Bits n

namespace Controller

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}

abbrev State (U S : Type) := S × Finset (U × Nat)
abbrev Reply (n : Nat) (R : Type) := R ⊕ Option (Bits n)

variable (D : Controller U Ω S R P n)

def lookup (s : S) (u : U) (ctr : Nat) : Option (Bits n) :=
  let w := D.sample s
  (D.index s u ctr).bind fun i ↦
    if i ∈ w.seen ∧ (w.ops i).author = u then
      ((w.ops i).output w.keys (w.net.materialize (w.net.dag.past i))).map D.encode
    else none

def read (s : State U S) (u : U) (ctr : Nat) : Option (Bits n) :=
  if (u, ctr) ∈ s.2 then none else D.lookup s.1 u ctr

def fetch (s : State U S) (u : U) (ctr : Nat) : Answer (State U S) (Option (Bits n)) :=
  let y := D.read s u ctr
  let used := if y.isSome then insert (u, ctr) s.2 else s.2
  ⟨(s.1, used), y, (D.index s.1 u ctr).getD 0, (D.sample s.1).seen, false⟩

def ordinary (k : Nat) (ω : Ω) (s : State U S) (req : Request U) :
    Answer (State U S) (Reply n R) :=
  match req with
  | .reveal u ctr =>
    let a := D.fetch s u ctr
    ⟨a.state, .inr a.reply, a.op, a.seen, a.autoWin⟩
  | r =>
    let a := D.step k ω s.1 r
    ⟨(a.state, s.2), .inl a.reply, a.op, a.seen, a.autoWin⟩

def source : Source U Ω (State U S) (Reply n R) (Bits n) where
  init k ω := let a := D.init k ω; ((a.1, ∅), .inl a.2)
  graph s := (D.sample s.1).net.dag
  ordinary := D.ordinary
  challenge _ _ := D.fetch
  encode := Sum.inr

variable {D} {s : State U S} {u : U} {ctr i j k : Nat} {secret : Bits n}

theorem read_iff :
    D.read s u ctr = some secret ↔
    let w := D.sample s.1
    (u, ctr) ∉ s.2 ∧ ∃ i τ, D.index s.1 u ctr = some i ∧ i ∈ w.seen ∧
      w.ops i = .update u τ ∧
      D.encode (w.keys.sk (τ.key (w.net.materialize (w.net.dag.past i)).depth)) = secret := by
  dsimp only
  constructor
  · intro got
    unfold read at got
    split at got
    · contradiction
    rename_i fresh
    refine ⟨fresh, ?_⟩
    unfold lookup at got
    dsimp only at got
    cases idx : D.index s.1 u ctr with
    | none => simp [idx] at got
    | some i =>
      simp only [idx, Option.bind_some] at got
      split at got
      · rename_i valid
        obtain ⟨hi, owner⟩ := valid
        cases eq : (D.sample s.1).ops i with
        | update a τ =>
          rw [eq, Action.author] at owner
          subst a
          exact ⟨i, τ, rfl, hi, eq, by simpa [eq, Action.output] using got⟩
        | _ => simp [eq, Action.output] at got
      · contradiction
  · rintro ⟨fresh, i, τ, idx, hi, eq, rfl⟩
    simp [read, fresh, lookup, idx, hi, eq, Action.author, Action.output]

theorem update_read (fresh : (u, ctr) ∉ s.2) (idx : D.index s.1 u ctr = some i)
    (hi : i ∈ (D.sample s.1).seen) {τ : Tape P}
    (up : (D.sample s.1).ops i = .update u τ) :
    let w := D.sample s.1
    D.read s u ctr =
      some (D.encode (w.keys.sk (τ.key (w.net.materialize (w.net.dag.past i)).depth))) :=
  read_iff.mpr ⟨fresh, i, τ, idx, hi, up, rfl⟩

theorem read_historical (got : D.read s u ctr = some secret) :
    let w := D.sample s.1
    ∃ i ∈ w.seen, D.index s.1 u ctr = some i ∧
      ((w.net.historical w.seen i).secret w.keys).map D.encode = some secret := by
  obtain ⟨_, i, τ, idx, hi, up, rfl⟩ := read_iff.mp got
  let w := D.sample s.1
  refine ⟨i, hi, idx, ?_⟩
  rw [Network.historical_next w.closed w.honest hi, Action.secret_next (w.honest i hi).1,
    up]
  rfl

theorem fetch_mono (D : Controller U Ω S R P n) (s : State U S) (u : U) (ctr : Nat) :
    s.2 ⊆ (D.fetch s u ctr).state.2 := by
  simp only [fetch]
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem fetch_used (got : D.read s u ctr = some secret) :
    (u, ctr) ∈ (D.fetch s u ctr).state.2 := by simp [fetch, got]

theorem read_spent (D : Controller U Ω S R P n) (spent : (u, ctr) ∈ s.2) :
    D.read s u ctr = none := ite_eq_left spent

variable (D) (k : Nat) (w : Coins Ω (Bits n)) (s : State U S) (j : Nat)

def transition (r : Request U) (bit : Bool) :=
  D.source.game.call k w (s, j) r (if r.cost = 0 then none else some bit)

theorem challenge (u : U) (ctr : Nat) (b : Bool) :
    let a := D.transition k w s j (.challenge u ctr) b
    a.state = ((D.fetch s u ctr).state, j+1) ∧
    a.reply = .inr ((D.read s u ctr).map fun real ↦ if b then real else w.2 j) := by
  cases b
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change Sum.inr (D.read s u ctr) = _
    cases D.read s u ctr <;> rfl

theorem reveal (u : U) (ctr : Nat) (b : Bool) :
    let a := D.transition k w s j (.reveal u ctr) b
    a.state = ((D.fetch s u ctr).state, j) ∧ a.reply = .inr (D.read s u ctr) :=
  ⟨rfl, rfl⟩

theorem monotone (r : Request U) (b : Bool) :
    s.2 ⊆ (D.transition k w s j r b).state.1.2 := by
  cases r with
  | challenge u c =>
    rw [(D.challenge k w s j u c b).1]
    exact fetch_mono _ _ _ _
  | reveal u c => exact fetch_mono _ _ _ _
  | _ => exact Finset.Subset.refl _

def Step (D : Controller U Ω S R P n) (a b : State U S) : Prop :=
  ∃ k w j r bit, (D.transition k w a j r bit).state.1 = b

variable {D s} {t : State U S}

theorem spent_forever (got : D.read s u ctr = some secret)
    (later : Relation.ReflTransGen D.Step (D.fetch s u ctr).state t) :
    D.read t u ctr = none := by
  apply D.read_spent
  induction later with
  | refl => exact fetch_used got
  | tail _ step ih =>
    obtain ⟨k, w, j, r, bit, rfl⟩ := step
    exact D.monotone _ _ _ _ r bit ih

end Controller
end Proofs.BeeKEM.Security
