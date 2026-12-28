module

public import Proofs.BeeKEM.Security.LiveMonitorPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Monitor.Policy

open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {U R X σ : Type} (F : Policy U R X) (b : Bool) (C : Actor U R σ)

abbrev State (X σ : Type) := Nat × X × σ

def decideNext (s : X) : Nat → Bool ⊕ Request U → Tick (Bool ⊕ Request U)
  | 0, v => ⟨v,2⟩
  | _+1, .inl v => ⟨.inl v,2⟩
  | _+1, .inr r =>
    let a := F.allow s r
    ⟨if a.value then .inr r else .inl b,a.steps+4⟩

def update (s : X) (y : R) : Bool ⊕ Request U → Tick X
  | .inl _ => ⟨s,1⟩
  | .inr r => F.step s r y

def code (q : Nat) : Actor U R (State X σ) where
  boot y :=
    let a := C.boot y
    let m := F.boot y
    ⟨(q,m.value,a.value),a.steps + m.steps + 4⟩
  move st :=
    let a := C.move st.2.2
    let m := F.decideNext b st.2.1 st.1 a.value
    ⟨m.value,a.steps + m.steps + 3⟩
  resume st y :=
    let a := C.resume st.2.2 y
    let d := C.move st.2.2
    let m := F.update st.2.1 y d.value
    ⟨(st.1-1,m.value,a.value),d.steps + a.steps + m.steps + 6⟩

theorem compile (q d : Nat) (x : X) (s : σ) :
    (F.code b C q).compile d (d,x,s) = F.guard b x (C.compile d s) := by
  induction d generalizing x s with
  | zero =>
    simp only [Actor.compile,code,decideNext,guard]
  | succ d ih =>
    rw [Actor.compile, Actor.compile]
    change (match (F.decideNext b x (d+1) (C.move s).value).value with
      | .inl v => Strategy.stop v
      | .inr r => Strategy.ask r (fun y ↦ (F.code b C q).compile d
        (d,(F.update x y (C.move s).value).value,(C.resume s y).value))) = _
    cases h : (C.move s).value with
    | inl v => rfl
    | inr r =>
      by_cases go : (F.allow x r).value = true
      · simp only [decideNext,go,↓reduceIte,update,guard,ih]
      · simp only [decideNext,go,Bool.false_eq_true,↓reduceIte,guard]

theorem realizes (q : Nat) :
    (F.code b C q).player q = F.apply b (C.player q) := by
  funext y
  exact F.compile b C q q (F.boot y).value (C.boot y).value

inductive Seen : Nat → X → Prop
  | start (y : R) : Seen 0 (F.boot y).value
  | after {i : Nat} {x : X} {r : Request U} (prior : Seen i x)
      (go : (F.allow x r).value = true) (y : R) : Seen (i+1) (F.step x r y).value

structure Within (q u : Nat) : Prop where
  boot : ∀ y, (F.boot y).steps ≤ u
  allow : ∀ i x, F.Seen i x → i < q → ∀ r, (F.allow x r).steps ≤ u
  step : ∀ i x, F.Seen i x → i < q → ∀ r, (F.allow x r).value = true →
    ∀ y, (F.step x r y).steps ≤ u

theorem sent {d : Nat} {a : Bool ⊕ Request U} {r : Request U} {x : X}
    (pos : 0 < d) (go : (F.decideNext b x d a).value = .inr r) :
    a = .inr r ∧ (F.allow x r).value = true := by
  cases d with
  | zero => omega
  | succ =>
    cases a with
    | inl => contradiction
    | inr r' =>
      simp only [decideNext] at go
      split at go
      · rename_i approved
        cases go
        exact ⟨rfl,approved⟩
      · contradiction

theorem reached {q i : Nat} {st : State X σ}
    (seen : (F.code b C q).Reached i st) (le : i ≤ q) :
    C.Reached i st.2.2 ∧ F.Seen i st.2.1 ∧ st.1 + i = q := by
  induction seen with
  | start y => exact ⟨.start y,.start y,rfl⟩
  | @after i st r prior go y ih =>
    obtain ⟨a,m,len⟩ := ih (by omega)
    obtain ⟨asked,approved⟩ := F.sent b (a := (C.move st.2.2).value)
      (x := st.2.1) (d := st.1) (by omega) go
    refine ⟨.after a asked y,?_,?_⟩
    · change F.Seen (i+1) (F.update st.2.1 y (C.move st.2.2).value).value
      rw [asked,update]
      exact .after m approved y
    · change st.1-1+(i+1) = q
      omega

variable {F C} {u v q : Nat}

theorem Within.code (cost : F.Within q v) (orig : C.Within q u) :
    (F.code b C q).Within q (u+u+v+7) := by
  constructor
  · intro y
    have p := cost.boot y
    have t := orig.boot y
    change (C.boot y).steps + (F.boot y).steps + 4 ≤ _
    omega
  · intro i st seen le
    obtain ⟨a,m,len⟩ := F.reached b C seen le
    have p := orig.move i _ a le
    change (C.move st.2.2).steps +
      (F.decideNext b st.2.1 st.1 (C.move st.2.2).value).steps + 3 ≤ _
    generalize (C.move st.2.2).value = choice
    cases hd : st.1 with
    | zero => simp only [decideNext]; omega
    | succ d =>
      cases choice with
      | inl => simp only [decideNext]; omega
      | inr r =>
        have allow := cost.allow i _ m (by omega) r
        simp only [decideNext]
        omega
  · intro i st r seen lt go y
    obtain ⟨a,m,len⟩ := F.reached b C seen lt.le
    obtain ⟨asked,approved⟩ := F.sent b (a := (C.move st.2.2).value)
      (x := st.2.1) (d := st.1) (by omega) go
    have p := orig.move _ _ a lt.le
    have z := orig.resume _ _ _ a lt asked y
    have t := cost.step _ _ m lt r approved y
    change (C.move st.2.2).steps + (C.resume st.2.2 y).steps +
      (F.update st.2.1 y (C.move st.2.2).value).steps + 6 ≤ _
    rw [asked,update]
    omega

end Proofs.BeeKEM.Security.Live.Monitor.Policy
