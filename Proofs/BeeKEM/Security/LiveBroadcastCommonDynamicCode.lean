module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicPlay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Picker

open Cost (Tick)
open Meter.Actor (Code)

variable {m n limit : Nat} {σ : Type}

abbrev Selector (P : Suite) (m limit : Nat) := (User m → P.PK) → Tick (Fin (limit+1))
abbrev State (limit : Nat) (σ : Type) := Option (Fin (limit+1) × σ)

def choice (sel : Selector P m limit) : Early P m limit := fun pk ↦ (sel pk).value

variable (sel : Selector P m limit) (branch : Fin (limit+1) → Code P m n σ)

def boot : Response (User m) P n → Tick (State limit σ)
  | .inl (.ready pk) =>
    let selected := sel pk
    let first := (branch selected.value).boot (.inl (.ready pk))
    ⟨some (selected.value,first.value),selected.steps + first.steps + 5⟩
  | _ => ⟨none,2⟩

def code : Code P m n (State limit σ) where
  boot := boot sel branch
  move
    | none => ⟨.inl false,2⟩
    | some (i,s) =>
      let ask := (branch i).move s
      ⟨ask.value, ask.steps + 3⟩
  resume state y :=
    match state with
    | none => ⟨none,2⟩
    | some (i,s) =>
      let next := (branch i).resume s y
      ⟨some (i,next.value), next.steps + 4⟩

theorem selected (q : Nat) (i : Fin (limit+1)) (s : σ) :
    (code sel branch).compile q (some (i,s)) = (branch i).compile q s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [Meter.Actor.compile, code]
    split
    · rfl
    · exact congrArg (Strategy.ask _) (funext fun _ ↦ ih _)

theorem stopped (q : Nat) : (code sel branch).compile q none = .stop false := by
  cases q <;> rfl

theorem compiled (q : Nat) :
    (code sel branch).player q = dispatch (choice sel) (fun i ↦ (branch i).player q) := by
  funext y
  unfold dispatch
  split
  · exact selected sel branch q _ _
  · have empty : ((code sel branch).boot y).value = none := by
      simp only [code, boot]
    rw [Meter.Actor.player, empty]
    exact stopped _ _ _

theorem reached {d : Nat} {state : State limit σ} (ok : (code sel branch).Reached d state) :
    ∀ i s, state = some (i,s) → (branch i).Reached d s := by
  induction ok with
  | start y =>
    intro i s eq
    simp only [code, boot] at eq
    split at eq
    · cases eq
      exact .start _
    · contradiction
  | @after d state req earlier sent y ih =>
    intro i s eq
    rcases state with _ | ⟨j,x⟩
    · contradiction
    · change some (j, ((branch j).resume x y).value) = some (i,s) at eq
      cases eq
      exact .after (ih _ _ rfl) sent y

def charge (p u : Nat) := p + u + 5

theorem within {p u q : Nat} (pick : ∀ pk, (sel pk).steps ≤ p)
    (fit : ∀ i, (branch i).Within q u) :
    (code sel branch).Within q (charge p u) := by
  constructor
  · intro y
    simp only [code, boot, charge]
    split
    · rename_i pk
      exact Nat.add_le_add_right (Nat.add_le_add (pick pk) ((fit _).boot _)) _
    · change 2 ≤ p + u + 5
      omega
  · intro d st ok le
    rcases st with _ | ⟨i,s⟩
    · change 2 ≤ p + u + 5
      omega
    · have cost := (fit i).move d s (reached _ _ ok i s rfl) le
      change ((branch i).move s).steps + 3 ≤ p + u + 5
      omega
  · intro d st req ok le asked y
    rcases st with _ | ⟨i,s⟩
    · contradiction
    · have cost := (fit i).resume d s req (reached _ _ ok i s rfl) le asked y
      change ((branch i).resume s y).steps + 4 ≤ p + u + 5
      omega

theorem charge_poly {p u : Nat → Nat} (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (p z) (u z)) := (pp.add pu).add (PolyBound.const 5)

end Picker
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
