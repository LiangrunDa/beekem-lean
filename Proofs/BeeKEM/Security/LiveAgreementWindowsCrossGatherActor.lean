module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

variable (D : Decisions P n m σ)

abbrev Action (P : Suite) (n m : Nat) := Strategy (User m) (Answer P n m)

def walk (done : σ → Action P n m) (s : σ) : Queue m → Action P n m
  | [] => done s
  | x :: rest => .ask x fun y ↦ walk done (D.read s y).value rest

def stop (s : σ) : Action P n m := .stop (D.guess s).value

def after (a : User m) (xs : List (User m)) (r : Nat) (s : σ) :=
  walk D (stop D) s (finish a xs (rounds r (D.extend s).value))

def play (a : User m) (xs : List (User m)) (r : Nat) : Wide.Player P n m :=
  fun y ↦ walk D (after D a xs r) (D.init y).value (start a xs)

theorem compile_after (T : Text m) (s : σ) (ys : Queue m) (lim : ys.length ≤ d) :
    (machine D T).compile d ⟨ys,false,s⟩ = walk D (stop D) s ys := by
  induction ys generalizing s d with
  | nil => cases d <;> rfl
  | cons x ys ih =>
    cases d with
    | zero => simp at lim
    | succ d =>
      change Strategy.ask x (fun y ↦ (machine D T).compile d
        ⟨ys,false,(D.read s y).value⟩) = _
      rw [walk]
      exact congrArg (Strategy.ask x) (funext fun _ ↦ ih _ (Nat.le_of_succ_le_succ lim))

theorem compile_first (s : σ) (ys : Queue m) (yes : ys ≠ [])
    (lim : ∀ b, ys.length + (finish a xs (rounds r b)).length ≤ d) :
    (machine D (text a xs r)).compile d ⟨ys,true,s⟩ = walk D (after D a xs r) s ys := by
  induction ys generalizing s d with
  | nil => contradiction
  | cons x ys ih =>
    cases d with
    | zero => simpa using lim false
    | succ d =>
      have sub (b : Bool) : ys.length + (finish a xs (rounds r b)).length ≤ d := by
        have h := lim b
        rw [List.length_cons] at h
        omega
      rw [walk]
      cases ys with
      | nil =>
        change Strategy.ask x (fun y ↦ (machine D (text a xs r)).compile d
          ⟨(text a xs r).next (D.extend (D.read s y).value).value,false,(D.read s y).value⟩) = _
        apply congrArg (Strategy.ask x)
        funext y
        rw [next]
        exact compile_after D _ _ _ ((Nat.le_add_left ..).trans (sub _))
      | cons y zs =>
        change Strategy.ask x (fun reply ↦ (machine D (text a xs r)).compile d
          ⟨y :: zs,true,(D.read s reply).value⟩) = _
        exact congrArg (Strategy.ask x) (funext fun _ ↦ ih _ (by simp) sub)

theorem compile (room : capacity xs.length (r+1) ≤ d) :
    (machine D (text a xs r)).player d = play D a xs r := by
  funext y
  exact compile_first D _ _ (available a xs) (bound_both room)

theorem parts {done : σ → Action P n m} {s : σ} {ys rs : Queue m} {b : Bool}
    (path : Path (walk D done s ys) rs b) :
    ∃ t rest, rs = ys ++ rest ∧ Path (done t) rest b := by
  induction ys generalizing s rs with
  | nil => exact ⟨s,rs,rfl,path⟩
  | cons x ys ih =>
    rw [walk] at path
    cases path with
    | ask y post =>
      obtain ⟨t,rest,eq,h⟩ := ih post
      exact ⟨t,rest,congrArg (List.cons x) eq,h⟩

theorem follows {L : Nat} (C : Fin L → Gather.Roster m) (i : Fin L) (r : Nat) :
    Follows C (play D (C i).founder (C i).guests r) := by
  intro y rs b path
  obtain ⟨v,rest,eq,h⟩ := parts D path
  obtain ⟨t,tail,sub,done⟩ := parts D h
  cases done
  refine ⟨i,rounds r (D.extend v).value,?_⟩
  rw [eq,sub,List.append_nil,requests,List.append_assoc]
  rfl

theorem legal {L : Nat} (C : Fin L → Gather.Roster m) (i : Fin L)
    (room : capacity (C i).guests.length (r+1) ≤ d) :
    Follows C ((load D (text (C i).founder (C i).guests r)).value.player d) := by
  rw [loaded,compile D room]
  exact follows D C i r

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
