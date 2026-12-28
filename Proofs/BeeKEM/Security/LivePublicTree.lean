module

public import Proofs.BeeKEM.Security.LivePublicStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret ReplayCoupling

variable {U Ω : Type} {P : Suite} {n : Nat} {T V K : Type}

namespace Public

def mapResult (f : T → V) : ReadTree K T → ReadTree K V
  | .stop r => .stop (f r)
  | .ask e j v next => .ask e j v fun z ↦ mapResult f (next z)
  | .reveal e v next => .reveal e v fun z ↦ mapResult f (next z)

def visible (t : Transcript U) : Transcript U := {t with autoWin := false}

theorem visible_agree (t : Transcript U) : Agree (visible t) t := ⟨rfl, rfl, rfl⟩

theorem visible_eq {a b : Transcript U} (eq : Agree a b) (clean : a.autoWin = false) :
    a = visible b := by
  rcases a with ⟨_, _, _, _⟩
  rcases b with ⟨_, _, _, _⟩
  rcases eq with ⟨dag, log, guess⟩
  simp only [visible, Transcript.mk.injEq]
  exact ⟨dag, log, guess, clean⟩

def dispatch (r : Request U) (j : Nat)
    (a : Answer (State U P) (Controller.Reply n (Reply U P)))
    (go : Controller.Reply n (Reply U P) → ReadTree (Bits n) T) : ReadTree (Bits n) T :=
  match a.reply with
  | .inl reply => go (.inl reply)
  | .inr none => go (.inr none)
  | .inr (some x) =>
    match r with
    | .challenge .. => .ask (a.op - 1) j x (fun z ↦ go (.inr (some z)))
    | _ => .reveal (a.op - 1) x (fun z ↦ go (.inr (some z)))

theorem fill_reading (out : Root U P → Bits n) (a : Frame U P) (r : Request U)
    (j : Nat) (go : Controller.Reply n (Reply U P) → Program U P n T)
    (bound : Addressed a) :
    (reading r j a go).fill out =
      dispatch r j (respond out a) (fun z ↦ (go z).fill out) := by
  cases eq : a.reply with
  | inl => simp [reading, eq, dispatch, respond]
  | inr y =>
    cases y with
    | none => simp [reading, eq, dispatch, respond]
    | some root =>
      have same := bound root eq
      cases r <;> simp [reading, eq, dispatch, respond, Program.fill, same]

variable [DecidableEq U]

theorem plain_clean (I : Inputs U P) (k : Nat) (s : State U P) (r : Request U) :
    (I.plain k s r).autoWin = false := by cases r <;> rfl

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (ω : Ω) (k : Nat)
variable (s : Controller.State U (State U Ω P)) (j : Nat)

theorem dispatch_project (r : Request U)
    (go : Controller.Reply n (Reply U P) → ReadTree (Bits n) T) (f : T → V) :
    Public.dispatch r j (projectAnswer (D.controller.plain k ω s r))
      (fun z ↦ Public.mapResult f (go z)) =
      Public.mapResult f (D.controller.reading s r j (D.controller.plain k ω s r) go) := by
  cases r with
  | challenge u c | reveal u c =>
    change Public.dispatch _ _ ⟨_, .inr (D.controller.read s u c), _, _, _⟩ _ = _
    rw [Controller.reading]
    cases D.controller.read s u c <;> rfl
  | _ => rfl

theorem script_project (src : D.Sourced s.1) (seed : s.1.seed = ω)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (left : Transcript U → V) (right : Transcript U → T) (f : T → V)
    (compat : ∀ x y, Agree x y → x.autoWin = false → left x = f (right y)) :
    ((D.publicInputs ω).script k (project s) j left a).fill (D.rootOutput ω) =
      Public.mapResult f (D.controller.script k ω s j right a) := by
  induction a generalizing s j left right with
  | stop b =>
    rw [Public.Inputs.script, Controller.script, Public.Program.fill, Public.mapResult]
    exact congrArg ReadTree.stop <| compat _ _ ⟨D.project_graph s, rfl, rfl⟩ rfl
  | ask r next ih =>
    subst ω
    rw [Public.Inputs.script, Controller.script]
    dsimp only
    rw [Public.fill_reading _ _ _ _ _ (Public.Inputs.addressed _ _ _ _), D.plain_project s k r src,
      ← D.dispatch_project]
    apply congrArg
    funext z
    have progress := D.plain_progress s k r
    rw [D.plain_state s k r src]
    refine ih z _ _ (progress.sourced src) progress.seed _ _ ?_
    intro x y agree clean
    apply compat
    · exact ⟨agree.dag, congrArg₂ List.cons (D.plain_record s k r src) agree.log, agree.guess⟩
    · simp only [Transcript.record, Public.plain_clean, clean, Bool.or_self]

theorem tree_project (A : Game.Player U (Controller.Reply n (Reply U P))) :
    ((D.publicInputs ω).tree A k).fill (D.rootOutput ω) =
      Public.mapResult Public.visible (D.controller.tree A k ω) :=
  D.script_project ω k (⟨ω, none⟩, ∅) 0 (D.empty_sourced ω) rfl
    (A (.inl (.ready (D.initial ω)))) id id Public.visible
    (fun _ _ same clean ↦ Public.visible_eq same clean)

end Data
end Proofs.BeeKEM.Security.Live
