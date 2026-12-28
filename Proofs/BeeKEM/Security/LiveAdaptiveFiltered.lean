module

public import Proofs.BeeKEM.Security.LiveAdaptiveReaddScore
public import Proofs.BeeKEM.Security.LiveSelectiveReads

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} (use : U → Nat → Bool) (s : Rules U P n)

def retain (use : U → Nat → Bool) : Request U → Response U P n → Response U P n
  | .challenge u c, .inr (some z) =>
    if use u c then .inr (some z) else .inr (some (fun _ ↦ false))
  | _, y => y

def collectReplies (prior : List (Response U P n)) :
    List (Request U) → List (Response U P n) → List (Response U P n)
  | _, [] => prior
  | [], extra => prior ++ extra
  | r :: rs, y :: ys =>
    let req := choose (fun _ ↦ false) s.read prior r
    collectReplies (prior ++ [retain use req y]) rs ys

def history (rs : List (Request U)) : List (Response U P n) → List (Response U P n)
  | [] => []
  | hello :: ys => collectReplies use s [hello] rs ys

def apply (rs : List (Request U)) : Rules U P n where
  read u c hs := s.read u c (history use s rs hs)
  tail hs := s.tail (history use s rs hs)

def interact : List (Request U) → Wave.Tail U P n
  | [] => s.tail
  | r :: rs => fun prior ↦
    let req := choose (fun _ ↦ false) s.read prior r
    .ask req fun y ↦ interact rs (prior ++ [retain use req y])

theorem interact_eq (all rs : List (Request U)) (hs prior : List (Response U P n))
    (consistent : ∀ more, history use s all (hs ++ more) = collectReplies use s prior rs more) :
    execute (fun _ ↦ false) (apply use s all).read (apply use s all).tail rs hs =
      interact use s rs prior := by
  have now : history use s all hs = prior := by
    simpa only [List.append_nil, collectReplies] using consistent []
  induction rs generalizing hs prior with
  | nil => simp only [execute, interact, apply, now]
  | cons r rs ih =>
    have agree : choose (fun _ ↦ false) (apply use s all).read hs r =
        choose (fun _ ↦ false) s.read prior r := by
      cases r <;> simp [choose, apply, now]
    simp only [execute, interact, agree]
    refine congrArg (Strategy.ask _) (funext fun y ↦ ?_)
    let req := choose (fun _ ↦ false) s.read prior r
    have next (more) : history use s all ((hs ++ [y]) ++ more) =
        collectReplies use s (prior ++ [retain use req y]) rs more := by
      rw [List.append_assoc, consistent]
      rfl
    exact ih _ _ next (by simpa only [List.append_nil, collectReplies] using next [])

def selected (use : U → Nat → Bool) (u : U) (c : Nat) : Prop := use u c = true

theorem no_more {v : Status U} {A : Strategy U (Response U P n)}
    (ok : Follows v A) : Public.ReadsOnly (selected use) A := by
  induction A generalizing v with
  | stop => trivial
  | ask r go ih =>
    refine ⟨?_, fun y ↦ ih y (ok.2 y)⟩
    rintro u c rfl
    exact False.elim ok.1

theorem selective (tail : ∀ hs, Public.ReadsOnly (selected use) (s.tail hs))
    (rs : List (Request U)) (hs : List (Response U P n)) :
    Public.ReadsOnly (selected use) (interact use s rs hs) := by
  induction rs generalizing hs with
  | nil => exact tail hs
  | cons r rs ih =>
    refine ⟨?_, fun _ ↦ ih _⟩
    intro u c eq unused z w
    change choose (fun _ ↦ false) s.read hs r = .challenge u c at eq
    unfold selected at unused
    simp only [eq, retain, ite_eq_right unused]

variable [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)

def rules := apply use s (initial a b xs p watch)

def player := Continuation.player a b xs p watch (rules use s a b xs p watch)

theorem reads (policy : Observable a b xs p watch s) :
    Public.Reads (selected use) (player use s a b xs p watch) := by
  intro hello
  unfold player rules Continuation.player
  rw [interact_eq use s _ _ _ [hello] (fun _ ↦ rfl)]
  exact selective use s (fun hs ↦ no_more use (policy hs)) _ _

theorem observable (ok : Uniform (a :: b :: xs) s.tail) :
    Observable a b xs p watch (rules use s a b xs p watch) :=
  Uniform.observable _ _ _ _ _ _ (fun v can _ ↦ ok v can _)

theorem reads_uniform (ok : Uniform (a :: b :: xs) s.tail) :
    Public.Reads (selected use) (player use s a b xs p watch) :=
  reads use s a b xs p watch (Uniform.observable _ _ _ _ _ _ ok)

theorem covered (ok : Uniform (a :: b :: xs) s.tail) :
    Covered a b xs (player use s a b xs p watch) :=
  one _ _ _ _ _ (observable use s a b xs p watch ok)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
