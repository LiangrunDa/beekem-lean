module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossCatalog
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckPaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Script

open Phase.Learning.BatchFit

namespace Requests

open Phase.Traffic.Checkpoints.Check.Paths (Path)
open Phase.Private.Window

variable {U : Type} [DecidableEq U]

def keep : Request U → Bool
  | .challenge .. | .compromise .. | .reveal .. => false
  | _ => true

theorem absent (s : Syntax.State U) {r : Request U} (h : keep r = false) :
    (Syntax.step s r).state = s ∧ Journal.keep (r.record (Syntax.step s r)) = false := by
  cases r <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem erase (x y : Observe.State U) (rs : List (Request U)) (same : x.s = y.s)
    (log : Journal.key x.log = Journal.key y.log) :
    Journal.key (Observe.run x rs).value.log =
      Journal.key (Observe.run y (rs.filter keep)).value.log := by
  induction rs generalizing x y with
  | nil => exact log
  | cons r rs ih =>
    rw [Observe.run,List.filter_cons]
    cases h : keep r with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      apply ih
      · exact (absent x.s h).1.trans same
      rw [Observe.step_log,Journal.key,List.filter_append,List.filter_cons,
        ite_eq_right (Bool.eq_false_iff.mp (absent x.s h).2),List.filter_nil,List.append_nil]
      exact log
    | true =>
      rw [ite_eq_left rfl,Observe.run]
      apply ih
      · exact congrArg (fun s ↦ (Syntax.step s r).state) same
      rw [Observe.step_log,Observe.step_log,Journal.key,Journal.key,
        List.filter_append,List.filter_append,same]
      exact congrArg (· ++ _) log

theorem later (s : Observe.State U) (rs : List (Request U)) :
    s.log <+: (Observe.run s rs).value.log := by
  induction rs generalizing s with
  | nil => exact List.prefix_refl _
  | cons r rs ih =>
    exact List.IsPrefix.trans ⟨_,(Observe.step_log s r).symm⟩ (ih _)

theorem extend (s : Observe.State U) {rs ys : List (Request U)} (pre : rs <+: ys) :
    (Observe.run s rs).value.log <+: (Observe.run s ys).value.log := by
  obtain ⟨tail,rfl⟩ := pre
  induction rs generalizing s with
  | nil => exact later s tail
  | cons r rs ih => exact ih _

abbrev Schedule (m L : Nat) := Fin L → List (Request (User m))

def catalog (R : Schedule m L) : Catalog m L :=
  fun c ↦ (Observe.run Observe.start (R c)).value.log

def audit (q d k : Nat) (rs : List (Request (User m))) : Bool :=
  let t := entry (latest k (Observe.run Observe.start rs).value.log)
  decide ((maxima q t).card ≤ d) && Common.clear q (Common.all m) k t

variable {P : Suite} {Ω : Type} {D : Data (User m) Ω P n} {f : Transform Ω n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Wide.Player P n m}
    {R : Schedule m L} {G : Machine U Ω P n} {j : Nat} {st : Backend U Ω P}
    {b : Strategy U (Archive.Response U P n)}

theorem path : Path b ((frames G k ω w j st b).map Frame.request) (G.execute k ω w j st b).guess := by
  induction b generalizing st j with
  | stop z => exact .stop z
  | ask r go ih => exact .ask _ (ih _)

def Listed (R : Schedule m L) (A : Wide.Player P n m) : Prop :=
  ∀ init rs b, Path (A (.inl (.ready init))) rs b → ∃ c, rs.filter keep <+: R c

def Checked (q d k : Nat) (A : Wide.Player P n m) : Prop :=
  ∀ init rs b, Path (A (.inl (.ready init))) rs b → audit q d k rs = true

theorem reached (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) :
    let G := (D.derived f).game
    Path (A (.inl (.ready (D.initial ω.1)))) ((journal G k ω w A).map Frame.request)
      (G.run A k w ω).guess := path

theorem Listed.actual (hit : Listed R A)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    let t := (D.derived f).game.run A k w ω
    ∃ c, Journal.key (latest k t.log) <+: Journal.key (catalog R c) := by
  let rs := (journal (D.derived f).game k ω w A).map Frame.request
  obtain ⟨c,pre⟩ := hit _ _ _ (reached D f k ω w A)
  refine ⟨c,(List.IsPrefix.filter _ (latest_pre ..)).trans ?_⟩
  have obs := (Observe.observes D f k ω w A).1
  rw [← obs]
  change Journal.key (Observe.run Observe.start rs).value.log <+: _
  rw [erase Observe.start Observe.start rs rfl rfl]
  exact (extend _ pre).filter _

theorem Checked.actual (ok : Checked q d k A)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    let t := Last.front k (Public.visible ((D.derived f).game.run A k w ω))
    (maxima q t).card ≤ d ∧ Common.clear q (Common.all m) k t = true := by
  have yes := ok _ _ _ (reached D f k ω w A)
  rw [audit,(Observe.observes D f k ω w A).1,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact yes

theorem Listed.follows (hit : Listed R A) (ok : Checked q d k A)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    Catalog.Follows (catalog R) q d
      (Last.front k (Public.visible ((D.derived f).game.run A k w ω))) := by
  obtain ⟨c,sub⟩ := hit.actual D f k ω w
  exact Catalog.of_prefix (catalog R) (ok.actual D f ω w).1 c sub

end Requests
end Script
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
