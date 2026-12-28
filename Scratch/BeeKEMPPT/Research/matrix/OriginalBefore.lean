import Scratch.BeeKEMPPT.Research.matrix.OriginalGuard

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
variable {P : Suite} {I J L : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {give : User m → P.PK → Bool}

theorem Before.of (init : I.initial = J.initial)
    (release : I.Agrees J (fun x p ↦ give x p = true))
    (messages : ∀ x op t, Repeated.slot q op < i → I.patch x op t = J.patch x op t) :
    Before I J k i give := by
  intro s r bound miss allow
  apply I.plain_eq J
  cases r with
  | compromise x =>
    rw [Public.Inputs.Needs, ← Public.Inputs.retained_eq init]
    exact release x _ ((Public.Inputs.checkHeld_iff.mp allow) x _ (List.mem_singleton_self _))
  | create u xs =>
    cases s.1 <;> cases xs <;> try trivial
    exact congrFun init _
  | add x z =>
    cases s.1
    · trivial
    · exact fun _ ↦ congrFun init z
  | update x =>
    cases hs : s.1 with
    | none => trivial
    | some g =>
      intro legal
      rw [hs] at bound
      change g.rank ≤ i.val+1 at bound
      have ne : g.rank ≠ i.val+1 := by
        intro e
        simp [inspect,hs,e,legal] at miss
      have pos : 0 < g.rank := Nat.succ_pos _
      apply messages
      rw [Fin.lt_def, Repeated.slot_val (by omega : g.rank ≤ q+1)]
      omega
  | _ => cases s.1 <;> trivial

theorem Before.join (left : Before I J k i give) (right : Before I L k i give)
    (init : I.initial = J.initial) : Before J L k i give := by
  intro s r bound miss allow
  rw [← Public.Inputs.checkHeld_eq init] at allow
  exact (left s r bound miss allow).symm.trans (right s r bound miss allow)

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

abbrev source := inputs S z hh (plant S z i w a d u).1
abbrev firstBoard := boardAt S z hh i w (pool S z a) (oldTable (pool S z a)) none
abbrev lastBoard (msg : Patch (P z)) := boardAt S z hh i w (pool S z a)
  (overlay i (pool S z a) d (pubs (line S z u)) (pair S z u.1).1) (some msg)

theorem real_before (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (agreesAt : ∀ j < i, agrees j tab (Wide.table (sheet S z i w a d u))) :
    Before (source S z hh i w a d u) (boardAt S z hh i w (pool S z a) tab replacement)
      k i (access (pool S z a)) := by
  refine Before.of rfl ?_ ?_
  · intro x ps valid
    exact (local_held S z hh i w a d u x ps tab replacement
      (fun p mem ↦ of_decide_eq_true (valid p mem))).symm
  · intro x op t early
    exact (local_patch S z hh i w a d u x op t early.ne tab replacement
      (agreesAt _ early)).symm

theorem first_before :
    Before (source S z hh i w a d u) (firstBoard S z hh i w a) k i (access (pool S z a)) :=
  real_before S z hh k i w a d u _ _ (fun _ h ↦ pre_agrees S z i w a d u h)

theorem last_before (msg : Patch (P z)) :
    Before (lastBoard S z hh i w a d u msg) (firstBoard S z hh i w a)
      k i (access (pool S z a)) := by
  refine Before.join ?_ (first_before S z hh k i w a d u) rfl
  refine real_before S z hh k i w a d u _ _ (fun _ _ ↦ ?_)
  rw [overlay_eq]
  exact fun _ _ ↦ rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
