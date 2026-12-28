import Scratch.BeeKEMPPT.Research.matrix.OriginalCovered
import Proofs.BeeKEM.Security.GeneralRetained

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
variable {P : Suite} {b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {A : Wide.Player P b m} {p : Public.Root (User m) P}

theorem locate_select (loc : locate I A k i t out = some p) (pad y : Bits b) :
    ∃ tr, I.select k i.val t pad y (fun p _ ↦ out p) A = some tr := by
  rw [Public.Inputs.select_eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation]
  have val := (I.tree A k).locate_value i.val out t
  unfold locate at loc
  rw [loc, Option.map_some] at val
  unfold ReadTree.value at val
  obtain ⟨next, hit, _⟩ := Option.map_eq_some_iff.mp val
  simp [ReadTree.continuation, hit]

theorem locate_pre
    (prior : ∀ s r, Wave.Verified I s.1 → Public.boundary s.1 ≤ i.val+1 →
      inspect i s r = none → I.plain k s r = J.plain k s r)
    (init : I.initial = J.initial)
    (mask : Public.offTarget i.val pad (fun p _ ↦ out p) = out)
    (loc : locate I A k i t out = some p) :
    start J A k i t pad out = some (p.author,p.tree) := by
  classical
  let pick := fun q : Public.Root (User m) P ↦ decide (q = p)
  obtain ⟨tr,done⟩ := locate_select loc pad pad
  have run : I.guarded k i.val t pad pad (fun p _ ↦ out p) pick (fun _ _ ↦ true) A = some tr := by
    rw [Public.Inputs.guarded_iff]
    exact ⟨done, ⟨p,loc,by simp [pick]⟩, fun _ _ _ _ _ ↦ rfl⟩
  rw [Public.Inputs.guarded, mask] at run
  obtain ⟨_,x,tree,found,yes⟩ := seek_guard_under (s := (none,∅)) (J := J)
    (fun s ↦ Wave.Verified I s.1) (fun _ r h ↦ h.step k r)
    (fun s r ok room miss _ ↦ prior s r ok room miss) (fun _ e ↦ nomatch e)
    (Public.covered_none _) (Public.covered_none _) run
  have ep : (⟨x,i.val+1,tree⟩ : Public.Root (User m) P) = p := of_decide_eq_true yes
  rw [start, ← init, ← ep]
  exact found

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

theorem held_prior (s : Public.State (User m) (P z)) (r : Request (User m))
    (valid : Wave.Verified (source S z hh i w a d u) s.1)
    (bound : Public.boundary s.1 ≤ i.val+1) :
    (source S z hh i w a d u).checkHeld k (access (pool S z a)) s.1 r = true := by
  rw [← ready_eq (s := s)]
  cases r with
  | compromise x =>
    rw [ready, List.all_eq_true]
    intro p mem
    apply decide_eq_true
    have vr : Wave.Verified ((board S z hh m q).publicInputs (sheet S z i w a d u)) s.1 := valid
    apply List.mem_ofFn.mpr
    rcases vr.retained mem with eq | ⟨g,hs,j,_,pos,lt,_,eq⟩
    · exact ⟨Wide.code m q h (Wide.init x), eq.symm⟩
    · rw [hs] at bound
      change g.rank ≤ i.val + 1 at bound
      have small : Repeated.slot q j < i := by
        rw [Fin.lt_def, Repeated.slot_val (by omega : j ≤ q+1)]
        omega
      let src := Wide.focus (m := m) (Repeated.slot q j) (⟨0,hh⟩ : Fin h)
      refine ⟨Wide.code m q h src, ?_⟩
      rw [eq]
      simp only [board, generate, Wide.tape, hh, ↓reduceDIte]
      exact congrArg Prod.fst (sheet_old S z i w a d u src small).symm
  | _ => rfl

variable (A : Wide.Derived.Tagged (P z) (bits z) m q)

theorem selected_sender {p : Public.Root (User m) (P z)}
    (loc : hit S z hh A k i (plant S z i w a d u) = some p) :
    pre S z hh A k i w (label S z a) (pool S z a) = some (p.author,p.tree) := by
  let B := A (tags S z i w (label S z a))
  have found : locate (source S z hh i w a d u) B k i (Position.extend w.2 (S.pad z))
      (reply S z i w (pool S z a)) = some p := by
    dsimp only [B, label]
    rw [local_tags S z i w a d u, local_reply S z hh i w a d u]
    exact loc
  exact locate_pre (J := firstBoard S z hh i w a)
    (fun s r ok le miss ↦ first_before S z hh k i w a d u s r le miss
      (held_prior S z hh k i w a d u s r ok le)) rfl (reply_mask S z i w (pool S z a)) found

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
