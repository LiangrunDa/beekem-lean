import Scratch.BeeKEMPPT.Research.matrix.OriginalLocate

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def received (x : User m) (t : Tree (User m) (P z)) (ok : t.depth ≤ h) :=
  let r := pool S z a
  rebuild r (pubs (line S z u)) (pair S z u.1).1
    (boxes S z i a u (picks i r x t hh ok)) t.depth (batch i r x t ok)

abbrev client := A (tags S z i w (label S z a))
abbrev intended := pre S z hh A k i w (label S z a) (pool S z a)

theorem same_patch (x : User m) (t : Tree (User m) (P z)) (ok : t.depth ≤ h)
    (p : Public.Root (User m) (P z)) (good : Available i (pool S z a) p)
    (tagged : p.op = i.val + 1 → matchesPre (some (x,t)) p = true) :
    (source S z hh i w a t.depth u).patch p.author p.op p.tree =
    (lastBoard S z hh i w a t.depth u (received S z hh i a u x t ok)).patch p.author p.op p.tree := by
  by_cases atRow : Repeated.slot q p.op = i
  · have op : p.op = i.val+1 := by
      have eq := Repeated.slot_val good.2.1
      rw [atRow] at eq
      have pos := good.1
      omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((matchesPre_iff _ _).mp (tagged op)))
    have adm := admitted S z hh i a p.author p.tree (good.2.2.2.2 atRow) ok
    simp only [source, inputs, board, Data.publicInputs, generate, lastBoard, boardAt, atRow,
      ↓reduceIte, Option.getD_some]
    exact actual_patch S z hh i w a p.tree.depth u p.author p.tree _ _ ok good.2.2.1 rfl adm
  · symm
    refine local_patch S z hh i w a t.depth u p.author p.op p.tree atRow _ _ ?_
    rw [overlay_eq]
    exact fun _ _ ↦ rfl

def gate (I : Public.Inputs (User m) (P z)) (y : Bits (bits z)) :=
  I.guarded k i.val (Position.extend w.2 (S.pad z)) (S.pad z) y
    (fun p _ ↦ reply S z i w (pool S z a) p) (fun _ ↦ true)
    (access (pool S z a)) (client S z A i w a)

theorem same_gate (queries : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (x : User m) (t : Tree (User m) (P z))
    (ok : t.depth ≤ h) (selected : intended S z hh A k i w a = some (x,t))
    (y : Bits (bits z)) :
    gate S z A k i w a (source S z hh i w a t.depth u) y =
    gate S z A k i w a
      (lastBoard S z hh i w a t.depth u (received S z hh i a u x t ok)) y := by
  let msg := received S z hh i a u x t ok
  let B := client S z A i w a
  have support := reachable S z hh k i w a t.depth u B (queries _) room
  have mask := reply_mask S z i w (pool S z a)
  have exactPre : start (firstBoard S z hh i w a) B k i (Position.extend w.2 (S.pad z))
      (S.pad z) (reply S z i w (pool S z a)) = some (x,t) := selected
  unfold gate
  rw [guarded_match (first_before S z hh k i w a t.depth u) rfl mask,
    guarded_match (last_before S z hh k i w a t.depth u msg) rfl mask]
  dsimp only [B] at exactPre
  rw [exactPre]
  refine support.guarded_eq (J := lastBoard S z hh i w a t.depth u msg)
    (i := i.val) (pick := matchesPre (some (x,t))) (give := access (pool S z a)) rfl (same_patch S z hh i w a u x t ok) ?_
    (fun _ _ _ ↦ rfl) _ _ _
  intro x ps valid
  exact (local_held S z hh i w a t.depth u x ps _ _
    (fun p mem ↦ of_decide_eq_true (valid p mem))).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
