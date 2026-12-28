import Scratch.BeeKEMPPT.Research.matrix.OriginalLocate

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

section
variable {P : Suite} {b : ℕ} {I J : Public.Inputs (User m) P}
    {k : ℕ} {i : Wide.Slot q} {t : ℕ → Bits b} {pad : Bits b}
    {out : Public.Root (User m) P → Bits b}
    {s : Public.State (User m) P} {x : User m} {T : Tree (User m) P}
    {a : Strategy (User m) (Archive.Response (User m) P b)}

theorem seek_le (found : seek J k i t pad out s a = some (x,T)) :
    Public.boundary s.1 ≤ i.val+1 := by
  induction a generalizing s with
  | stop => contradiction
  | ask r _ ih =>
    rw [seek] at found
    cases test : inspect i s r with
    | some pair =>
      rw [test] at found
      obtain rfl := Option.some.inj found
      have ok : Public.permits i.val (fun _ ↦ true) s.1 r = true := by
        cases s.1 <;> cases r <;> simp [Public.permits]
      exact (inspected ok test).1.le
    | none =>
      simp only [test, Option.bind_eq_some_iff] at found
      obtain ⟨ans,_,tail⟩ := found
      exact (J.plain_mono k s r).trans (ih ans.2 tail)

theorem seek_open {roots : Public.Root (User m) P → Prop}
    (prior : ∀ s r, Wave.Verified I s.1 → Public.boundary s.1 ≤ i.val+1 →
      inspect i s r = none → I.plain k s r = J.plain k s r)
    (inv : Wave.Verified I s.1)
    (many : I.FollowsOpen k roots (fun _ _ ↦ True) s a)
    (found : seek J k i t pad out s a = some (x,T)) :
    roots ⟨x,i.val+1,T⟩ := by
  induction a generalizing s with
  | stop => contradiction
  | ask r _ ih =>
    have bound := seek_le found
    rw [seek] at found
    cases test : inspect i s r with
    | some pair =>
      rw [test] at found
      obtain rfl := Option.some.inj found
      have ok := many.1
      cases eq : s.1 <;> cases r <;> simp only [inspect,eq] at test <;> try contradiction
      split at test
      · rename_i good
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj test)
        rw [eq] at ok
        rw [← good.1]
        exact ok good.2
      · contradiction
    | none =>
      simp only [test, Option.bind_eq_some_iff] at found
      obtain ⟨ans,_,tail⟩ := found
      rw [← prior _ _ inv bound test] at tail
      exact ih ans.2 (inv.step k r) (many.2 _) tail

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h)

theorem pre_valid (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    {x : User m} {T : Tree (User m) (P z)}
    (found : pre S z hh A k i w (label S z a) (pool S z a) = some (x,T)) :
    T.depth ≤ h ∧ Covered i (pool S z a) x T := by
  let u : Back S z m q h := (fun _ ↦ false,fun _ _ ↦ false,fun _ _ ↦ false)
  let B := A (tags S z i w (label S z a))
  have all := reachable S z hh k i w a 0 u B (queries _) room
  have valid := seek_open (s := (none,∅)) (J := firstBoard S z hh i w a)
    (a := B (.inl (.ready (firstBoard S z hh i w a).initial)))
    (t := Position.extend w.2 (S.pad z)) (out := reply S z i w (pool S z a)) (pad := S.pad z)
    (i := i) (k := k) (I := source S z hh i w a 0 u)
    (roots := Available i (pool S z a)) (x := x) (T := T)
    (fun s r ok le miss ↦ first_before S z hh k i w a 0 u s r le miss
      (held_prior S z hh k i w a 0 u s r ok le)) (fun _ e ↦ nomatch e) all found
  refine ⟨valid.2.2.2.1, valid.2.2.2.2 ?_⟩
  exact Fin.ext ((Repeated.slot_val (by omega : i.val+1 ≤ q+1)).trans rfl)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
