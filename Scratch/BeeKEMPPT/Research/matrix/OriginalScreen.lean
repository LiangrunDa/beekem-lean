import Scratch.BeeKEMPPT.Research.matrix.OriginalSync
import Proofs.BeeKEM.Security.ScreenScore
import Proofs.BeeKEM.Security.ScreenFlow
import Proofs.BeeKEM.Security.ScreenMatch
import Proofs.BeeKEM.Security.LiveTaggedRead

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide

variable {P : Suite} {m b : ℕ}
    (i : ℕ) (t : ℕ → Bits b) (out : Public.Root (User m) P → Bits b)

def keepsProbe (a g : Public.Program (User m) P b (Transcript (User m))) : Prop :=
  (((g.fill out).eval (ReadTree.cut (i+1) t)).guess = true) →
    ((a.fill out).probe i t).isSome = true → ((g.fill out).probe i t).isSome = true

theorem keeps_reading (r : Request (User m)) (j : ℕ) (f : Public.Frame (User m) P)
    (a g : Archive.Response (User m) P b → Public.Program (User m) P b (Transcript (User m)))
    (keep : ∀ v, keepsProbe i t out (a v) (g v)) :
    keepsProbe i t out (Public.reading r j f a) (Public.reading r j f g) := by
  cases eq : f.reply with
  | inl y => simpa only [Public.reading, eq] using keep (.inl y)
  | inr v =>
    cases v with
    | none => simpa only [Public.reading, eq] using keep (.inr none)
    | some p =>
      unfold keepsProbe
      simp only [Public.reading, eq]
      by_cases atTarget : p.op - 1 = i
      · cases r <;> simp [Public.Program.fill, ReadTree.probe, atTarget]
      · have shift := ReadTree.cut_next i t _ atTarget j (out p)
        cases r <;> simp only [Public.Program.fill, ReadTree.eval, ReadTree.probe,
          atTarget, ↓reduceIte, ← shift] <;> exact keep _

theorem keeps_script (I : Public.Inputs (User m) P) (k : ℕ) (known : P.PK → Bool)
    (s : Public.State (User m) P) (j : ℕ) (save : Transcript (User m) → Transcript (User m))
    (preserve : ∀ tr, (save tr).guess = tr.guess) (a : Strategy (User m) (Archive.Response (User m) P b)) :
    keepsProbe i t out (I.script k s j save a) (I.script k s j save (Screen.guard known a)) := by
  induction a generalizing s j save with
  | stop => exact fun _ ↦ id
  | ask r next ih =>
    rw [Screen.guard, Public.Inputs.script, Public.Inputs.script]
    dsimp only
    apply keeps_reading
    intro y
    split
    · exact ih y _ _ _ fun x ↦ preserve (x.record r _)
    · simp [keepsProbe, Public.Inputs.script, Public.Program.fill, ReadTree.eval,
        preserve, Transcript.record]

variable (I : Public.Inputs (User m) P) (k : ℕ) (known : P.PK → Bool)
    (pad y : Bits b)

theorem pass_move (ls : Screen.Lists I) (s : Public.State (User m) P)
    (r : Request (User m)) (passed : Bool) {ans : Bool × Archive.Response (User m) P b}
    (mv : Public.move i t pad y out passed r (I.plain k s r) = some ans) :
    Screen.pass known r ans.2 = I.checkHeld k (fun _ ↦ known) s.1 r := by
  cases r with
  | compromise x =>
    change some (passed, Sum.inl (Reply.snapshot (I.snapshot s.1 k x))) = some ans at mv
    cases Option.some.inj mv
    rw [Bool.eq_iff_iff]
    simpa only [Public.Inputs.checkHeld, Public.Inputs.release, List.all_cons, List.all_nil,
      Bool.and_true, List.all_eq_true] using (Screen.snapshot_pass (n := b) (k := k) known ls s.1 x)
  | _ => rfl

theorem screen_execute (ls : Screen.Lists I) (s : Public.State (User m) P)
    (passed : Bool) (a : Strategy (User m) (Archive.Response (User m) P b))
    {tr : Transcript (User m)}
    (run : I.execute k i t pad y out passed s (Screen.guard known a) = some tr)
    (yes : tr.guess = true) :
    I.guardRun k i t pad y out (fun _ ↦ true) (fun _ ↦ known) passed s a = some tr := by
  induction a generalizing s passed tr with
  | stop => exact run
  | ask r _ ih =>
    rw [Screen.guard, Public.Inputs.execute] at run
    have ok : Public.permits i (fun _ ↦ true) s.1 r = true := by
      cases s.1 <;> cases r <;> simp [Public.permits]
    dsimp only at run
    cases mv : Public.move i t pad y out passed r (I.plain k s r) with
    | none => simp [mv] at run
    | some ans =>
      have eq := pass_move i t out I k known pad y ls s r passed mv
      simp only [mv, Option.bind_some, Option.map_eq_some_iff] at run
      obtain ⟨z, tail, rfl⟩ := run
      change z.guess = true at yes
      split at tail
      · rename_i pass
        rw [Public.Inputs.guardRun, ok, ← eq, pass]
        dsimp only [Bool.true_and, ↓reduceIte]
        rw [mv, Option.bind_some, ih ans.2 _ _ tail yes]
        rfl
      · cases h : ans.1 <;> simp [Public.Inputs.execute, h] at tail
        subst z
        contradiction

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
