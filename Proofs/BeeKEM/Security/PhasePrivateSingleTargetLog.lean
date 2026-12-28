module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

open List
variable {m q n j : Nat} {Ω : Type} {P : Suite} {i : Choice m q}
    {qs : List (Query (User m))}

def At (i : Choice m q) (j : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ pre u c l tail, qs = pre ++ Query.challenge u c l :: tail →
    u = i.1 ∧ c = i.2.1.val+1 ∧ l = i.2.2.1.val+1 ∧ j+pre.length = i.2.2.2.val

theorem At.prefix {xs : List (Query (User m))} (ok : At i j qs) (sub : xs <+: qs) :
    At i j xs := by
  rintro pre u c l tail rfl
  obtain ⟨rest,rfl⟩ := sub
  exact ok _ _ _ _ (tail ++ rest) (by simp)

theorem At.index {a : User m} {c l : Nat} (ok : At i j qs)
    (ask : Query.challenge a c l ∈ qs) :
    a = i.1 ∧ c = i.2.1.val+1 ∧ l = i.2.2.1.val+1 := by
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem ask
  have got := ok pre a c l tail rfl
  exact ⟨got.1,got.2.1,got.2.2.1⟩

theorem At.target {use : Common.Access m} {d : Wide.Slot q}
    (ok : At i j qs) (hit : Common.Targets use qs d) : d = i.2.2.1 := by
  obtain ⟨_,_,_,ask⟩ := hit.1
  exact Fin.ext (Nat.succ.inj (ok.index ask).2.2)

theorem cons {v : ViewState (User m)} (r : Request (User m))
    (yes : Required i j v r) (ok : At i (j+1) qs) :
    At i j (r.record (Syntax.step v.1 r) :: qs) := by
  intro pre u c l tail h
  cases pre with
  | nil =>
    have front : r.record (Syntax.step v.1 r) = Query.challenge u c l := (List.cons.inj h).1
    cases r with
    | challenge a e =>
      obtain ⟨rfl,rfl,rfl⟩ := Query.challenge.inj front
      simpa only [op,List.length_nil,Nat.add_zero] using (yes _ _ rfl).2
    | _ => contradiction
  | cons b pre =>
    have got := ok pre u c l tail (List.cons.inj h).2
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using got

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem log (s : Backend (User m) Ω P) (src : D.Sourced s.1.1) (seed : s.1.1.seed = ω.1)
    (idx : Nat) (a : Phase.Play (User m) P n)
    (ok : Fixed i j (forget (Live.project s.1)) a) :
    At i j ((D.derived f).game.execute k ω w idx s a).log := by
  induction a generalizing s j idx with
  | stop =>
    intro pre u c l tail h
    simp only [Game.execute,List.nil_eq_append_iff] at h
    exact (List.cons_ne_nil _ _ h.2).elim
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω s r (resulting r (w idx))
    have move := D.call_progress k ω s r (resulting r (w idx))
    have aux := D.derived_step f k ω s r (w idx)
    have progress : D.Progress s.1.1 ans.state.1.1 := by
      unfold ans resulting
      rw [aux.1]
      exact move
    have eq : r.record (Syntax.step (forget (Live.project s.1)).1 r) = r.record ans :=
      (Agreement.Observe.record D k ω s r (w idx) src seed).trans aux.2.1.symm
    rw [Fixed] at ok
    have tail := ok.2 ans.reply
    rw [shadow D f k ω s src seed r (w idx)] at tail
    rw [Game.execute,Transcript.record]
    change At _ _ (r.record ans :: _)
    rw [← eq]
    exact cons r ok.1 (ih _ _ (progress.sourced src) (progress.seed.trans seed) _ tail)

theorem Before.run {A : Wide.Player P n m} (ok : Before i A) :
    At i 0 ((D.derived f).game.run A k w ω).log :=
  log D f k ω w ((D.derived f).game.init k ω).1 (D.empty_sourced ω.1) rfl 0 _
    (ok ((D.derived f).game.init k ω).2)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
