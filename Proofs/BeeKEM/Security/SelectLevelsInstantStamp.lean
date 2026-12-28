module

public import Proofs.BeeKEM.Security.SelectLevelsInstantDue

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Reserve (Policy skip)

structure Stamped (p : Rule U) (a : Option U) (seen : U → View) (t : Transcript U) : Prop where
  first : ∀ x, a = some x → Query.compromise x (seen x) ∈ t.log
  only : ∀ x s, Query.compromise x s ∈ t.log → (a = some x ∧ s = seen x) ∨
    ∃ e, 0 < e ∧ p x e = false ∧ Query.update x e ∈ t.log ∧ s = t.dag.atEvent e
  all : ∀ x e, Query.update x e ∈ t.log → 0 < e → p x e = false →
    Query.compromise x (t.dag.atEvent e) ∈ t.log

variable {p : Rule U} {r : Request U} {a : Option U} {t : Transcript U}
    {R V : Type} {ans : Answer V R}

theorem record_leak {x : U} {s : View} :
    Query.compromise x s = r.record ans ↔ r = .compromise x ∧ s = ans.seen := by
  cases r <;> simp [Request.record,eq_comm]

theorem record_up {x : U} {e : Nat} :
    Query.update x e = r.record ans ↔ r = .update x ∧ e = ans.op := by
  cases r <;> simp [Request.record,eq_comm]

theorem Stamped.record {seen after : U → View} {b : Option U}
    (ih : Stamped p b after t) (read : ∀ x, r = .compromise x ↔ a = some x)
    (state : ∀ x, r = .compromise x → ans.seen = seen x)
    (due : ∀ x, b = some x ↔ r = .update x ∧ 0 < ans.op ∧ p x ans.op = false)
    (view : ∀ x, b = some x → after x = t.dag.atEvent ans.op) :
    Stamped p a seen (t.record r ans) where
  first x hit := List.mem_cons.mpr (.inl (record_leak.mpr
    ⟨(read x).mpr hit,(state x ((read x).mpr hit)).symm⟩))
  only x s mem := by
    rcases List.mem_cons.mp mem with now|later
    · obtain ⟨req,eq⟩ := record_leak.mp now
      exact .inl ⟨(read x).mp req,eq.trans (state x req)⟩
    right
    rcases ih.only x s later with ⟨h,eq⟩|⟨e,pos,openCell,up,eq⟩
    · obtain ⟨req,pos,openCell⟩ := (due x).mp h
      exact ⟨_,pos,openCell,List.mem_cons.mpr (.inl (record_up.mpr ⟨req,rfl⟩)),eq.trans (view x h)⟩
    exact ⟨_,pos,openCell,List.mem_cons_of_mem _ up,eq⟩
  all x e mem pos openCell := by
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp mem with now|later
    · obtain ⟨req,rfl⟩ := record_up.mp now
      have h := (due x).mpr ⟨req,pos,openCell⟩
      exact view x h ▸ ih.first x h
    exact ih.all x e later pos openCell

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem stamped (j : Nat) (st : Backend U Ω P) {s : Strategy U (Response U P n)}
    (ok : Exact p a s) :
    Stamped p a st.1.1.inbox ((D.derived f).game.execute 1 ω w j st s) := by
  induction s generalizing j st a with
  | stop b =>
    rw [Exact] at ok
    subst a
    exact ⟨fun _ h ↦ (nomatch h),fun _ _ h ↦ (nomatch h),fun _ _ h ↦ (nomatch h)⟩
  | ask r next ih =>
    rw [Exact] at ok
    let ans := (D.derived f).game.call 1 ω st r (resulting r (w j))
    rw [Game.execute]
    exact (ih ans.reply (j+r.cost) ans.state (ok.2 ans.reply)).record ok.1
      (fun x h ↦ by subst r; rfl) (pending_iff p D f ω st (w j) r)
      (fun x ↦ after_update p D f ω st (w j) r x w (j+r.cost) (next ans.reply))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
