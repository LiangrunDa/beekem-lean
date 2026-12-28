module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderGuard
public import Proofs.BeeKEM.Security.SelectLevelsInstantTips

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

variable {U Ω : Type} {p : Rule U} {a : Option U} {s : Strategy U (Response U P n)}
    {xs : List U} {lo hi j k : Nat}

structure Ledger (p : Rule U) (xs : List U) (t : Transcript U) : Prop where
  registered : ∀ x ∈ xs, Query.compromise x ∅ ∈ t.log
  only : ∀ x s, Query.compromise x s ∈ t.log → s = ∅ ∨
    ∃ e, 0 < e ∧ p x e = false ∧ Query.update x e ∈ t.log ∧ s = t.dag.atEvent e
  all : ∀ x e, Query.update x e ∈ t.log → 0 < e → p x e = false →
    Query.compromise x (t.dag.atEvent e) ∈ t.log

theorem Stamped.ledger {seen : U → View} {t : Transcript U}
    (stamp : Stamped p none seen t) : Ledger p [] t where
  registered _ mem := by contradiction
  only x s leak := .inr ((stamp.only x s leak).resolve_left fun h ↦ nomatch h.1)
  all := stamp.all

theorem Ledger.add {t r : Transcript U} {x : U} (ok : Ledger p xs t)
    (log : r.log = Query.compromise x ∅ :: t.log) (dag : r.dag = t.dag) :
    Ledger p (x :: xs) r where
  registered b mem := by
    rw [log]
    rcases List.mem_cons.mp mem with rfl|old
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ok.registered _ old)
  only b v mem := by
    rw [log] at mem
    rcases List.mem_cons.mp mem with eq|old
    · exact .inl (Query.compromise.inj eq).2
    rcases ok.only _ _ old with empty|⟨e,pos,free,rot,eq⟩
    · exact .inl empty
    rw [log,dag]
    exact .inr ⟨e,pos,free,List.mem_cons_of_mem _ rot,eq⟩
  all b e rot pos free := by
    rw [log,dag]
    rw [log] at rot
    exact List.mem_cons_of_mem _ (ok.all b e (by simpa using rot) pos free)

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem Prefix.ledger (ok : Prefix p xs s) :
    let G := (D.derived f).game
    Ledger p xs (G.execute 1 ω w 0 (G.init 1 ω).1 s) := by
  induction xs generalizing s with
  | nil => exact (stamped D f ω w 0 _ (show Exact p none s from ok)).ledger
  | cons b xs ih =>
    cases s with
    | stop => contradiction
    | ask r next =>
      rw [Prefix] at ok
      obtain ⟨rfl,step⟩ := ok
      let G := (D.derived f).game
      let ans := G.call 1 ω (G.init 1 ω).1 (.compromise b) (resulting (.compromise b) (w 0))
      exact (ih (step ans.reply)).add rfl rfl

theorem Ordered.ledger {p : Rule (User m)} {A : Veil.Player (User m) P n}
    (ok : Ordered p A) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    Ledger p (Reserve.ids m) ((D.derived f).game.run A 1 w ω) :=
  Prefix.ledger D f ω w (ok _)

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
