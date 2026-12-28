module

public import Proofs.BeeKEM.Security.PhaseAutoError
public import Proofs.BeeKEM.Security.PhaseWindowCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Type} {P : Suite} {n m q h k L M N : Nat}

def idle (P : Suite) (n m : Nat) : Observer P n m Unit where
  start _ := ()
  stop _ _ := true
  step _ _ _ := ()

theorem idle_scan (mark : User m → Bool) (ys : History P n m) :
    scan mark (idle P n m) () ys = ((),0) := by
  cases ys <;> simp [scan,idle]

theorem idle_offers (C : Common.Menu m q L) (mark : User m → Bool)
    (fixed : ∀ i, (C.mask i).initial = mark) (k : Nat)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (x : Draw P m q h) (t : Transcript (User m)) :
    offers (fun _ ↦ C) (all m) k (fun _ ↦ mark) (fun _ ↦ idle P n m) D f A x t ↔
      C.chosen k (all m) t = true := by
  have same (i) : restrict mark 0 (C.mask i) = C.mask i := by
    simp [restrict, ← fixed i]
  unfold offers summary position
  simp only [show (idle P n m).start (D.initial x) = () by rfl, idle_scan, same, C.chosen_iff]

theorem captured_check (C : Common.Menu m q L) (mark : User m → Bool)
    (fixed : ∀ i, (C.mask i).initial = mark) (k : Nat)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (x : Draw P m q h)
    (accept : ∀ (i : Wide.Slot q) t,
      let T := (D.derived f).game.run (A (Derived.tags x)) k (switch (i.val+1)) (x,t)
      Game.Accept k true T → Phase.check C (all m) k T = true)
    (d : Seed n (q+1) (q+1)) :
    covered (fun _ ↦ C) (all m) k (fun _ ↦ mark) (fun _ ↦ idle P n m)
      D f (fun t ↦ stage (Partition.singles q) k d (A t)) x := by
  intro y u pass
  apply (idle_offers C mark fixed k _ _ _ _ u).mpr
  let i := (ticket n (q+1) (q+1) d).1
  let p := truncate (K := Bits n) (Nat.le_of_lt i.isLt) (ticket n (q+1) (q+1) d).2
  have c := game_capture D f (A (Derived.tags x)) k p false (Nat.le_succ i.val) (x,y)
  have ok := accept i (cat p y) (c.score.mp pass)
  exact Phase.design_of_check C _ k _ ok (by omega : i.val+1-i.val ≤ 1) c.1 c.2.1

section Family

variable {I : Nat → Type} {P : Nat → Suite} {bits m q h L : Nat → Nat}

def frozen (C : ∀ z : Nat, Nat → Common.Menu (m z) (q z) (L z)) :
    Scheme P (fun _ ↦ Unit) I bits m q (Wide.budget q) L where
  menu z k _ _ := C z k
  initial _ _ _ _ _ := true
  look z _ _ _ := idle (P z) (bits z) (m z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem frozen_rare (C : ∀ z : Nat, Nat → Common.Menu (m z) (q z) (L z))
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (marked : ∀ z k i x, ((C z k).mask i).initial x = true)
    (accept : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
      ∀ (i : Wide.Slot (q z)) t,
        let T := ((generate _ _ _ (hh z) (K z) (e z)).derived (f z)).game.run
          (A z (Derived.tags x)) k (switch (i.val+1)) (x,t)
        Game.Accept k true T → Phase.check (C z k) (all (m z)) k T = true) :
    RareError (fun z ↦ Partition.singles (q z)) (frozen C) hh K e S f A := by
  apply checked
  intro z k pos d
  exact (accept z k pos).mono fun x hx ↦
    captured_check (C z k) (fun _ ↦ true) (fun i ↦ funext (marked z k i)) k _ _ (A z) x hx d

end Family

end Proofs.BeeKEM.Security.Live.Phase.Auto
