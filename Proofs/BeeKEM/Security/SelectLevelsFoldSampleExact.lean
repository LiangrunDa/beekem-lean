module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleEncode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Learning

open Prefix (Word word)

variable {B : Nat} {r : Transcript (User m)} {Ω : Type}

variable {v : Bool → Ω → Transcript (User m)} {x : Fin N → Ω}
    {D : Directory m q B L} {G : Fin B → Prefix.Patch m q}

theorem lock_same {C R : Policy m q} (start : C.initial = R.initial) (same : C.rows t = R.rows t) :
    (Prefix.lock i C).atLog t = (Prefix.lock i R).atLog t := by
  apply congrArg₂ Mask.mk
  · funext b
    simp only [Prefix.lock,start]
  funext j
  simp only [Prefix.lock,same]

theorem Copies.equal (ok : Copies v x D G) (w : Fin B) (C : Policy m q)
    (l : Fin N) (b : Bool) (i : Slot q) :
    ((G w).policy C i).atLog (v b (x l)) = ((D.val w).policy C i).atLog (v b (x l)) := by
  apply lock_same (ok.1 w)
  funext j
  have changed : ((G w).change (v b (x l)) j).value =
      ((D.val w).change (v b (x l)) j).value := by
    rw [Bool.eq_iff_iff,Prefix.Patch.flip_iff,Prefix.Patch.flip_iff,ok.2]
    exact and_iff_left ⟨l,b,rfl⟩
  simp only [Prefix.Patch.apply,changed]

variable (hh : 0 < h) (k : Nat) (i : Slot q) (base : Fin B → Policy m q)
    (p : Transcript (User m) → Prop)

def fail (D : Directory m q B L) (t : Transcript (User m)) : Prop :=
  p t ∧ ¬ ∃ w, Covers (((D.val w).policy (base w) i).atLog t) hh k i t

def clear (v : Bool → Ω → Transcript (User m)) (n : Nat) (D : Directory m q B L) : Set Ω :=
  (Empirical.either v n (fail hh k i base p D))ᶜ

theorem compress (v : Bool → Ω → Transcript (User m)) (n L N : Nat) (x : Fin N → Ω)
    (yes : ∃ D : Directory m q B L, ∀ l, x l ∈ clear hh k i base p v n D) :
    ∃ a : Note m q B L, ∃ refs : Cell q B L → Option (Fin N),
      ∀ l, x l ∈ clear hh k i base p v n (decode a (bank v x refs)) := by
  obtain ⟨D,ok⟩ := yes
  obtain ⟨a,refs,copies⟩ := reconstruct v x D
  refine ⟨a,refs,?_⟩
  rintro l ⟨on,b,xp,no⟩
  refine ok l ⟨on,b,xp,?_⟩
  rintro ⟨w,works⟩
  apply no
  exact ⟨w,by rw [copies.equal w _ l b i]; exact works⟩

end Learning

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
