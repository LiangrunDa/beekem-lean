module

public import Proofs.BeeKEM.Security.SelectLevelsStrataApart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)
open LeafChoice (blocked)

variable {t : Transcript (User m)} {i j u : Slot q} {x : User m}
    {k R W d : Nat} {hh : 0 < h} {M N : Profile m q}

open Levels.Retention.Pairing (Matching Clear)
open TracePlan (Contains)

variable {S : Finset (Slot q)} {G : Finset (Slot q × Slot q)}

open LeafChoice (references choices price)

def WithinBudget (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ G, Matching (apart (required hh i t) (Evidence.byLog q h k t).optimal)
    (touched i t.log).toRight G → (blocked k t).card + G.card ≤ R

theorem rows_iff (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    (∃ d ≤ h, (blocked k t).card + (rows hh k i t d).card ≤ R) ↔ WithinBudget hh k R i t := by
  have le := Retention.upper (Retention.mandatory hh top)
  constructor
  · rintro ⟨d,_,low⟩ G g
    exact (Nat.add_le_add_left (apart_le le d g) _).trans low
  intro ok
  obtain ⟨d,cap,G,g,size⟩ := best_height (touched i t.log).toRight
    (TracePlan.required_cap hh i t) le
  exact ⟨d,cap,by rw [rows,size]; exact ok _ g⟩

def join {V : Nat} (A : Fin W → Seed m q h) (B : Fin V → Seed m q h) :
    Fin (W+V) → Seed m q h :=
  fun x ↦ Sum.elim A B (finSumFinEquiv.symm x)

theorem join_iff {V : Nat} (A : Fin W → Seed m q h) (B : Fin V → Seed m q h) :
    Near (join A B) k R i t ↔ Near A k R i t ∨ Near B k R i t := by
  unfold Near join
  constructor
  · rintro ⟨x,ok⟩
    cases e : finSumFinEquiv.symm x with
    | inl a => rw [e] at ok; exact .inl ⟨a,ok⟩
    | inr b => rw [e] at ok; exact .inr ⟨b,ok⟩
  rintro (⟨a,ok⟩|⟨b,ok⟩)
  · refine ⟨finSumFinEquiv (.inl a),?_⟩
    rw [Equiv.symm_apply_apply]
    exact ok
  refine ⟨finSumFinEquiv (.inr b),?_⟩
  rw [Equiv.symm_apply_apply]
  exact ok

def catalog (m q : Nat) (hh : 0 < h) :=
  join (references hh (choices m q)) (flat m q)

def Fits (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  price hh k i t ≤ R ∨ WithinBudget hh k R i t

theorem catalog_iff (run : Replay.RealLog q hh k t) :
    Near (catalog m q hh) k R i t ↔
      (Evidence.byLog q h k t).optimal.keep i = h ∧ Fits hh k R i t := by
  rw [catalog,join_iff,LeafChoice.four_iff hh,flat_iff run,← and_or_left]
  exact and_congr_right fun top ↦ or_congr_right (rows_iff hh top)

theorem fits_of_height (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (d : Fin (h+1)) (le : (blocked k t).card + (rows hh k i t d.val).card ≤ R) :
    Fits hh k R i t :=
  .inr ((rows_iff hh top).mp ⟨_,Nat.le_of_lt_succ d.isLt,le⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
