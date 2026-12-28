module

public import Proofs.BeeKEM.Security.SelectLevelsRankedMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

variable {R B d L N W : Nat} {i : Slot q} {t : Transcript (User m)}
    (ref : Fin W → Code m q h)

def Near (k R B : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ b, ∃ M : Profile m q, (Evidence.byLog q h k t).Valid M ∧ M.keep i = h ∧
    (∀ j, M.keep j ≤ h) ∧ (edits i t (ref b).base M).card ≤ R ∧ (ref b).cost i t M ≤ B

def pending (k R B : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ Near ref k R B i t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k

structure Rich (C : Deck m q h L) (i : Slot q) (R B : Nat) : Prop where
  paid : ∀ a, ∃ b, C.base a = (ref b).base ∧ ∀ t, (ref b).cost i t (C.profile i a) ≤ B
  get : ∀ (t : Transcript (User m)) (M : Profile m q) (b : Fin W),
    (∀ j, M.keep j ≤ h) → i.val ≤ q-1 → (touched i t.log).card ≤ q-1 →
    (edits i t (ref b).base M).card ≤ R → (ref b).cost i t M ≤ B →
    ∃ a, C.base a = (ref b).base ∧ Agrees (touched i t.log) M (C.trial a)

variable (T : CoveringArray.Table (Coord m q) N) (pos : 0 < B)

noncomputable def deck (pos : 0 < B) (i : Slot q) (R : Nat) : Deck m q h (W*(N*(N*width R B))) where
  base a := (ref (finProdFinEquiv.symm a).1).base
  trial a :=
    let p : Fin W × Fin (N*(N*width R B)) := finProdFinEquiv.symm a
    let z : Fin N × Fin (N*width R B) := finProdFinEquiv.symm p.2
    let w : Fin N × Fin (width R B) := finProdFinEquiv.symm z.2
    (ref p.1).decode (T z.1) (listings h pos i R (T w.1) w.2)

theorem rich (mask : Biased.Covers d R T) (bound : q-1 ≤ d*R) :
    Rich ref (deck ref T pos i R) i R B := by
  constructor
  · intro a
    obtain ⟨⟨b,k⟩,rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨u,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨v,z⟩,rfl⟩ := finProdFinEquiv.surjective j
    refine ⟨b,?_,fun t ↦ ?_⟩
    · simp only [deck,Equiv.symm_apply_apply]
    simp only [Deck.profile,deck,Equiv.symm_apply_apply]
    exact ((ref b).affordable i t _ _).trans ((listed h pos i R (T v)).paid z)
  intro t M b cap len few small paid
  obtain ⟨a,u,z,eq⟩ := reach pos mask (len.trans bound) (ref b) cap (few.trans bound) small paid
  refine ⟨finProdFinEquiv (b,finProdFinEquiv (a,finProdFinEquiv (u,z))),?_⟩
  simpa only [deck,Equiv.symm_apply_apply,true_and] using eq

variable {ref} {C : Deck m q h L} {k r b : Nat}

theorem Rich.shrink (ok : Rich ref C i R B) (le : r ≤ R) : Rich ref C i r B :=
  ⟨ok.paid,fun t M a cap len few small ↦ ok.get t M a cap len few (small.trans le)⟩

theorem Near.mono (ok : Near ref k r b i t) (le : r ≤ R) (ge : b ≤ B) :
    Near ref k R B i t := by
  obtain ⟨a,M,v,deep,cap,small,paid⟩ := ok
  exact ⟨a,M,v,deep,cap,small.trans le,paid.trans ge⟩

theorem Near.close (ok : Near ref k R B i t) :
    Nearby.Near (fun a ↦ (ref a).base) k R i t := by
  obtain ⟨a,M,v,deep,cap,small,_⟩ := ok
  exact ⟨a,M,v,deep,cap,small⟩

theorem Near.full (ok : Near ref k R B i t) :
    (Evidence.byLog q h k t).optimal.keep i = h := ok.close.full

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
