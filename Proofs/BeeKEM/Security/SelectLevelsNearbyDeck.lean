module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyEdit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

structure Deck (m q h L : Nat) where
  base : Fin L → Seed m q h
  trial : Fin L → Seed m q h

variable {d R L W : Nat} {i j : Slot q} {M : Profile m q}
    {t : Transcript (User m)} {c : Seed m q h}

variable {N J : Nat} (ref : Fin W → Seed m q h)

def Deck.profile (D : Deck m q h L) (i : Slot q) (a : Fin L) := encode i (D.trial a)

structure Deck.Rich (D : Deck m q h L) (R : Nat) : Prop where
  listed : ∀ a, ∃ b, D.base a = ref b
  get : ∀ (i : Slot q) (t : Transcript (User m)) (M : Profile m q) (b : Fin W),
    (∀ j, M.keep j ≤ h) → (touched i t.log).card ≤ q-1 → (edits i t (ref b) M).card ≤ R →
    ∃ a, D.base a = ref b ∧ Agrees (touched i t.log) M (D.trial a)

theorem Deck.Rich.shrink {D : Deck m q h L} {r : Nat} (rich : D.Rich ref R) (le : r ≤ R) :
    D.Rich ref r :=
  ⟨rich.listed,fun i t M b cap few ok ↦ rich.get i t M b cap few (ok.trans le)⟩

variable (T : CoveringArray.Table (Coord m q) N) (Y : Fin J → Colors q h)

def deck : Deck m q h (W*(N*J)) where
  base a := ref (finProdFinEquiv.symm a).1
  trial a :=
    let p : Fin W × Fin (N*J) := finProdFinEquiv.symm a
    let uv : Fin N × Fin J := finProdFinEquiv.symm p.2
    change (ref p.1) (T uv.1) (Y uv.2)

theorem rich (hh : 0 < h) (mask : Biased.Covers d R T) (paint : Covers R Y)
    (bound : q-1 ≤ d*R) : (deck ref T Y).Rich ref R := by
  refine ⟨fun a ↦ ⟨(finProdFinEquiv.symm a).1,rfl⟩,?_⟩
  intro i t M b cap few close
  obtain ⟨u,v,agree⟩ := reach hh mask paint cap (few.trans bound) close
  refine ⟨finProdFinEquiv (b,finProdFinEquiv (u,v)),?_⟩
  simpa only [deck,Equiv.symm_apply_apply,true_and] using agree

def Near (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ b, ∃ M : Profile m q, (Evidence.byLog q h k t).Valid M ∧ M.keep i = h ∧
    (∀ j, M.keep j ≤ h) ∧ (edits i t (ref b) M).card ≤ R

def pending (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ Near ref k R i t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k

variable {ref} {k r : Nat}

theorem Near.mono (ok : Near ref k r i t) (le : r ≤ R) : Near ref k R i t := by
  obtain ⟨b,M,v,d,cap,small⟩ := ok
  exact ⟨b,M,v,d,cap,small.trans le⟩

theorem Near.full (ok : Near ref k R i t) :
    (Evidence.byLog q h k t).optimal.keep i = h := by
  obtain ⟨_,M,v,deep,_⟩ := ok
  have le := v.le_optimal i
  rw [deep,min_self] at le
  exact le_antisymm (Evidence.optimal_le _ _) le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
