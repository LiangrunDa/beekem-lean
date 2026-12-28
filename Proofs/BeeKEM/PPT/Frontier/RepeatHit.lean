module

public import Proofs.BeeKEM.PPT.Frontier.RepeatBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open Replay.Mixed (Seed encode Agrees)
open Cover (touched)

namespace Digits

theorem subsample (h : Nat) (x : Fin (h+1)) :
    ∃ v : Bits (length h), digit h (rank _ v).val = x := by
  have le : h+1 ≤ 2 ^ length h := Nat.le_pow_clog (by decide) _
  let y := (⟨x.val,x.isLt.trans_le le⟩ : Fin (2 ^ length h))
  refine ⟨(rank _).symm y,?_⟩
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (min_eq_right (Nat.le_of_lt_succ x.isLt))

theorem onto (u : Seed M Q h) :
    ∃ v, seed M Q h v = u := by
  choose f hf using fun i ↦ subsample h (u.2 i)
  let w : Fin ((Q+1) * length h) → Bool :=
    fun j ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let v : Bits (width M Q h) := Fin.addCases u.1 w
  refine ⟨v, Prod.ext ?_ ?_⟩
  · funext j
    change Fin.addCases u.1 w (Fin.castAdd ((Q+1)*length h) j) = u.1 j
    rw [Fin.addCases_left]
  funext i
  have eq : v ∘ place M h i = f i := by
    funext j
    change Fin.addCases u.1 w (Fin.natAdd (M+1) (finProdFinEquiv (i,j))) = f i j
    rw [Fin.addCases_right]
    simp only [w,Equiv.symm_apply_apply]
  dsimp only [seed]
  rw [eq,hf]

theorem seeded (R : Profile M Q) (i : Wide.Slot Q) (eq : R.keep i = h)
    (bound : ∀ j, R.keep j ≤ h) :
    ∃ j : Fin (2 ^ width M Q h), sheet h i j = Evidence.trim h i R := by
  let y : Seed M Q h := (R.initial, fun j ↦ ⟨R.keep j,Nat.lt_succ_of_le (bound j)⟩)
  obtain ⟨v,e⟩ := onto y
  refine ⟨rank _ v,?_⟩
  rw [sheet,Equiv.symm_apply_apply,e,encode,Evidence.trim]
  congr 1
  funext j
  rcases lt_trichotomy j i with lt|rfl|lt
  · simp only [y,ite_eq_right lt.ne,ite_eq_left lt,ite_eq_left lt.le,min_eq_left (bound _)]
  · simp [eq]
  · simp [lt.ne',lt.not_ge,lt.not_gt]

def possible (h k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) : Prop :=
  (Evidence.byLog Q h k t).optimal.keep i = h

theorem hit_iff (h k : Nat) (i : Wide.Slot Q) (x : Transcript (User M)) :
    (∃ j, probe h k i x j = true) ↔ possible h k i x := by
  simp only [probe_iff]
  let E := Evidence.byLog Q h k x
  constructor
  · rintro ⟨j,yes⟩
    exact TracePlan.full_of_valid yes (Replay.Mixed.deep _ _).ge
  intro eq
  obtain ⟨j,hit⟩ := seeded E.optimal i eq E.optimal_le
  exact ⟨j, hit.symm ▸ E.optimal_valid.trim i⟩

end Digits

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
