module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyProjection
public import Proofs.BeeKEM.Security.PhaseLearningTeachStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common
open Neighborhood (merge)

namespace Teach.Plan

variable {m q W B k : Nat} {v u : Transcript (User m)} {a : Fin B}
    {pool : Set (Transcript (User m))} {C : Plan m q B W}

def Linked (C : Plan m q B W) (v : Transcript (User m)) (a : Fin B)
    (pool : Set (Transcript (User m))) : Prop :=
  ∀ u ∈ pool, C.keep u = true → C.group u = a → Preserves C.field v u

def Wallets (C : Plan m q B W) (v : Transcript (User m)) (a : Fin B)
    (pool : Set (Transcript (User m))) (k : Nat) : Prop :=
  ∀ u ∈ pool, C.keep u = true → C.group u = a → ∀ x z, Query.compromise x z ∈ v.log →
    ((least q u).initial x = true → k ≤ Scan.later v.log z x (Scan.lastAdd v.log z x)) ∧
    ∀ j, (least q u).row j = true → C.field.row v j = C.field.row u j →
      j.val+1 ∈ z → Query.update x (j.val+1) ∈ v.log → k ≤ Scan.issuedAfter v.log z x (j.val+1)

theorem wallets_iff :
    C.Wallets v a pool k ↔ ∀ u ∈ pool, (C.project v u a).OutsideWallet v.log k := by
  constructor
  · intro clear u hu x z leak
    constructor
    · intro mark
      obtain ⟨ok,eq,yes⟩ := (C.project_initial v u a x).mp mark
      exact (clear u hu ok eq x z leak).1 yes
    intro j mark
    obtain ⟨ok,eq,yes,same⟩ := (C.project_row v u a j).mp mark
    exact (clear u hu ok eq x z leak).2 j yes same
  intro clear u hu ok eq x z leak
  obtain ⟨init,row⟩ := clear u hu x z leak
  exact ⟨fun yes ↦ init ((C.project_initial v u a x).mpr ⟨ok,eq,yes⟩),
    fun j yes same ↦ row j ((C.project_row v u a j).mpr ⟨ok,eq,yes,same⟩)⟩

theorem Compatible.wallets (ok : C.Compatible v a pool k) : C.Wallets v a pool k :=
  wallets_iff.mpr fun u mem ↦ (ok u mem).2.2.down
    (fun _ hit ↦ Bool.or_eq_true_iff.mpr (.inr hit))
    (fun _ hit ↦ Bool.or_eq_true_iff.mpr (.inr hit))

theorem Wallets.self (ok : C.Wallets v (C.group v) pool k)
    (live : v ∈ pool) (keep : C.keep v = true) : (least q v).OutsideWallet v.log k := by
  intro x z leak
  obtain ⟨leaf,line⟩ := ok v live keep rfl x z leak
  exact ⟨leaf,fun j on ↦ line j on rfl⟩

theorem Wallets.compatible (ok : C.Wallets v a pool k) (links : C.Linked v a pool)
    (self : (least q v).OutsideWallet v.log k) : C.Compatible v a pool k := by
  intro u hu
  have closedSelf := closed q v
  have closedPeer := project_rostered (links u hu)
  have clear := wallets_iff.mp ok u hu
  refine ⟨fun _ need ↦ Bool.or_eq_true_iff.mpr (.inl (active need)),?_,?_⟩
  · intro s hit
    rcases Bool.or_eq_true_iff.mp hit with left | right
    · obtain ⟨leaf,row⟩ := closedSelf s left
      exact ⟨fun x h ↦ Bool.or_eq_true_iff.mpr (.inl (leaf x h)),
        fun j h ↦ Bool.or_eq_true_iff.mpr (.inl (row j h))⟩
    obtain ⟨leaf,row⟩ := closedPeer s right
    exact ⟨fun x h ↦ Bool.or_eq_true_iff.mpr (.inr (leaf x h)),
      fun j h ↦ Bool.or_eq_true_iff.mpr (.inr (row j h))⟩
  intro x z leak
  obtain ⟨leaf,row⟩ := self x z leak
  obtain ⟨leaf',row'⟩ := clear x z leak
  exact ⟨fun hit ↦ (Bool.or_eq_true_iff.mp hit).elim leaf leaf',
    fun j hit ↦ (Bool.or_eq_true_iff.mp hit).elim (row j) (row' j)⟩

theorem compatible_iff_wallets (live : v ∈ pool) (keep : C.keep v = true)
    (links : C.Linked v (C.group v) pool) :
    C.Compatible v (C.group v) pool k ↔ C.Wallets v (C.group v) pool k :=
  ⟨Compatible.wallets,fun ok ↦ ok.compatible links (ok.self live keep)⟩

theorem pairwise_of_wallets {keys : KeysUsed m q B W}
    (listed : ∀ v ∈ pool, Game.Accept k true v → Listed keys C v)
    (keep : ∀ v ∈ pool, Game.Accept k true v → C.keep v = true)
    (links : ∀ v ∈ pool, Game.Accept k true v → C.Linked v (C.group v) pool)
    (ok : ∀ v ∈ pool, Game.Accept k true v → C.Wallets v (C.group v) pool k) :
    C.Pairwise k keys pool pool :=
  pairwise_of_compat listed keep fun v live win ↦
    (compatible_iff_wallets live (keep v live win) (links v live win)).mpr (ok v live win)

end Teach.Plan

end Proofs.BeeKEM.Security.Live.Phase.Learning
