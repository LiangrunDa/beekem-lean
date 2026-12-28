module

public import Proofs.BeeKEM.PPT.Frontier.Panel
public import Proofs.BeeKEM.PPT.Ideal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune (install)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.Direct (cuts)
open Pack.Keyed (Policy)
open Oracle.RandomBits (clipped)

private theorem whole_stage {D : Suite} {n M Q : Nat} (k : Nat) (d : Phase.Seed n 1 Q)
    (A : Wide.Player D n M) :
    Phase.stage (Phase.Partition.whole Q) k d A = Phase.player k Q Fin.elim0 A := by
  have empty (lo hi : Nat) (front : Fin lo → Bits n) (hl : lo = 0) (hr : hi = Q) :
      Phase.player k hi front A = Phase.player k Q Fin.elim0 A := by
    subst lo hi
    have eq : front = Fin.elim0 := funext fun i ↦ i.elim0
    rw [eq]
  unfold Phase.stage Phase.segment
  apply empty <;> simp [Phase.Partition.left, Phase.Partition.right, Phase.Partition.whole]

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    (H : Book m q L w) (S : Setup P bits)
    (B : Nat → Phase.Private.Original P bits m σ r)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool)

def rawPlan :
    RawPlans P bits m q (Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) L) q) :=
  Phase.Randomize.raw (Phase.Private.count r) (H.rawBranch (Varying.positive q) S B c) false

def flexPlan :
    FlexPlans P bits m q (Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) L) q) :=
  Phase.Randomize.flex (Phase.Private.count r) (H.flexBranch (Varying.positive q) S U c) false

def bookPolicy (P : Nat → Suite) (z k a : Nat) :
    Policy (P z) (m z) (q z) (Varying.height q z) (L z) :=
  install (P z) (Varying.height q z) (H.positive z)
    (H.field a z (clipped q z k)) (H.rows a z (clipped q z k))

def rawCell (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Fin (L z))
    (s : Fin (q z + 1)) (b : Bool) :=
  Policy.original (bookPolicy H P z k a.val) (Varying.positive q z) (S.fill z) k
    (S.pad z) (S.e z)
    (Phase.player k (q z + 1) Fin.elim0 (rawPlayer q (B (clipped q z k)) a.val z))
    c (finProdFinEquiv (i,s)) b

def flexCell (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Fin (L z))
    (s : Fin (q z + 1)) (b : Bool) :=
  Policy.exported (fun _ ↦ bookPolicy H P z k a.val) (Varying.positive q z) (S.fill z) k
    (S.pad z) (S.e z) (S.enc z)
    (fun t ↦ Phase.player k (q z + 1) Fin.elim0 (flexPlayer (U (clipped q z k)) a.val z t))
    c (finProdFinEquiv (i,s)) b

theorem rawPlan_value (z k : Nat) :
    rawPlan H S B c z k =
      Phase.collect (L := Phase.width bits q (fun _ ↦ 1) L z) (Q := q z + 1)
        fun a : Fin (Phase.Private.count r z) ↦
          Phase.collect (L := L z) (Q := q z + 1)
            fun _ : Phase.Seed (bits z) 1 (q z + 1) ↦
              fun t b ↦ rawCell H S B c z k a (finProdFinEquiv.symm t).1
                (finProdFinEquiv.symm t).2 b := by
  unfold rawPlan Phase.Randomize.raw Book.rawBranch Book.rawTests Phase.ByKey.rawTests
  apply congrArg Phase.collect
  funext a
  apply congrArg Phase.collect
  funext d t b
  simp only [cuts, whole_stage, rawCell, Prod.mk.eta, Equiv.apply_symm_apply]
  rfl

theorem flexPlan_value (z k : Nat) :
    flexPlan H S U c z k =
      Phase.collect (L := Phase.width bits q (fun _ ↦ 1) L z) (Q := q z + 1)
        fun a : Fin (Phase.Private.count r z) ↦
          Phase.collect (L := L z) (Q := q z + 1)
            fun _ : Phase.Seed (bits z) 1 (q z + 1) ↦
              fun t b ↦ flexCell H S U c z k a (finProdFinEquiv.symm t).1
                (finProdFinEquiv.symm t).2 b := by
  unfold flexPlan Phase.Randomize.flex Book.flexBranch Book.flexTests Phase.ByKey.flexTests
  apply congrArg Phase.collect
  funext a
  apply congrArg Phase.collect
  funext d t b
  simp only [cuts, whole_stage, flexCell, Prod.mk.eta, Equiv.apply_symm_apply]
  rfl

theorem rawPlan_shape : RawShape S (rawPlan H S B c) :=
  fun _ _ _ _ ↦ ⟨rfl, rfl⟩

theorem flexPlan_shape : FlexShape S (flexPlan H S U c) :=
  fun _ _ _ _ ↦ rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
