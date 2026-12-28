module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingPool
public import Proofs.BeeKEMVariants.D1.Index.DeliveryUnique

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {Q M z n : ℕ} {A : Type} {i b : Fin Q} {u : Fin (M+1)}
    {rs us : List Head.Link}
    {tr : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A}

theorem serial_step (tr : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A)
    (i : Fin Q) (u : Fin (M+1)) :
    (Meta.papers tr i.val u).length ≤ (Meta.papers tr (i.val+1) u).length := by
  change (Meta.station tr i u).files.length ≤ (Meta.afterStation tr i u).files.length
  by_cases got : ∃ j, (tr.idx i).plan (tr.cmd i) = .receive u j
  · obtain ⟨_,got⟩ := got
    rcases Meta.received tr got with eq | ⟨_,_,_,eq⟩
    · rw [eq]
    rw [eq,List.length_cons]
    exact Nat.le_succ _
  rw [Meta.quiet tr i u (not_exists.mp got)]

theorem serial_mono (tr : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A)
    (u : Fin (M+1)) {l : ℕ} (le : l ≤ n) (last : n ≤ Q) :
    (Meta.papers tr l u).length ≤ (Meta.papers tr n u).length := by
  induction le with
  | refl => exact le_rfl
  | @step a _ ih =>
    exact (ih (Nat.le_of_succ_le last)).trans (serial_step tr ⟨a,last⟩ u)

theorem older (first : Send.Issued tr i u rs) (earlier : i.val < b.val) :
    (Meta.station tr i u).files.length < (Meta.station tr b u).files.length := by
  have more := serial_mono tr u (show i.val+1 ≤ b.val from earlier) b.isLt.le
  change (Meta.afterStation tr i u).files.length ≤ (Meta.station tr b u).files.length at more
  rw [first,List.length_cons] at more
  exact more

theorem aux_unique (first : Send.Issued tr i u rs) (second : Send.Issued tr b u us)
    (same : (Meta.station tr i u).files.length = (Meta.station tr b u).files.length) :
    i = b ∧ Meta.issued tr i u rs = Meta.issued tr b u us := by
  have time : i = b := by
    apply Fin.ext
    rcases lt_trichotomy i.val b.val with h | h | h
    · exact ((older first h).ne same).elim
    · exact h
    exact ((older second h).ne same.symm).elim
  subst b
  exact ⟨rfl,(List.cons.inj (first.symm.trans second)).1⟩

end Bill
end BeeKEMVariants.Dynamic.D1Transit
