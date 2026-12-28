module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialGuard

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

open Head.Relay

theorem sub (bound : n ≤ Q) (x : Fin M) :
    List.Sublist (bought tr n x) (Material.log tr n x) := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ m ih =>
    let q : Fin Q := ⟨m,bound⟩
    rw [show m+1 = q.val+1 from rfl,carry,Material.next]
    refine List.Sublist.append (ih q.isLt.le) ?_
    simp only [keep]
    split
    · split
      · exact List.Sublist.refl _
      exact List.nil_sublist _
    exact List.nil_sublist _

theorem grows (le : j ≤ n) (last : n ≤ Q) (x : Fin M) :
    D1Paid.received (tr.base j).state x ⊆ D1Paid.received (tr.base n).state x :=
  (Finset.image_subset_image_iff Material.injective).mp (Material.grows
    (tr.sound j (le.trans last)).valid (Home.progress tr le last) x)

theorem settled (bound : n ≤ Q) {v : Material.Report M} (hv : v ∈ bought tr n x) :
    (Material.names v.2).toFinset ⊆ D1Paid.received (tr.base n).state x := by
  induction n with
  | zero => simp [bought] at hv
  | succ m ih =>
    let q : Fin Q := ⟨m,bound⟩
    rw [show m+1 = q.val+1 from rfl,carry,List.mem_append] at hv
    rcases hv with old | now
    · exact (ih q.isLt.le old).trans (grows tr (Nat.le_succ _) bound x)
    have got := Option.mem_toList.mp now
    have yes : ∃ i, (tr.idx q).plan (tr.cmd q) = .receive x i := by
      unfold keep at got
      split at got
      · split at got
        · subst_vars
          exact ⟨_,by assumption⟩
        contradiction
      contradiction
    obtain ⟨i,hit⟩ := yes
    obtain ⟨b,u,e,src,eq⟩ := accepted tr hit
    obtain rfl := Option.some.inj (got.symm.trans eq)
    exact paid_reply tr hit src

def trial (n : ℕ) (x : Fin M) (b : Fin Q) (e : Event (Fin M)) :=
  bought tr n x ++ [Material.report tr n b e]

theorem subset (last : n ≤ Q) (x : Fin M) (b : Fin Q) (e : Event (Fin M)) :
    List.Sublist (trial tr n x b e) (Material.bundle tr n x b e) :=
  (sub tr last x).append_right _

theorem preview {B : ℕ} (wide : 0 < B) (pub : tr.Posted b e) (prior : b.val < n) (last : n ≤ Q)
    (x : Fin M) (cache : Ptr (Fin M) → Option Bool) :
    let done := D1Paid.received (tr.base n).state x
    let read (ps : List (Material.Report M)) :=
      HotWire.indexed (Meta.causal tr b e) (D1Paid.done done)
        (Material.press B (Material.device B ps) done) cache
    read (trial tr n x b e) = read (Material.bundle tr n x b e) := by
  have valid := Material.trusted tr pub prior last x
  have buy := subset tr last x b e
  have found : Material.report tr n b e ∈ trial tr n x b e := by simp [trial]
  exact (Material.indexed tr wide (fun p hp ↦ valid p (buy.subset hp)) found _ cache).trans
    (Material.indexed tr wide valid (buy.subset found) _ cache).symm

theorem staged (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    ∃ b r e, Home.Origin tr q.val i b r e ∧
      bought tr (q.val+1) x = trial tr q.val x b e := by
  obtain ⟨b,r,e,src,eq⟩ := accepted tr hit
  exact ⟨b,r,e,src,by rw [carry,eq]; rfl⟩

theorem rollback (skip : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive x i) :
    bought tr (q.val+1) x = bought tr q.val x := by
  have none : keep tr q x = none := by
    rw [keep]
    cases d : (tr.idx q).plan (tr.cmd q) with
    | receive y j =>
      have diff : y ≠ x := by intro eq; subst y; exact skip j d
      exact ite_eq_right diff
    | _ => rfl
  rw [carry,none]
  exact List.append_nil _

end Proofs.BeeKEM.Variants.C1.ChainMaterial
