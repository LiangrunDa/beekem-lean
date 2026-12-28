module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialSlice

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

theorem single (B : ℕ) (z : Device) (p : ℕ × ℕ) :
    z.t.bank.cap ≤ (z.insertOne B p).t.bank.cap := by
  have up : z.t.bank.cap ≤ (z.t.bank.raise B).cap := by
    rw [Bank.raise]
    split <;> try rfl
    simp only
    omega
  unfold Device.insertOne Table.install
  dsimp only
  split <;> simp only [Bank.step,Bank.add] <;> split <;> exact up

theorem rise (B : ℕ) (z : Device) (rs : Rows) :
    z.t.bank.cap ≤ (rs.foldl (Device.insertOne B) z).t.bank.cap := by
  induction rs generalizing z with
  | nil => exact Nat.le_refl _
  | cons p rs ih => exact (single B z p).trans (ih _)

theorem cap_up (B : ℕ) (q : Fin Q) (x : Fin M) :
    (machine tr B q.val x).t.bank.cap ≤ (machine tr B (q.val+1) x).t.bank.cap := by
  rw [machine,machine,next,append]
  exact rise ..

def total (B n : ℕ) (x : Fin M) :=
  (((List.finRange Q).take n).map fun q ↦
    HotWire.committed tr q x * (2 + (machine tr B (q.val+1) x).t.bank.cap)).sum

theorem total_step (B : ℕ) (q : Fin Q) (x : Fin M) :
    total tr B (q.val+1) x = total tr B q.val x +
      HotWire.committed tr q x * (2 + (machine tr B (q.val+1) x).t.bank.cap) := by
  simp only [total,Home.segment,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero]
theorem prefix_bound (B : ℕ) (bound : n ≤ Q) (x : Fin M) :
    total tr B n x ≤ ((tr.base n).state.hist.inbox x).card *
      (2 + (machine tr B n x).t.bank.cap) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let q : Fin Q := ⟨m,bound⟩
    have up := cap_up tr B q x
    have prev := ih (Nat.le_of_succ_le bound)
    change total tr B q.val x ≤ ((tr.base q.val).state.hist.inbox x).card *
      (2 + (machine tr B q.val x).t.bank.cap) at prev
    rw [← tr.old] at prev
    have h := prev.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left up 2))
    have add : ((tr.idx q).state.hist.inbox x).card + HotWire.committed tr q x =
        ((tr.base (q.val+1)).state.hist.inbox x).card := by
      rw [HotWire.committed,Finset.card_sdiff_of_subset ((tr.log_inc q).hist.inbox x)]
      exact Nat.add_sub_of_le (Finset.card_le_card ((tr.log_inc q).hist.inbox x))
    rw [show m+1 = q.val+1 from rfl,total_step,← add,Nat.add_mul]
    exact Nat.add_le_add_right h _
def total_rows (n : ℕ) (x : Fin M) :=
  ((log tr n x).map fun p ↦ (names p.2).length).sum

theorem exact_rows (bound : n ≤ Q) (x : Fin M) :
    (rows (log tr n x)).length = total_rows tr n x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let q : Fin Q := ⟨m,bound⟩
    rw [show m+1 = q.val+1 from rfl,total_rows,next,append_rows,List.length_append,
      List.map_append,List.sum_append,ih (Nat.le_of_succ_le bound)]
    apply congrArg (_ + ·)
    cases eq : request tr q x with
    | none => rfl
    | some p =>
      obtain ⟨b,e,_,_,rfl⟩ := source tr eq
      change (rows [report tr q.val b e]).length = (names (response tr q.val b e)).length + 0
      rw [rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.add_zero,count_report]
theorem early {bit : Bool} (stop : tr.cmd b = .inl bit)
    (le : b.val ≤ n) (bound : n ≤ Q) (x : Fin M) (B : ℕ) :
    log tr n x = log tr b.val x ∧ total tr B n x = total tr B b.val x := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | @step v lower ih =>
    let c : Fin Q := ⟨v,bound⟩
    have cmd : tr.cmd c = .inl bit :=
      (congrArg tr.client.move (tr.same c).2.1).trans (Home.stopped tr stop lower c.isLt.le).1
    have zero := HotWire.none_added tr (HotWire.refused tr (show
      (tr.idx c).plan (tr.cmd c) = .deny by rw [cmd]; rfl)) x
    rw [show v.succ = c.val+1 from rfl,stopped tr cmd,total_step,zero,Nat.zero_mul,Nat.add_zero]
    exact ih (Nat.le_of_succ_le bound)
theorem mass (n : ℕ) (x : Fin M) : (packets (log tr n x)).length + total_rows tr n x ≤
    Directory.Archive.charged (packets (log tr n x)) := by
  unfold total_rows
  induction (log tr n x) with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have one := relations p.2
    simp only [packets,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,
      List.length_map,Directory.Archive.charged,List.map_append,List.sum_append] at ih ⊢
    unfold Directory.Archive.charged at one
    omega
theorem published (pub : tr.Posted b e) :
    Puts tr b e.author [number (Meta.causal tr b e).name] := by
  refine ⟨?_,(HotWire.sent_committed tr pub).symm⟩
  let st := (tr.idx b).state
  let after := Meta.afterState tr b
  have stable : (st.hist.inbox e.author).image (address after) =
      (st.hist.inbox e.author).image (address st) := by
    apply Finset.image_congr
    intro j old
    exact address_stable (tr.certified b).valid (tr.log_inc b) (st.hist.sub _ old)
  have inbox : after.hist.inbox e.author = insert st.hist.rank (st.hist.inbox e.author) := by
    unfold after
    rw [Meta.history_eq tr pub,History.publish_inbox]
  change insert (number (Meta.causal tr b e).name) (marks st e.author) = marks after e.author
  rw [marks,marks,D1Paid.received,D1Paid.received,inbox,Finset.image_insert,stable,
    Finset.image_insert]
  rfl
end Proofs.BeeKEM.Variants.C1.Material
