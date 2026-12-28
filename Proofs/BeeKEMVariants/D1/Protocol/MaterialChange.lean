module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialMark

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}
variable {B : ℕ} {z : Device}

theorem unchanged {fromBits toBits : View} {c d : ℕ → ℕ} {w : ℕ}
    (sub : fromBits ⊆ toBits) (only : toBits ⊆ insert i fromBits)
    (keep : ∀ j ∈ fromBits, d j = c j) (off : d i / B ≠ w) :
    Codes.mask B d toBits w = Codes.mask B c fromBits w := by
  ext k
  constructor
  · intro hit
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨mem,pos⟩ := Finset.mem_filter.mp hj
    have old := (Finset.mem_insert.mp (only mem)).resolve_left (fun same ↦ off (same ▸ pos))
    rw [keep j old] at pos eq
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨old,pos⟩,eq⟩
  intro hit
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hit
  obtain ⟨mem,pos⟩ := Finset.mem_filter.mp hj
  rw [← keep j mem] at pos eq
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨sub mem,pos⟩,eq⟩

def used (B : ℕ) (z : Device) (s : View) := Codes.mask B z.c (z.t.bank.later ∩ s)
def need (B : ℕ) (z : Device) (g : ℕ) := Codes.mask B z.c (z.t.slow g)

theorem added (ok : z.Good B) (s : View) (g i : ℕ) :
    let next := z.insertOne B (g,i)
    (∀ j ∈ z.t.bank.later, next.c j = z.c j) ∧
    (∀ a, a ≠ g → next.t.debt s a = z.t.debt s a ∧ need B next a = need B z a) ∧
    (∀ w, next.c i / B ≠ w → used B next s w = used B z s w ∧
      need B next g w = need B z g w) := by
  intro next
  have keep : ∀ j ∈ z.t.bank.later, next.c j = z.c j := (ok.2.install B g i).2
  have slow (a : ℕ) : next.t.slow a = if (z.t.bank.raise B).defer i ∧ a = g then
      insert i (z.t.slow a) else z.t.slow a := by
    simp only [next,Device.insertOne,Table.install]
    split <;> by_cases h : a = g <;> simp [*]
  have later : next.t.bank.later = if (z.t.bank.raise B).defer i then
      insert i z.t.bank.later else z.t.bank.later := by
    have hold : (z.t.bank.raise B).later = z.t.bank.later := by unfold Bank.raise; split <;> rfl
    simp only [next,Device.insertOne,Table.install,Bank.step,Bank.add]
    split <;> simp [*]
  refine ⟨keep,?_,?_⟩
  · intro a diff
    constructor
    · change (z.t.install B g i).debt s a = _
      simp [Table.debt_install,diff]
    funext w
    rw [need,need,slow,ite_eq_right (fun h ↦ diff h.2)]
    have eq : (z.t.slow a).filter (fun j ↦ next.c j / B = w) =
        (z.t.slow a).filter (fun j ↦ z.c j / B = w) :=
      Finset.filter_congr fun j mem ↦ by rw [keep j (ok.1.coded a mem)]
    rw [Codes.mask,Codes.mask,eq]
    exact Finset.image_congr (fun j mem ↦ by
      rw [keep j (ok.1.coded a (Finset.mem_filter.mp mem).1)])
  intro w off
  constructor
  · apply unchanged (i := i) _ _ (fun j mem ↦ keep j (Finset.mem_inter.mp mem).1) off
    · rw [later]
      split
      · exact Finset.inter_subset_inter (Finset.subset_insert _ _) (Finset.Subset.refl _)
      exact Finset.Subset.refl _
    intro j hj
    obtain ⟨mem,yes⟩ := Finset.mem_inter.mp hj
    rw [later] at mem
    split at mem
    · rw [Finset.mem_insert] at mem
      exact Finset.mem_insert.mpr (mem.imp_right (fun h ↦ Finset.mem_inter.mpr ⟨h,yes⟩))
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨mem,yes⟩)
  apply unchanged (i := i) _ _ (fun j mem ↦ keep j (ok.1.coded g mem)) off
  · rw [slow]
    split <;> simp
  rw [slow]
  split <;> simp
theorem touched (ok : z.Good B) (s : View) (i : ℕ) :
    (∀ g, z.t.debt (flip s i) g + (if g ∈ z.t.watch i ∧ i ∉ s then 1 else 0) =
      z.t.debt s g) ∧
    (∀ w, z.c i / B ≠ w → used B z (flip s i) w = used B z s w) :=
  ⟨ok.1.debt_mark s i,fun w neq ↦ Codes.one_write _ _ _ _ _ w neq⟩

def changes (z : Device) (keys : List ℕ) :=
  (keys.map fun i ↦ 2 + (z.t.watch i).card).sum

theorem limit (ok : z.Good B) (keys : List ℕ) :
    changes z keys ≤ keys.length * (2 + z.t.bank.cap) := by
  induction keys with
  | nil => simp [changes]
  | cons h ks ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Nat.add_le_add_left (ok.1.limits.1 h) 2) ih

theorem costs (wide : 0 < B) (rs : List (Report M)) (q : Fin Q) (x : Fin M)
    {keys : List ℕ} (puts : Puts tr q x keys) :
    changes (device B rs) keys ≤
      HotWire.committed tr q x * (2 + (device B rs).t.bank.cap) := by
  rw [← puts.2]
  exact limit (Device.scan wide (rows rs)).1 keys
end Proofs.BeeKEM.Variants.C1.Material
