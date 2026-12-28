module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedFamily
public import Proofs.BeeKEMVariants.D1.Probe.Model

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable {d : ℕ}

def label (i : Fin d) (v : Bool) : Fin (2*d) :=
  ⟨2*i.val + v.toNat, by cases v <;> simp; omega⟩

theorem label_eq {i j : Fin d} {v z : Bool} :
    label i v = label j z ↔ i = j ∧ v = z := by
  cases v <;> cases z <;> simp [label,Fin.ext_iff] <;> omega

def labels (f : Probe.Row d k) (b : Probe.Bits k) : Finset (Fin (2*d)) :=
  Finset.univ.image fun j ↦ label (f j) (b j)

def choicesOf (y : Probe.Bits d) : List (Fin (2*d)) :=
  (List.finRange d).map fun i ↦ label i (y i)

theorem choice_count (y : Probe.Bits d) : (choicesOf y).length = d := by
  simp [choicesOf]

theorem choice_distinct (y : Probe.Bits d) : (choicesOf y).Nodup :=
  (List.nodup_finRange d).map (fun _ _ eq ↦ (label_eq.mp eq).1)

theorem choice_mem (y : Probe.Bits d) (i : Fin d) (b : Bool) :
    label i b ∈ (choicesOf y).toFinset ↔ y i = b := by
  simp [choicesOf,label_eq]

theorem input_size (f : Probe.Row d k) (b : Probe.Bits k) : (labels f b).card ≤ k := by
  exact Finset.card_image_le.trans (by simp)

theorem labels_iff (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    labels f b ⊆ (choicesOf y).toFinset ↔ ∀ j, y (f j) = b j := by
  constructor
  · intro sub j
    exact (choice_mem ..).mp (sub (Finset.mem_image_of_mem (fun l ↦ label (f l) (b l))
      (Finset.mem_univ j)))
  intro yes j mem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  exact (choice_mem ..).mpr (yes i)

end BeeKEMVariants.Dynamic.D1LocalShared
