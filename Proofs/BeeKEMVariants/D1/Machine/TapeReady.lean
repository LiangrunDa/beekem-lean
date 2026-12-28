module

public import Proofs.BeeKEMVariants.D1.Wire.CodecSender
public import Proofs.BeeKEMVariants.D1.Machine.TapeSplit

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

def prepare {U : Type} (n b : ℕ) (live : Bool) (count : ℕ) (edit : Meta.Edit U)
    (u : ℕ → Bool) : Read Batch :=
  let os := Codec.ordered count edit
  let r := split n b live os.val u
  {r with ticks := os.ticks+r.ticks+2}

structure Ready (d : Finset ℕ) (live : Bool) (n b : ℕ) (u : ℕ → Bool)
    (r : Read Batch) : Prop where
  value : r.value = describe live (d.sort (· ≤ ·)) (coins d live n b u)
  stop : r.stop = width d live n b
  cost : r.ticks ≤ 4*r.stop + 36*d.card + 40
  sequence : r.value.bits = (List.range r.stop).map u

variable {u : ℕ → Bool} {r : Read Batch}

theorem Ready.ids (ok : Ready d live n b u r) :
    r.value.rows.map Triple.id = d.sort (· ≤ ·) := by
  rw [ok.value]
  simp [describe,List.map_map,Function.comp_def,rowOf]

theorem Ready.count (ok : Ready d live n b u r) :
    r.value.rows.length = d.card ∧ r.value.bits.length = width d live n b := by
  rw [← List.length_map (f := Triple.id),ok.ids,ok.sequence,ok.stop]
  simp

theorem Ready.strict (ok : Ready d live n b u r) :
    (r.value.rows.map Triple.id).Pairwise (· < ·) ∧ (r.value.rows.map Triple.id).Nodup := by
  rw [ok.ids]
  exact ⟨d.sortedLT_sort.pairwise,d.sort_nodup _⟩

theorem prepare_ok {U : Type} {count : ℕ} {edit : Meta.Edit U}
    (order : (Codec.ordered count edit).val = d.sort (· ≤ ·))
    (cost : (Codec.ordered count edit).ticks ≤ 22*(d.card+1))
    (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    Ready d live n b u (prepare n b live count edit u) := by
  dsimp only [prepare]
  rw [order]
  refine ⟨split_sorted ..,?_,?_,(payload ..).1⟩
  · simp [split,length,Entropy.width]
  · have h := (split_cost n b live (d.sort (· ≤ ·)) u).2.1
    dsimp only at h ⊢
    rw [Finset.length_sort] at h
    omega

open Stage

variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

theorem prepared (pub : tr.Posted q a) (n b : ℕ) (u : ℕ → Bool) :
    Ready (dirty (tr.idx q).state.hist a) a.row.isSome n b u
      (prepare n b a.row.isSome (tr.frame q).n (Meta.actionData tr q a) u) := by
  obtain ⟨order,cost⟩ := Codec.order_submit tr pub
  rw [← dirty_frame tr pub] at cost
  exact prepare_ok order cost _ _ _ _

theorem Ready.row (ok : Ready d live n b u r) (w : Row) (mem : w ∈ r.value.rows) :
    w.id ∈ d ∧ w = rowOf (coins d live n b u) w.id := by
  rw [ok.value] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact ⟨(Finset.mem_sort _).mp hi,rfl⟩

theorem Ready.widths (ok : Ready d live n b u r) :
    r.value.own.length = live.toNat*n ∧ r.value.last.length = live.toNat*n ∧
    r.value.word.length = live.toNat*b ∧
    ∀ w ∈ r.value.rows, w.key.length = n ∧ w.left.length = n ∧ w.right.length = n := by
  have rows : ∀ w ∈ r.value.rows, w.key.length = n ∧ w.left.length = n ∧ w.right.length = n := by
    intro w mem
    rw [(ok.row w mem).2]
    simp [rowOf]
  refine ⟨?_,?_,?_,rows⟩ <;> rw [ok.value] <;> cases live <;> simp [describe]

theorem Ready.linear (ok : Ready d live n b u r) :
    r.ticks ≤ 4*r.value.bits.length + 36*r.value.rows.length + 40 := by
  rw [ok.count.1,ok.count.2,← ok.stop]
  exact ok.cost

end BeeKEMVariants.Dynamic.D1Tape
