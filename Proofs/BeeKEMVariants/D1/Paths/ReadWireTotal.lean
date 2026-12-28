module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireBill

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {a : Variants.C1.Event (Fin M)} {order : Fin Q → List ℕ} {u : Fin Q}
  {code : Code Word}
open ScalarTransfer.KeyLaw UniformEntry

variable {f : Codec.Field code} {group : Word} {tags : Meta.Tags M} {reader : Reader M}

def delivered (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) :=
  (inputs p tr X code group tags x order n).flatMap Batch.frames

theorem batch_cost (all : Published p tr X f)
    (xs : List ℕ) (sub : ∀ i ∈ xs, i ∈ (tr.base (q.val+1)).state.hist.seen)
    (x : Fin M) (group : Word) (tags : Meta.Tags M) :
    DecodeCost x f (bits z) group (xs.map (emitted p tr X code group tags q)) := by
  induction xs with
  | nil => exact DecodeCost.nil ..
  | cons i tail ih =>
    have original := sourced p tr all (sub i List.mem_cons_self) group tags
    have helper : DecodeCost x f (bits z) group [emitted p tr X code group tags q i] :=
      one_cost original x
    exact helper.append (ih fun j hj ↦ sub j (List.mem_cons_of_mem _ hj))

theorem history_cost (all : Published p tr X f) (le : n ≤ Q)
    (sched : Schedule tr x order n) (group : Word) (tags : Meta.Tags M) :
    let packets := delivered p tr X code group tags x order n
    DecodeCost x f (bits z) group packets ∧
      packets.length = ((tr.base n).state.hist.inbox x).card := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start]
    exact ⟨DecodeCost.nil ..,rfl⟩
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have earlier : Schedule tr x order n := fun j lt ↦ sched _ (lt.trans n.lt_succ_self)
    obtain ⟨price,count⟩ := ih b.isLt.le earlier
    have sub : ∀ i ∈ order b, i ∈ (tr.base (b.val+1)).state.hist.seen :=
      fun _ hi ↦ (tr.base (b.val+1)).state.hist.sub x (belongs (q := b) sched hi)
    have fee := batch_cost p tr all (q := b) (order b) sub x group tags
    intro packets
    have split : packets = delivered p tr X code group tags x order n ++
        (order b).map (emitted p tr X code group tags b) := by
      dsimp only [packets,delivered]
      rw [show n+1 = b.val+1 from rfl,input_step,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      rfl
    rw [split]
    refine ⟨price.append fee,?_⟩
    have length := grew (q := b) sched
    rw [rows,List.length_map] at length
    rw [List.length_append,count,List.length_map]
    exact length

end BeeKEMVariants.Dynamic.D1ReadWire
