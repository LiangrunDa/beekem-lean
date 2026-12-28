module

public import Proofs.BeeKEMVariants.D1.Wire.CodecSender

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {A : Type} {k : Code Word}
    (f : Field k) (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

def mainTicks (X : Embedding.Draws S z (Q*(M+1))) (n : ℕ) (group : Word) (tags : Meta.Tags M) :=
  Meta.accumulate tr n fun q a ↦
    (pack tr.anchor f (bits z) (Meta.record tr q a 0) group
      (transmit p tr X q a).value (Meta.tagAt tr tags q a) []).ticks

def noteTicks (b : ℕ) (s : Ledger.State (Fin M)) (anchor : Fin M)
    (group : Word) (tags : Meta.Tags M) (ps : Head.Archive (Fin M) Unit) :=
  (ps.map (fun note ↦
    (pack anchor f b (Meta.letter s group tags note).info group []
      (tags note.signer note.seq) []).ticks)).sum

def submittedTicks (X : Embedding.Draws S z (Q*(M+1))) (n : ℕ)
    (group : Word) (main aux : Meta.Tags M) :=
  mainTicks f p tr X n group main +
    noteTicks f (bits z) (tr.base n).state tr.anchor group aux (Meta.allPapers tr n)

theorem main_bound (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (n : ℕ) (group : Word) (tags : Meta.Tags M) :
    mainTicks f p tr X n group tags ≤ 8000*Meta.realBits p tr X k n group tags := by
  unfold mainTicks Meta.realBits Meta.accumulate
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro q _
  cases pub : (tr.idx q).event (tr.cmd q) with
  | none => exact Nat.zero_le _
  | some a =>
    exact ((submit_linear f p tr ordinary honest pub raw ok pos group
      (Meta.tagAt tr tags q a)).output tr.anchor []).2

theorem note_bound (b : ℕ) (s : Ledger.State (Fin M)) (anchor : Fin M)
    (group : Word) (tags : Meta.Tags M) (ps : Head.Archive (Fin M) Unit) :
    noteTicks f b s anchor group tags ps ≤ 8000*Meta.billed s anchor group tags ps := by
  unfold noteTicks Meta.billed
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro note _
  exact ((attachment f b anchor s note group (tags note.signer note.seq)).output anchor []).2

theorem submitted_bound (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (n : ℕ) (group : Word) (main aux : Meta.Tags M) :
    submittedTicks f p tr X n group main aux ≤ 8000*Meta.submittedBits p tr X k n group main aux := by
  rw [submittedTicks,Meta.submittedBits,Nat.mul_add]
  exact Nat.add_le_add (main_bound f p tr ordinary honest raw ok pos n group main)
    (note_bound f _ _ _ _ _ _)

end BeeKEMVariants.Dynamic.D1Wire.Codec
