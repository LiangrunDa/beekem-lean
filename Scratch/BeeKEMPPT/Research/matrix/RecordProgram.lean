import Scratch.BeeKEMPPT.Research.matrix.RecordWriter
import Scratch.BeeKEMPPT.Research.global.ScalarPayload

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Product (Payload tailWord)
open Product

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev bundle (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) :
    ∀ z, Payload (P z) (copies z) (bits z) :=
  Padding.make (L := tapeLength S D N) (D := D) (N := N) bits copies
    (fun z ↦ source S z (D z) (N z)) (fun z ↦ write S W z)

theorem bundle_eq (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ) :
    bundle S W D N copies z =
      Record.payload (D := D z) (N := N z)
        (fun u ↦ ((S.pairs z).run u).value) (fun u ↦ ((S.coins z).run u).value)
        (fun a ↦ Padding.put (copies z) (bits z) (write S W z a)) := rfl

theorem choose (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ∃ n : ℕ → ℕ, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z x (t : Tape S z (D z) (N z)),
        2 * (write S W z (row (source S z (D z) (N z) t) x)).length + 1 ≤ n z :=
  Padding.choose (D := D) (N := N) (seed := fun z ↦ source S z (D z) (N z))
    (write := fun z ↦ write S W z) p.size.secret (hl p hD hN) (time p hD hN) (ok p D N)

def program (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary) :
    Payload.Program S (bundle S W D N copies) :=
  Padding.program (D := D) (N := N) (seed := fun z ↦ source S z (D z) (N z))
    (write := fun z ↦ write S W z) p.size.secret (hl p hD hN) (time p hD hN) (ok p D N) hn

theorem read (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ)
    (a : Packet (P z) (D z) (N z)) (hb : 0 < bits z)
    (room : 2 * (write S W z a).length + 1 ≤ copies z) :
    Fields.left (tailWord (copies z) (bits z) ((bundle S W D N copies z).write a)) =
      write S W z a :=
  Padding.read (write S W z a) hb room

theorem empty (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ)
    (a : Packet (P z) (D z) (N z)) (hb : bits z = 0) :
    tailWord (copies z) (bits z) ((bundle S W D N copies z).write a) = [] := by
  change tailWord (copies z) (bits z) (Padding.put (copies z) (bits z) (write S W z a)) = []
  rw [hb, Padding.empty]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine
