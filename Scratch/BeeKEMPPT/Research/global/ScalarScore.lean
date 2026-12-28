import Scratch.BeeKEMPPT.Research.global.ScalarProjection
import Scratch.BeeKEMPPT.Research.global.ScalarReplay
import Scratch.BeeKEMPPT.ScalarMean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ} {σ : Type} {D N n l c : ℕ}
    {S : Setup R bits} {W : Wire R} {H : ∀ z, Payload (R z) (copies z) (bits z)}
    {C : PPT.Local}

def write (S : Setup R bits) (W : Wire R) (z n : ℕ) (r : Packet (R z) D N) : Tail n (bits z) :=
  Padding.put n (bits z) (Record.Machine.write S W z r)

def read (W : Wire R) (A : Stages σ) (z D N n b : ℕ) (ω : Word) :
    Record.Decode (R z) n b := fun q p t u =>
  if score A z D N ω (W.pk z q,W.pk z p,Fields.left (tailWord n b t),List.ofFn u)
  then 1 else 0

theorem good (S : Setup R bits) (W : Wire R) (A : Stages σ) (z : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D)
    (pair : Bits l → (R z).PK × (R z).SK) (coin : Bits c → (R z).Coins)
    (room : ∀ x (t : Bits (Record.length D N l c)),
      2*(Record.Machine.write S W z (row (Record.seed D N pair coin t) x)).length+1 ≤ n)
    (q p : (R z).PK) (hb : 0 < bits z) :
    Record.Good (S.K z) pair coin (write S W z n) (model S W A z D N ω hd)
      (read W A z D N n (bits z) ω) q p := by
  intro t y
  dsimp only [read,write]
  rw [Padding.read _ hb (room ((S.K z).sk p) t)]
  exact score_write S W A z ω hd q p _ y

theorem score_fields_time {Y : Type} {e : Y ↪ Word} {z d n : Y → ℕ}
    {ω : Y → Word} {v : Y → Word × Word × Word × Word} {s : σ ↪ Word} {A : Stages σ}
    (ht : Time s A) (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits)
    (hv : ComputableInPolyTime v e (encProd encBits (encProd encBits (encProd encBits encBits)))) :
    ComputableInPolyTime (fun a => score A (z a) (d a) (n a) (ω a) (v a)) e encBool :=
  score_time ht hz hd hn hω hv.fst' hv.snd'.fst' hv.snd'.snd'.fst' hv.snd'.snd'.snd'

theorem score_present (ok : ShareCorrect (setup S H) (wire S H W) C)
    (A : Stages σ) (z D N : ℕ) (ω : Word)
    (s : Private (R z) (copies z)) (f p q : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) (u : Block (copies z) (bits z)) :
    (if score A z D N ω (Padding.present C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).pk z p) ((wire S H W).pk z q)
      ((wire S H W).ct z y) (List.ofFn ((setup S H).enc z u))) then 1 else 0 : ℝ) =
      scalar (S.key z) s f y (read W A z D N (copies z) (bits z) ω (q none) (p none)) u := by
  rw [Padding.present_value ok]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection
