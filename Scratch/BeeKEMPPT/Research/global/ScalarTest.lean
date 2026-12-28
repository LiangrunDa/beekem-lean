import Scratch.BeeKEMPPT.Research.global.ScalarAdmissible
import Scratch.BeeKEMPPT.Research.global.ScalarReader
import Scratch.BeeKEMPPT.Research.global.ScalarScore

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits copies m q r D N : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {H : ∀ z, Payload (P z) (copies z) (bits z)}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ} {C : PPT.Local}

def lifted (C : PPT.Local) (bits D N copies : ℕ → ℕ) (A : Projection.Stages σ) (x : Test) :
    Bool :=
  let z := x.1
  let ω := x.2.1
  let old := x.2.2.1
  let f := x.2.2.2.1
  let p := x.2.2.2.2.1
  let label := x.2.2.2.2.2.1
  let ct := x.2.2.2.2.2.2.1
  let key := x.2.2.2.2.2.2.2
  Projection.score A z (D z) (N z) ω
    (Padding.present C z (copies z) (bits z) (Fields.right old) f p label ct key)

theorem lifted_time (ht : LocalTime C) (hb : ComputableInPolyTime bits encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : Projection.Time s A) :
    Time (lifted C bits D N copies A) := by
  have a : ComputableInPolyTime (@id Test) code code := id'
  have z := a.fst'
  have ω := a.snd'.fst'
  have old := Fields.right_time a.snd'.snd'.fst'
  have pub := a.snd'.snd'.snd'
  have values := pub.snd'.snd'.snd'
  have v := Padding.present_time ht z (hn.comp z) (hb.comp z) old
    pub.fst' pub.snd'.fst' pub.snd'.snd'.fst' values.fst' values.snd'
  exact Projection.score_fields_time hA z (hD.comp z) (hN.comp z) ω v

theorem lifted_observe (ok : ShareCorrect (setup S H) (wire S H W) C)
    (A : Projection.Stages σ) (D N : ℕ → ℕ) (z : ℕ) (ω : Word) :
    observe (setup S H) (wire S H W) (lifted C bits D N copies A) z ω =
      Record.packRead (S.key z) (fun t => ((S.coins z).run t).value) (H z)
        (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) := by
  funext a f p label ct u
  simp only [observe,lifted,Fields.pairCode,Fields.right_pair]
  exact Projection.score_present ok A z (D z) (N z) ω a.2 f p label ct u

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
