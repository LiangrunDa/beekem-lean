module

public import Proofs.BeeKEMVariants.D1.Wire.CodecShift

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      (∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z) ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
        let k := padded id (cap z)
        let f := paddedField (cap z)
        (∀ {q : Fin Q} {a : Variants.C1.Event (Fin M)}, tr.Posted q a →
          ∀ group auth : Word,
            let out := Meta.submit p tr X q a k group auth
            Meta.Publication (S := S) tr W q a k group auth out ∧
              Service f (bits z) (Meta.message tr W q a k group auth)
                (transmit p tr X q a).value out.value (8000*out.value.length)) ∧
        (∀ n group main aux,
          submittedTicks f p tr X n group main aux ≤
            8000*Meta.submittedBits p tr X k n group main aux) ∧
        (∀ n group main aux (anchor x : Fin M) (authentic : Meta.Auth M)
            (vs : List (Meta.Frame (Fin M))),
          (∀ v ∈ vs, Meta.Produced tr W n k group main aux v) →
          (∀ v ∈ vs, authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) →
          let us := vs.map (Meta.encode anchor)
          let r := receiveAll x f (bits z) authentic group us
          r.val.1 = us.map (Meta.unpack x authentic group k (bits z)) ∧
            r.val.1 = vs.map (fun v ↦ some (v.info,Meta.cachePacket v,
              (Meta.keyPackets k (bits z) v).1)) ∧
            r.val.2 = vs.length ∧ r.ticks ≤ 8010*(us.map List.length).sum+1) := by
  obtain ⟨cap,time,all⟩ := public_width p
  refine ⟨cap,time,all,?_⟩
  intro Q M z A tr X ordinary honest
  have pos : 0 < (padded id (cap z)).width + bits z := by
    change 0 < cap z+1+bits z
    omega
  refine ⟨?_,submitted_bound (paddedField (cap z)) p tr ordinary honest rfl (all z) pos,?_⟩
  · intro q a pub group auth
    exact ⟨Meta.deliver p tr ordinary honest pub rfl (all z) group auth,
      submit_linear (paddedField (cap z)) p tr ordinary honest pub rfl (all z) pos group auth⟩
  intro n group main aux anchor x authentic vs made confirmed
  exact receive_all (paddedField (cap z)) p tr ordinary honest rfl (all z) pos
    anchor x authentic vs made confirmed

end BeeKEMVariants.Dynamic.D1Wire.Codec
