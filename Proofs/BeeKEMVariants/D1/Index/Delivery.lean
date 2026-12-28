module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryFromEmpty

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

open Cslib Turing.MultiTapeTM

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      (∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z) ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
        ∀ (n : ℕ) (group : Word) (main aux : Meta.Tags M)
          (x : Fin M) (auth : Meta.Auth M) (fee : Fee M)
          (m₀ : Directory.Memory) (folders : ℕ → Directory.Heap)
          (cells : Directory.Handle → Option (Directory.Record M Unit))
          (files : Directory.Handle → Option (Original M)) (us : List Word),
        let k := padded id (cap z)
        let f := Codec.paddedField (cap z)
        let pool := Meta.Produced tr W n k group main aux
        let start := Store.empty m₀ folders cells files
        let result := run x f (bits z) auth fee group start us
        let sent := Codec.submittedTicks f p tr X n group main aux
        let L := Meta.submittedBits p tr X k n group main aux
        (∀ u ∈ us, Authenticated pool x auth group u) →
        Network x f (bits z) auth fee group pool start us ∧
          result.checks = us.length ∧ sent+result.total ≤
            8000*L + 8151*lengthBits us + 3 + result.inside := by
  obtain ⟨cap,time,all⟩ := public_width p
  refine ⟨cap,time,all,?_⟩
  intro Q M z A tr X ordinary honest n group main aux x auth fee m₀ folders cells files us
    k f pool start result sent L legit
  have pos : 0 < k.width + bits z := by change 0 < cap z+1+bits z; omega
  have success := network tr p ordinary honest rfl (all z) pos f fee m₀ folders cells files legit
  exact ⟨success,combined tr p ordinary honest rfl (all z) pos success⟩

theorem rejected {M b : ℕ} {k : Code Word} (x : Fin M) (f : Codec.Field k)
    (auth : Meta.Auth M) (fee : Fee M) (d : Store M) (v : Frame M) (fit : v.fits)
    (declined : auth v.info.header.name.1 (Meta.signed x v) v.auth = false) :
    let u := Meta.encode x v
    let out := step d x f b auth fee v.group u
    Meta.accept x auth v.group u = none ∧ out.state = d ∧ out.answer = none ∧
      out.checks = 1 ∧ out.inside = internal x fee v ∧ out.keys = 0 ∧
      out.frames = 1 ∧ out.code ≤ 3600*(u.length+1)+12 := by
  obtain ⟨valid,price⟩ := Codec.screen_spec x v fit
  have decoded : Meta.checked x (Meta.encode x v) = some v := (Meta.checked_iff ..).mpr ⟨fit,rfl⟩
  simp only [Meta.accept,Meta.verify,decoded,Option.filter_some,declined,Bool.false_eq_true,
    ite_false,Option.filter_none,step,inspect,valid,ite_true,internal,true_and]
  exact Nat.add_le_add_right price 12

end BeeKEMVariants.Dynamic.Delivery
