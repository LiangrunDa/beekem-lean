module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackDrive

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Send
noncomputable section

open Stage D1Wire ScalarTransfer.KeyLaw UniformEntry
open Live.Wide.Select.Meter (Actor)

variable {p : ℕ → ℕ} {q : Fin (t z+1)} {req : Request (Fin (m z+1))}
    (I : Inputs S W m t r) (g : Labels) (seed : Word)
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (X : Side.Supply S t m z)
    (tr : Trace (t z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))

def fits (S : Setup P bits) (W : Wire P) (p : ℕ → ℕ) :=
  ∀ z (a : Seed S z), (padded id (p z)).ok (W.pk z (generate S z a).1)

structure Correct (p : ℕ → ℕ) (q : Fin (t z+1)) : Prop where
  apply :
    (Play.state tr (q.val+1)).2 =
      (v.resume (Play.state tr q.val).2 (raw tr q,(Play.state tr (q.val+1)).1.2)).value
  main : ∀ a, tr.Posted q a →
    (Play.state tr (q.val+1)).1.2 =
      (Meta.submit I tr X q a (padded id (p z)) (g.group z)
        (mainTag g (p z) seed W tr q a)).value
  delivery : ∀ y i, received tr q y i →
    let old := (Meta.station tr q y).files
    let new := (Meta.afterStation tr q y).files
    let out := (Play.state tr (q.val+1)).1.2
    (new = old ∧ out = []) ∨
    ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ Meta.missing tr q y i+4 ∧ Issued tr q y rs ∧
      out = Meta.encode tr.anchor (letter tr g z seed q (Meta.issued tr q y rs))
  silent : (∀ a, ¬tr.Posted q a) → (∀ y i, ¬received tr q y i) →
    (Play.state tr (q.val+1)).1.2 = []

theorem correct (ok : fits S W p) (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (hc : tr.client = client S W g seed v t p)
    (zero : tr.anchor.val = 0) (cmd : tr.cmd q = .inr req) :
    Correct I g seed v X tr p q := by
  obtain ⟨prev,h⟩ := notice S W g seed v tr hc zero cmd
  refine ⟨resume S W g seed v tr hc cmd,?_,?_,?_⟩
  · intro a pub
    rw [h]
    exact submit g (p z) seed W tr I pub ordinary honest (ok z) prev
      (contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q))
      (selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1
  · intro y i got
    dsimp only
    rw [h]
    rcases Meta.received tr (q:=q) (i:=i) (y:=y) got with same | ⟨rs,l,u,sent⟩
    · exact .inl ⟨same,no_attach tr g z seed got same _ _ _⟩
    exact .inr ⟨rs,l,u,sent,attach tr g z seed cmd got sent _ _ _⟩
  · intro unposted no
    rw [h]
    exact quiet tr g z seed unposted no _ _ _

def trace (p : ℕ → ℕ) (k cut : ℕ) (J : Birth.Addr (t z+1) (m z+1) → Bits (bits z)) :=
  Play.actual z (Stage.anchorAt m z) (client S W g seed v t p) X k cut J

theorem correct_actual (ok : fits S W p) (k cut : ℕ)
    (J : Birth.Addr (t z+1) (m z+1) → Bits (bits z))
    (cmd : (trace (W:=W) g seed v X p k cut J).cmd q = .inr req) :
    Correct I g seed v X (trace (W:=W) g seed v X p k cut J) p q :=
  correct I g seed v X _ ok rfl rfl rfl rfl cmd

theorem exists_width (I : Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧ fits S W cap := by
  obtain ⟨cap,time,ok⟩ := D1Wire.public_width I
  exact ⟨cap,time,ok⟩

end
end Send

end BeeKEMVariants.Dynamic.Feedback
