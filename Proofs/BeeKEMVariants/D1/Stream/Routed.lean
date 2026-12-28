module

public import Proofs.BeeKEMVariants.D1.Stream.Standard
public import Proofs.BeeKEMVariants.D1.Stream.Ranked
public import Proofs.BeeKEMVariants.D1.Machine.TransitFeeCatalog

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Augmented

open Cslib Turing.MultiTapeTM ComputableInPolyTime ScalarTransfer
open D1Wire Feedback D1Transit
variable {s l cap : ℕ → ℕ}
variable {B : ℕ → Type} (p : Inputs S W m t r) (cap : ℕ → ℕ)
    (g : Labels) (link : D1Transit.Program) (s l : ℕ → ℕ)
    (a : Machine.Program) (V : Side.Family P bits m r B)

def Routed : Prop :=
  ∀ z k (w : ℕ → Bool) (u : Bits (r z)) (x : Bits (s z)) (y : Bits (l z))
    (clock : Side.Clock bits t z) (stream : Fin (t z+1) → ℕ → Bool),
    let f := Routing.network s m t cap g link
    let model := Side.machine S W m r a
    let c := Routing.client S W g link x y (model z u) t cap
    let d := observe f z (m z) (List.ofFn x ++ List.ofFn y) (List.ofFn u) a
    let o := Stage.anchorAt m z
    ∃ X J, Measured p o c d k w clock stream X J (cap z) ∧
      Routing.Match p g link model k w u x y clock X cap J ∧
      (Side.game p f (Side.total s l) z).run (Side.player V t z)
        k w (u,clock,D1Transit.join x y,X) =
          result d (sampled p d o k w clock stream (t z+1)) ∧
      let tr := Routing.witness (W:=W) g link model k u x y X cap J
      let packets := Bill.packet p g link model k w u x y clock X cap J
      let key := padded id (cap z)
      ∃ main aux,
        Charge.Report p d o k w clock stream tr X (Codec.paddedField (cap z))
          (g.group z) main aux packets ∧
        ∀ n, n ≤ t z+1 →
          Bill.Signed p g (cap z) (List.ofFn x) tr d k w clock stream packets main aux n ∧
          Bill.partSum (fun i ↦ (packets i).length) n =
            Meta.accumulate tr n (Meta.due tr n key (g.group z) main aux)

theorem routed (fit : Send.fits S W cap) (path : coupled p cap g link s l a V) :
    Routed p cap g link s l a V := by
  intro z k w u x y clock stream f model c d o
  obtain ⟨X,J,ph,h,seq⟩ := path z k w u x y clock stream
  have sim : Simulates S W z c d := observes S W f z m r (List.ofFn x ++ List.ofFn y) u a
  have real := measured (fit z) sim ph
  refine ⟨X,J,real,h,seq,?_⟩
  obtain ⟨main,aux,all⟩ := Bill.all_prefixes h fit ph
  let packets := Bill.packet p g link model k w u x y clock X cap J
  have record := real.exact (g.group z) main aux packets (fun i ↦
    (all (t z+1) le_rfl).publication i i.isLt)
  exact ⟨main,aux,record,fun n le ↦
    ⟨all n le,(all n le).bits_eq.symm.trans (record.counted n le)⟩⟩
end Augmented

end BeeKEMVariants.Dynamic.Stream
end
