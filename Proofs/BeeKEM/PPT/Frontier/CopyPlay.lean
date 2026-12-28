module

public import Proofs.BeeKEM.PPT.Frontier.CopyEval
public import Proofs.BeeKEM.PPT.Frontier.CopySeat

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Neighborhood (Coord)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {σ : Nat → Type} {D : Phase.Private.Original P bits m σ r}

private def first (q : Nat → Nat) (z : Nat) :
    Fin (Moving.size (fun _ ↦ 1) (Varying.height q) z) :=
  ⟨0,Nat.mul_pos Nat.one_pos (Nat.succ_pos _)⟩

theorem playback {p : Inputs S W m q r} (b : Boxes p) (client : RawClient (channel S W m) q D) :
    ∃ f : Layers.Cell × ProfileCode → Word,
      ComputableInPolyTime f (encProd Layers.cellEnc profileEncoding) encBits ∧
      ∀ (z k : Nat), 1 ≤ k → k ≤ q z + 2 → ∀ (t : Fin (Phase.Private.count r z))
      (u : Bank (P z) (m z) (q z)) (a : Fin (Phase.Private.count (seatWidth bits m q r) z)),
      toss a = seatWord (toss t) (encode S z u) → ∀ (c : Coord (m z) (q z)) (bit : Bool)
      (s : Plain.Tapes P bits m q (Varying.height q) z),
      let i : Layers.Seat m q (seatWidth bits m q r) := ⟨z,k,a,offset (q z) bit,index c,bit⟩
      let w := rawViewCode W z (Training.pool s.1.1.1) (p.reserve.code z s)
        (frames s.1.1.1 (index c)) (s.2 (index c))
      f (Layers.address (L := fun _ ↦ 1) i 0 w,profileCode (pick c)) =
        reportCode (q z) (view (Varying.positive q z) c (S.e z) (S.fill z) k (S.pad z)
          (offset (q z) bit) bit (hidden u (D z t).value (S.fill z) k) s) := by
  let p' : Inputs S W m q (seatWidth bits m q r) :=
    ⟨{p.size with privateBits := seatWidth_time p},p.program,p.good,p.coin⟩
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  obtain ⟨read,fast,read_ok⟩ := extractor p
  obtain ⟨driver,mem,time,poly,acts⟩ := realizes p client fast
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  let outer := ClientView.drive treeBuilder S m q driver
  obtain ⟨space,small,le⟩ := Layers.polynomial_space p' b' false
  let srv : Server := ⟨Layers.system p' b' false,Layers.system_time p' b' false,space,small⟩
  obtain ⟨_,coef,deg,budget⟩ := srv.budget (ClientView.reserve_poly fit.poly poly)
  refine ⟨Moving.run (srv.session coef deg) outer,
    Moving.run_time _ (ClientView.drive_time treeBuilder p time),?_⟩
  intro z k lo hi t u a seat c bit s i w
  obtain ⟨e,ok⟩ := acts z t u (toss a) (by rw [seat,read_ok])
  have live := fit.acts k (W := W) (tape := toss a) (tags := []) ok
  rw [ClientView.effective,show clipped q z k = k from min_eq_left hi,
    ScreenLog.current lo hi] at live
  let π : i.PolicyCode P bits (fun j ↦ ClientView.Board (m j) (P j) (bits j) (σ j)) :=
    Actor.fixed (q z) (ClientView.adapt (S.fill z) k (actor u (D z t).value))
  let ps := Training.pool s.1.1.1
  let vs := frames s.1.1.1 (index c)
  have eq := Moving.run_value (t := i) (π := π) (D := outer)
    (e := ClientView.store S W m q z k e) (first q z)
    (fun R ↦ (Layers.Scene.raw p' i ps s vs (s.2 (index c)) R).serves b' small le)
    budget live (pick c)
  exact eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
