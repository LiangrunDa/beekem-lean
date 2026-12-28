module

public import Proofs.BeeKEMVariants.D1.Machine.TransitPrivate

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Stage Feedback

variable {p : ℕ → ℕ} {z : ℕ} {B : ℕ → Type}
    (I : Inputs S W m q r) (visible : Bool) (g : Labels) (a : Program)
    (V : Side.Family P bits m r B)
    (k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (x : Bits (s z)) (y : Bits (t z))
    (clock : Side.Clock bits q z) (X : Side.Supply S q m z)

def join : Bits (Side.total s t z) := (Product.cut (s z) (t z)).symm (x,y)

theorem join_eq : List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := KeyLaw.pack_cut x y

def witness (p : ℕ → ℕ) (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)) :=
  Play.actual z (Stage.anchorAt m z) (client S W visible g a x y (V z u) q p) X k 0 J

def sessionCall (p : ℕ → ℕ) (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z))
    (i : Fin (q z+1)) (req : Request (Fin (m z+1))) :=
  let tr := witness (W:=W) visible g a V k u x y X p J
  let mem := (Play.state tr i.val).1.1
  let h := Play.view tr i.val
  let b := Play.challengeBit req (w (challengeCount h.idx.state.log))
  (Side.session I (network visible s m q p g a) (Side.total s t) z u (join x y,X)).call
    k clock (h,mem) req b

structure Match (p : ℕ → ℕ) (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)) : Prop where
  transcript :
    (Side.game I (network visible s m q p g a) (Side.total s t) z).run
      (Side.player V q z) k w (u,clock,join x y,X) =
        Play.report (witness (W:=W) visible g a V k u x y X p J) (Play.ordinary I z X k).judge
  initial :
    let tr := witness (W:=W) visible g a V k u x y X p J
    (Play.state tr 0).1 = combine (Send.track (List.ofFn x) tr 0 [],[])
      (emit a (state z (List.ofFn y) []))
  step : ∀ (i : Fin (q z+1)) (req : Request (Fin (m z+1))),
    let tr := witness (W:=W) visible g a V k u x y X p J
    let out := sessionCall I visible g a V k w u x y clock X p J i req
    let next := (Play.state tr (i.val+1)).1
    tr.cmd i = .inr req →
      out.state = (Play.view tr (i.val+1),next.1) ∧
      out.reply = (Send.raw tr i,next.2) ∧ Correct I visible g a x y (V z u) X tr p i

theorem matched (ok : Send.fits S W p) :
    ∃ J, Match I visible g a V k w u x y clock X p J := by
  let f := network visible s m q p g a
  let d := client S W visible g a x y (V z u) q p
  obtain ⟨J,eq,sync⟩ := Clock.aligned I z (Stage.anchorAt m z) d X k w clock
  let tr := witness (W:=W) visible g a V k u x y X p J
  let bad := (Play.ordinary (Q:=q z+1) (M:=m z+1) I z X k).judge
  refine ⟨J,?_,enter S W visible g a x y (V z u) tr rfl rfl,?_⟩
  · rw [Side.game,Side.player,Play.Tape.run_eq (Side.session I f (Side.total s t) z)
      (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
    dsimp only [Side.session]
    rw [join_eq]
    exact (Side.run S W f z (List.ofFn x ++ List.ofFn y)
      (Play.external (Q := q z+1) I z (Stage.anchorAt m z) X) (V z u) k clock w
      (q z+1) rfl).trans eq
  intro i req
  dsimp only
  intro cmd
  have acted := react S W visible g a x y (V z u) tr (p:=p) rfl cmd
  have call : sessionCall I visible g a V k w u x y clock X p J i req =
      Side.attach (m:=m) z (Play.current tr bad i req) (Play.state tr (i.val+1)).1 := by
    let old := (Play.state tr i.val).1.1
    let answer := Clock.finish tr bad w clock i req
    change Side.attach (m:=m) z answer
      (f.tick (old,requestCode req,D1Port.replyCode S W z answer.reply)) = _
    have same : answer = Play.current tr bad i req := sync i req cmd
    erw [same,acted,Play.current_reply tr bad cmd]
    rfl
  rw [call]
  exact ⟨congrArg (fun x ↦ (x,(Play.state tr (i.val+1)).1.1)) (Play.current_next tr bad cmd),
    congrArg (fun x ↦ (x,(Play.state tr (i.val+1)).1.2)) (Play.current_reply tr bad cmd),
    correct I visible g a x y (V z u) X tr ok rfl rfl rfl rfl cmd⟩

end BeeKEMVariants.Dynamic.D1Transit
