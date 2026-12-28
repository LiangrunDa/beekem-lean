module

public import Proofs.BeeKEMVariants.D1.Stream.Witness
public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingMatch

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback

variable {p : ℕ → ℕ} {z : ℕ} {B : ℕ → Type}
    (I : Inputs S W m q r) (g : Labels) (a : Program)
    (V : Side.Family P bits m r B)
    (k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (x : Bits (s z)) (y : Bits (t z))
    (clock : Side.Clock bits q z) (X : Side.Supply S q m z)

private theorem unique_result {Q M n : ℕ} {T U H A : Type}
    {tr : Stage.Trace Q M T U H A} {out other : Transcript (Fin M)}
    (h : Play.Result tr n out) (h' : Play.Result tr n other) : out = other := by
  have lg : out.log = other.log := List.append_cancel_left (h.log.trans h'.log.symm)
  have dg := h.graph.trans h'.graph.symm
  have gs := h.guess.trans h'.guess.symm
  have sf := h.safe.trans h'.safe.symm
  cases out
  cases other
  cases lg
  cases dg
  cases gs
  cases sf
  rfl

theorem from_witness (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z))
    (d : Client (m z+1) Word Word Word (Side.Memo (B z)))
    {stream : Fin (q z+1) → ℕ → Bool}
    (wit : Stream.Witness I (Stage.anchorAt m z)
      (client S W g a x y (V z u) q p) d k w clock stream X J)
    (ok : Send.fits S W p) :
    Match I g a V k w u x y clock X p J := by
  let f := network s m q p g a
  let c := client S W g a x y (V z u) q p
  let tr := witness (W:=W) g a V k u x y X p J
  let bad := (Play.ordinary (Q:=q z+1) (M:=m z+1) I z X k).judge
  have sync : Clock.Sync tr bad w clock :=
    fun i req cmd ↦ (wit.realization.clocked i (Nat.zero_le _) req cmd).2.symm
  have eq : (Play.external (Q := q z+1) I z (Stage.anchorAt m z) X).run
      (Play.player c (q z+1)) k w clock = Play.report tr bad :=
    wit.output.trans (unique_result wit.realization.result
      (Play.record tr bad (Play.valid_actual I z (Stage.anchorAt m z) c X k 0 J)))
  refine ⟨?_,enter S W g a x y (V z u) tr rfl rfl,?_⟩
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
  have acted := react S W g a x y (V z u) tr (p:=p) rfl cmd
  have call : sessionCall I g a V k w u x y clock X p J i req =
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
    correct I g a x y (V z u) X tr ok rfl rfl rfl rfl cmd⟩

end Routing
end BeeKEMVariants.Dynamic.D1Transit
