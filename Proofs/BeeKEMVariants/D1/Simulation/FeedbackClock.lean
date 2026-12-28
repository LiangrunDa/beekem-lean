module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackAlign

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

noncomputable section
namespace Clock
open Stage Birth Play

variable (I : Inputs S W m t r) (z : ℕ) (x : Fin M)
    (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1))) (k : ℕ)

theorem aligned (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) :
    ∃ J : Addr Q M → Bits (bits z),
      let tr := actual z x c X k 0 J
      let bad := (ordinary I z X k).judge
      (external I z x X).run (player c Q) k w clock = report tr bad ∧ Sync tr bad w clock := by
  let e := ordinary (Q := Q) (M := M) I z X k
  obtain ⟨J,agree,_⟩ := fill (at_start e x (player c Q .ready)).1 (supply e w clock)
    (fun i ↦ (e.d i).1.word)
  let tr := actual (Q := Q) z x c X k 0 J
  have h : Align (supply e w clock) (offer tr) (root e x (player c Q)) := by
    rw [show offer tr = J ∘ Prod.fst from supplied I z x c X k false J]
    exact agree
  refine ⟨J,?_,sync tr e.judge w clock h⟩
  rw [Play.run]
  exact (root_eq e x (player c Q) w clock).trans (run h)

end Clock

namespace Send
open Stage
open Live.Wide.Select.Meter (Actor)

variable {p : ℕ → ℕ} {s : ℕ → ℕ} {B : ℕ → Type}
    (I : Inputs S W m t r) (g : Labels) (V : Side.Family P bits m r B)
    (k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (v : Bits (s z))
    (clock : Side.Clock bits t z) (X : Side.Supply S t m z)

def witness (p : ℕ → ℕ) (J : Birth.Addr (t z+1) (m z+1) → Bits (bits z)) :=
  trace (W:=W) g (List.ofFn v) (V z u) X p k 0 J

def SessionCall (p : ℕ → ℕ) (J : Birth.Addr (t z+1) (m z+1) → Bits (bits z))
    (q : Fin (t z+1)) (req : Request (Fin (m z+1))) :=
  let tr := witness (W:=W) g V k u v X p J
  let mem := (Play.state tr q.val).1.1
  let h := Play.view tr q.val
  let b := Play.challengeBit req (w (challengeCount h.idx.state.log))
  (Side.session I (machine g m t p).feed s z u (v,X)).call k clock (h,mem) req b

structure Match (p : ℕ → ℕ) (J : Birth.Addr (t z+1) (m z+1) → Bits (bits z)) : Prop where
  transcript :
    (Side.game I (machine g m t p).feed s z).run (Side.player V t z) k w (u,clock,v,X) =
      Play.report (witness (W:=W) g V k u v X p J) (Play.ordinary I z X k).judge
  initial :
    let tr := witness (W:=W) g V k u v X p J
    (Play.state tr 0).1 = (track (List.ofFn v) tr 0 [],[])
  step : ∀ (q : Fin (t z+1)) (req : Request (Fin (m z+1))),
    let tr := witness (W:=W) g V k u v X p J
    let out := SessionCall I g V k w u v clock X p J q req
    let next := (Play.state tr (q.val+1)).1
    tr.cmd q = .inr req →
    out.state = (Play.view tr (q.val+1),next.1) ∧
    out.reply = (raw tr q,next.2) ∧ Correct I g (List.ofFn v) (V z u) X tr p q

theorem matched (ok : fits S W p) :
    ∃ J, Match I g V k w u v clock X p J := by
  let f := (machine g m t p).feed
  let d := client S W g (List.ofFn v) (V z u) t p
  obtain ⟨J,eq,sync⟩ := Clock.aligned I z (Stage.anchorAt m z) d X k w clock
  let tr := witness (W:=W) g V k u v X p J
  let bad := (Play.ordinary (Q:=t z+1) (M:=m z+1) I z X k).judge
  refine ⟨J,?_,enter S W g (List.ofFn v) (V z u) tr rfl rfl,?_⟩
  · rw [Side.game,Side.player,Play.Tape.run_eq (Side.session I f s z)
      (fun h ↦ h.1.idx.state.hist.dag) (fun _ _ ↦ rfl)]
    exact (Side.run S W f z (List.ofFn v)
      (Play.external (Q := t z+1) I z (Stage.anchorAt m z) X) (V z u) k clock w
      (t z+1) rfl).trans eq
  intro q req
  dsimp only
  intro cmd
  have react := react S W g (List.ofFn v) (V z u) tr (p:=p) rfl cmd
  have call : SessionCall I g V k w u v clock X p J q req =
      Side.attach (m:=m) z (Play.current tr bad q req) (Play.state tr (q.val+1)).1 := by
    let old := (Play.state tr q.val).1.1
    let a := Clock.finish tr bad w clock q req
    change Side.attach (m:=m) z a
      (f.tick (old,requestCode req,D1Port.replyCode S W z a.reply)) = _
    have same : a = Play.current tr bad q req := sync q req cmd
    erw [same,react,Play.current_reply tr bad cmd]
    rfl
  rw [call]
  exact ⟨congrArg (fun x ↦ (x,(Play.state tr (q.val+1)).1.1)) (Play.current_next tr bad cmd),
    congrArg (fun x ↦ (x,(Play.state tr (q.val+1)).1.2)) (Play.current_reply tr bad cmd),
    correct_actual I g (List.ofFn v) (V z u) X ok k 0 J cmd⟩

end Send
end

end BeeKEMVariants.Dynamic.Feedback
