module

public import Proofs.BeeKEM.PPT.Frontier.MovingPick
public import Proofs.BeeKEM.PPT.Frontier.MovingLoop

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def seedTable (Q : Nat) (w : MaskCode) : ProfileCode :=
  (w,tab (Q+1) fun i ↦ unaryWord (if readBit w.2 i then 1 else 0))

def startTable (Q : Nat) (init : Word) : ProfileCode :=
  ((init,bitTab (Q+1) fun _ ↦ false),repeatTab (Q+1) (unaryWord 0))

theorem seedTable_value (D : Mask M Q) (hh : 0 < h) :
    seedTable Q (maskBits D) = profileCode (Online.Code.seed D hh).profile := by
  rw [profileCode, Online.Code.leaves]
  apply congrArg (Prod.mk (maskBits D))
  apply tab_eq
  intro i
  rw [maskBits, readBit_ofFn]
  simp only [Online.Code.profile, Online.Code.seed]
  cases D.row i <;> rfl

theorem startTable_value (C : Online.Adaptive.Policy M Q) :
    startTable Q (List.ofFn C.initial) = profileCode C.start :=
  Prod.ext (Prod.ext rfl (bitTab_value fun _ ↦ rfl)) (tab_eq fun _ ↦ rfl)

def settled (M Q h : A → Nat) (F : A → MaskCode) (run : A × ProfileCode → Word) (x : A) :
    ProfileCode :=
  loop M Q h (fun a ↦ seedTable (Q a) (F a))
    (fun b ↦ pick (M b.1) (Q b.1) (h b.1) (F b.1) (run b)) x

def finish (M Q h : A → Nat) (init : A → Word) (rows : A × Word → Word)
    (run : A × ProfileCode → Word) (x : A) : ProfileCode :=
  loop M Q h (fun a ↦ startTable (Q a) (init a))
    (fun b ↦
      let tr := run b
      pick (M b.1) (Q b.1) (h b.1) (init b.1,rows (b.1,tr)) tr) x

variable {M Q h : A → Nat} {run : A × ProfileCode → Word}
    {init : A → Word} {rows : A × Word → Word} {F : A → MaskCode}

@[fun_prop] theorem seedTable_time (hq : ComputableInPolyTime Q enc encUnary)
    (hf : ComputableInPolyTime F enc maskEncoding) :
    ComputableInPolyTime (fun a ↦ seedTable (Q a) (F a)) enc profileEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have on := readBit_time.comp ((hf.snd'.comp par).prod i)
  exact hf.prod (tab_time (unary_add' hq (.const 1))
    (unaryWord_time (on.ite (.const 1) (.const 0))))

@[fun_prop] theorem startTable_time (hq : ComputableInPolyTime Q enc encUnary)
    (hi : ComputableInPolyTime init enc encBits) :
    ComputableInPolyTime (fun a ↦ startTable (Q a) (init a)) enc profileEncoding :=
  let n := unary_add' hq (.const 1)
  (hi.prod (bitTab_time n (.const false))).prod (repeatTab_time n (.const (unaryWord 0)))

@[fun_prop] theorem settled_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hf : ComputableInPolyTime F enc maskEncoding)
    (hr : ComputableInPolyTime run (encProd enc profileEncoding) encBits) :
    ComputableInPolyTime (settled M Q h F run) enc profileEncoding := by
  have par := ComputableInPolyTime.fst enc profileEncoding
  unfold settled
  refine loop_time hm hq hh (seedTable_time hq hf) ?_
  exact pick_time (hm.comp par) (hq.comp par) (hh.comp par) (hf.comp par) hr

@[fun_prop] theorem finish_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime init enc encBits)
    (hw : ComputableInPolyTime rows (encProd enc encBits) encBits)
    (hr : ComputableInPolyTime run (encProd enc profileEncoding) encBits) :
    ComputableInPolyTime (finish M Q h init rows run) enc profileEncoding := by
  have par := ComputableInPolyTime.fst enc profileEncoding
  have mask := (hi.comp par).prod (hw.comp (par.prod hr))
  unfold finish
  refine loop_time hm hq hh (startTable_time hq hi) ?_
  exact pick_time (hm.comp par) (hq.comp par) (hh.comp par) mask hr

theorem settled_value (x : A) (hh : 0 < h x) (room : Nat.clog 2 (Q x+2) < h x)
    (D : Mask (M x) (Q x)) (R : Profile (M x) (Q x) → Transcript (User (M x)))
    (ff : F x = maskBits D)
    (ok : ∀ v, run (x,profileCode v) = reportCode (Q x) (R v))
    (dg : ∀ v, DagBound (Q x) (R v).dag) :
    settled M Q h F run x =
      profileCode (Online.solve hh (fun c : Online.Code D (h x) ↦ R c.profile)).profile := by
  unfold settled Online.solve
  refine loop_value x (fun c : Online.Code D (h x) ↦ c.profile) (Online.Code.seed D hh)
    (Online.respond hh (fun c ↦ R c.profile)) ?_ ?_ (fun c ↦ c.bound)
  · rw [ff, seedTable_value D hh]
  · intro c
    dsimp only
    rw [ff, ok]
    exact pick_value hh D (R c.profile) (dg _) room

theorem finish_value (x : A) (hh : 0 < h x) (room : Nat.clog 2 (Q x+2) < h x)
    (C : Online.Adaptive.Policy (M x) (Q x)) (R : Profile (M x) (Q x) → Transcript (User (M x)))
    (ii : init x = List.ofFn C.initial)
    (ww : ∀ t, DagBound (Q x) t.dag → rows (x,reportCode (Q x) t) = List.ofFn (C.rows t))
    (ok : ∀ v, run (x,profileCode v) = reportCode (Q x) (R v))
    (dg : ∀ v, DagBound (Q x) (R v).dag) :
    finish M Q h init rows run x = profileCode (C.finish hh R) := by
  let B := {v : Profile (M x) (Q x) // ∀ i, v.keep i ≤ h x}
  let base : B := ⟨C.start,fun _ ↦ Nat.zero_le _⟩
  let next : B → B := fun v ↦
    ⟨C.step hh R v.val,(Online.pick (C.atLog (R v.val)) hh (R v.val)).bound⟩
  have project : Function.Semiconj (fun v : B ↦ v.val) next (C.step hh R) := fun _ ↦ rfl
  have endState : (next^[Q x+1] base).val = C.finish hh R := project.iterate_right (Q x+1) base
  rw [finish, ← endState]
  refine loop_value x (fun v : B ↦ v.val) base next ?_ ?_ (fun v ↦ v.property)
  · rw [ii, startTable_value]
  · intro v
    dsimp only
    rw [ok, ii, ww _ (dg _)]
    exact pick_value hh (C.atLog (R v.val)) (R v.val) (dg _) room

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
