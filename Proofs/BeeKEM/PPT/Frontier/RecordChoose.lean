module

public import Proofs.BeeKEM.PPT.Frontier.Recipient
public import Proofs.BeeKEM.PPT.Frontier.RecordAgreement

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

variable {L : Nat}

def witness (test : Fin L → Bool) (fallback : Fin L) : Fin L :=
  ((List.ofFn id).find? test).getD fallback

theorem witness_iff (test : Fin L → Bool) (fallback : Fin L) :
    test (witness test fallback) = true ↔ ∃ j, test j = true := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨a,hit⟩
  cases h : (List.ofFn id).find? test with
  | some j =>
    rw [witness, h, Option.getD_some]
    exact List.find?_some h
  | none =>
    exact (List.find?_eq_none.mp h a (List.mem_ofFn.mpr ⟨a,rfl⟩) hit).elim

def choose (L : Nat) (test : Nat → Bool) (fallback : Nat) : Nat :=
  ((List.range L).find? test).getD fallback

theorem choose_value {f : Nat → Bool} {test : Fin L → Bool} (u : Fin L)
    (eq : ∀ i : Fin L, f i.val = test i) :
    choose L f u.val = (witness test u).val := by
  have ids : List.range L = (List.ofFn (id : Fin L → Fin L)).map Fin.val := by
    refine List.ext_getElem (by simp) fun _ _ _ ↦ ?_
    simp
  rw [choose, ids, List.find?_map, show f ∘ Fin.val = test from funext eq, witness]
  cases (List.ofFn id).find? test <;> rfl

@[fun_prop] theorem choose_time {L v : A → Nat} {f : A → Nat → Bool}
    (hl : ComputableInPolyTime L enc encUnary)
    (ht : ComputableInPolyTime (fun x : A × Nat ↦ f x.1 x.2) (encProd enc encUnary) encBool)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ choose (L x) (f x) (v x)) enc encUnary :=
  optionGetDWithInput (findWith ht id' (unary_range' hl)) hv

def available (h k : Nat) (Y : Groups M Q L) (t : Transcript (User M)) :=
  ∃ a, (Evidence.byLog Q h k t).Valid (Y.profile a)

open Classical in
noncomputable def approved (h k : Nat) (Y : Groups M Q L) (t : Transcript (User M))
    (a : Fin L) : Bool :=
  decide ((Evidence.byLog Q h k t).Valid (Y.profile a))

theorem approved_iff (k : Nat) (Y : Groups M Q L) (t : Transcript (User M)) (a : Fin L) :
    approved h k Y t a = true ↔ (Evidence.byLog Q h k t).Valid (Y.profile a) := by
  simp only [approved, decide_eq_true_eq]

noncomputable def screen (h k : Nat) (Y : Groups M Q L) : Groups M Q L where
  profile := Y.profile
  part i t := witness (approved h k Y t) (Y.part i t)

theorem screen_iff (h k : Nat) (Y : Groups M Q L) (i : Wide.Slot Q)
    (t : Transcript (User M)) :
    (Evidence.byLog Q h k t).Valid ((screen h k Y).profile ((screen h k Y).part i t)) ↔
      available h k Y t := by
  simp only [screen, available, ← approved_iff, witness_iff]

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
