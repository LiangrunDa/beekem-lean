module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Local
variable {X : Type} {e : X ↪ Word} {m i : X → ℕ} {u s : X → Word}
    {l : X → List Word} {b : X → Bool}

@[fun_prop] theorem real_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ real (u x)) e encBits := pair_time (.const [true]) hu

@[fun_prop] theorem note_time (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ note (i x)) e encBits :=
  pair_time (.const []) (TreeStack.unary_time hi)

@[fun_prop] theorem pack_time (hu : ComputableInPolyTime u e encBits)
    (hl : ComputableInPolyTime l e (encList encBits)) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ pack (u x) (l x) (i x)) e encBits :=
  pair_time hu (pair_time (hl.of_enc_eq (fun _ ↦ rfl)) (TreeStack.unary_time hi))

@[fun_prop] theorem empty_time (hm : ComputableInPolyTime m e encUnary) :
    ComputableInPolyTime (fun x ↦ empty (m x)) e encBits :=
  pack_time (tab_time hm (.const [])) (.const []) (.const 0)

@[fun_prop] theorem lookup_time (hu : ComputableInPolyTime u e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ lookup (u x) (i x)) e encBits :=
  get_time (left_time hu) hi

@[fun_prop] theorem short_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ short (u x)) e (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp (left_time (right_time hu))

@[fun_prop] theorem serial_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ serial (u x)) e encUnary :=
  length_bits.comp (right_time (right_time hu))

@[fun_prop] theorem removed_time (hs : ComputableInPolyTime s e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ removed (s x) (i x)) e encBool :=
  (get_time (right_time (right_time (right_time hs))) hi).decide_eq' (.const [true])

@[fun_prop] theorem clear_time (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ clear (s x)) e encBool :=
  (left_time (right_time hs)).decide_eq' (.const [true])

@[fun_prop] theorem eligible_time (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ eligible (s x)) e encBool :=
  (left_time (right_time (right_time hs))).decide_eq' (.const [true])

@[fun_prop] theorem author_time (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ author (s x)) e encUnary :=
  length_bits.comp (left_time (left_time hs))

@[fun_prop] theorem patch_time (hu : ComputableInPolyTime u e encBits)
    (hs : ComputableInPolyTime s e encBits) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ patch (u x) (s x) (i x)) e encBits := by
  unfold patch
  fun_prop

@[fun_prop] theorem select_time (hm : ComputableInPolyTime m e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hs : ComputableInPolyTime s e encBits)
    (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x ↦ select (m x) (u x) (s x) (b x)) e (encList encBits) := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have get := lookup_time (hu.comp p) j
  have test := bool_and' (bool_or' (hb.comp p) (removed_time (hs.comp p) j))
    (bool_not.comp (bitsIsEmpty.comp get))
  exact mapWith get id' (filterWith test id' (unary_range' hm))

@[fun_prop] theorem pending_time (hm : ComputableInPolyTime m e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ pending (m x) (u x) (s x)) e (encList encBits) := by
  have more := listAppend' (short_time hu) (select_time hm hu hs (.const false))
  have basis := (clear_time hs).ite (.const []) more
  exact (eligible_time hs).ite basis (cons' (real_time (left_time hs)) basis)

@[fun_prop] theorem advance_time (hm : ComputableInPolyTime m e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ advance (m x) (u x) (s x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have t := tab_time (f := fun x ↦ patch (u x) (s x)) hm
    (patch_time (hu.comp p) (hs.comp p) j)
  have news := pending_time hm hu hs
  have n := serial_time hu
  exact (unary_le' (length_list' news) (.const 2)).ite_decide (pack_time t news n)
    (pack_time t (cons' (note_time n) (.const [])) (unary_add' n (.const 1)))

@[fun_prop] theorem links_time (hm : ComputableInPolyTime m e encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ links (m x) (u x)) e (encList encBits) :=
  listAppend' (select_time hm hu (.const []) (.const true)) (short_time hu)

end Local

end BeeKEMVariants.Dynamic.Feedback
