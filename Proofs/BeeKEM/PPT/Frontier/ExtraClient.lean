module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}

namespace ExtraClient

variable {s : Nat → Nat} {z : Nat} {a : Driver}

abbrev Tape (r s : Nat → Nat) (z : Nat) := Fin (Phase.Private.count (Extra.width r s) z)

def primary (t : Tape r s z) := (Extra.unpack r s z t.val).1

def project (r s : Nat → Nat) (w : Word) : Word :=
  let z := (left w).length
  let total := ofBits (left (right w))
  let old := BitString.lowBits (r z) (total / 2^(s z))
  pair (left w) (pair old (right (right w)))

theorem project_time (hr : ComputableInPolyTime r encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (project r s) encBits encBits := by
  have w := ComputableInPolyTime.id' (encIn := encBits)
  have z := length_bits.comp (left_time w)
  have total := bitsToNat.comp (left_time (right_time w))
  have index := binary_div' total (binary_two_pow.comp (hs.comp z))
  have old := Source.low_time.comp ((hr.comp z).prod index)
  exact pair_time (left_time w) (pair_time old (right_time (right_time w)))

theorem project_value (t : Tape r s z) (tags y : Word) :
    project r s (clientInput z (toss t) tags y) = clientInput z (toss (primary t)) tags y := by
  have index : (primary t).val = t.val / 2^(s z) := by
    simp only [primary, Extra.unpack, Nat.mod_eq_of_lt t.isLt]
    rfl
  have total : ofBits (toss t) = t.val := by
    rw [toss, rank_word, Equiv.apply_symm_apply]
  simp only [project, clientInput, left_pair, right_pair, TreeStack.size_unary, total, ← index,
    word_rank]
  rfl

def input : Option Nat → Word → Word
  | none => id
  | some k => windowInput k

def prepare (r s : Nat → Nat) (controlled : Bool) (w : Word) :=
  if controlled then pair (left w) (project r s (right w)) else project r s w

def drive (r s : Nat → Nat) (controlled : Bool) (a : Driver) : Driver :=
  { a with boot := a.boot ∘ prepare r s controlled }

theorem drive_time (hr : ComputableInPolyTime r encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) (controlled : Bool) (time : a.Time) :
    (drive r s controlled a).Time := by
  refine ⟨time.boot.comp ?_, time.move, time.resume⟩
  have short := project_time hr hs
  cases controlled with
  | false => exact short
  | true => exact pair_time (left_time id') (short.comp (right_time id'))

theorem prepare_value (k : Option Nat) (t : Tape r s z) (tags y : Word) :
    prepare r s k.isSome (input k (clientInput z (toss t) tags y)) =
      input k (clientInput z (toss (primary t)) tags y) := by
  cases k with
  | none => exact project_value t tags y
  | some k =>
    simp only [prepare, Option.isSome_some, ite_true, input, windowInput, left_pair,
      right_pair, project_value]

theorem input_le (k : Option Nat) (t : Tape r s z) (tags y : Word) :
    (input k (clientInput z (toss (primary t)) tags y)).length ≤
      (input k (clientInput z (toss t) tags y)).length := by
  cases k <;> simp only [input, id_eq, windowInput, clientInput, TreeStack.size_pair, toss,
    List.length_ofFn, Extra.width] <;> omega

theorem acts {U R τ : Type} {V : Actor U R τ} {req : Request U → Word}
    {reply : R → Word} {e : τ → Word} {d : Nat} {bound : Nat → Nat}
    (k : Option Nat) (t : Tape r s z) (tags : Word)
    (ok : Acts a V req (fun y ↦ input k (clientInput z (toss (primary t)) tags (reply y)))
      reply e d bound) :
    Acts (drive r s k.isSome a) V req (fun y ↦ input k (clientInput z (toss t) tags (reply y)))
      reply e d bound where
  boot y := by
    simp only [drive, Function.comp_apply, prepare_value]
    exact ok.boot y
  move := ok.move
  resume := ok.resume
  size n i v live le := ok.size n i v
    (live.change_start fun y h ↦ (input_le k t tags (reply y)).trans h) le

end ExtraClient

variable {D : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

theorem RawClient.expand (client : RawClient (channel S W m) q D) (p : Inputs S W m q r)
    {s : Nat → Nat} (time : ComputableInPolyTime s encUnary encUnary) :
    RawClient (channel S W m) q (Extra.expand s D) := by
  obtain ⟨a,b,fast,poly,ok⟩ := client
  refine ⟨ExtraClient.drive r s false a, b, ExtraClient.drive_time p.size.privateBits time false fast,
    poly, ?_⟩
  intro z t
  obtain ⟨e,run⟩ := ok z (ExtraClient.primary t)
  exact ⟨e,ExtraClient.acts none t [] run⟩

theorem FlexClient.expand (client : FlexClient (channel S W m) W T) (p : Inputs S W m q r)
    {s : Nat → Nat} (time : ComputableInPolyTime s encUnary encUnary) :
    FlexClient (channel S W m) W (Extra.expand s T) := by
  obtain ⟨a,b,fast,poly,ok⟩ := client
  refine ⟨ExtraClient.drive r s false a, b, ExtraClient.drive_time p.size.privateBits time false fast,
    poly, ?_⟩
  intro z t tags
  obtain ⟨e,run⟩ := ok z (ExtraClient.primary t) tags
  exact ⟨e,ExtraClient.acts none t (publicCode W z tags) run⟩

theorem RawControl.expand (client : RawControl (channel S W m) q B) (p : Inputs S W m q r)
    {s : Nat → Nat} (time : ComputableInPolyTime s encUnary encUnary) :
    RawControl (channel S W m) q (fun a ↦ Extra.expand s (B a)) := by
  obtain ⟨a,b,fast,poly,ok⟩ := client
  refine ⟨ExtraClient.drive r s true a, b, ExtraClient.drive_time p.size.privateBits time true fast,
    poly, ?_⟩
  intro z k t
  obtain ⟨e,run⟩ := ok z k (ExtraClient.primary t)
  exact ⟨e,ExtraClient.acts (some k) t [] run⟩

theorem FlexControl.expand (client : FlexControl (channel S W m) W U) (p : Inputs S W m q r)
    {s : Nat → Nat} (time : ComputableInPolyTime s encUnary encUnary) :
    FlexControl (channel S W m) W (fun a ↦ Extra.expand s (U a)) := by
  obtain ⟨a,b,fast,poly,ok⟩ := client
  refine ⟨ExtraClient.drive r s true a, b, ExtraClient.drive_time p.size.privateBits time true fast,
    poly, ?_⟩
  intro z k t tags
  obtain ⟨e,run⟩ := ok z k (ExtraClient.primary t) tags
  exact ⟨e,ExtraClient.acts (some k) t (publicCode W z tags) run⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
