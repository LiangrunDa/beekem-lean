module

public import Proofs.BeeKEM.PPT.Frontier.ClientModel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open TreeStack (size_pair size_unary)

def sampleInput (cfg hello outer inner : Word) (x : Nat) :=
  pair cfg (pair hello (pair outer (pair inner (unaryWord x))))

def sample (B : Builder) (w : Word) : Word :=
  let cfg := left w
  let hello := left (right w)
  let outer := left (right (right w))
  let rest := right (right (right w))
  synthetic B (qSeen cfg) (qTarget cfg) hello outer (left rest) (right rest).length

theorem sample_time (B : Builder) : ComputableInPolyTime (sample B) encBits encBits := by
  have w := ComputableInPolyTime.id' (encIn := encBits)
  have cfg := left_time w
  have rest := right_time (right_time (right_time w))
  exact synthetic_time B (Inspect.qSeen_time cfg) (Inspect.qTarget_time cfg)
    (left_time (right_time w)) (left_time (right_time (right_time w))) (left_time rest)
    (length_bits.comp (right_time rest))

structure Fit (S : Setup P bits) (m q : Nat → Nat) (B : Builder) (room : Nat → Nat) : Prop where
  poly : PolynomiallyBounded room
  setup : ∀ n (w : Word), w.length ≤ n → (settings S m q w).length ≤ room n
  snapshot : ∀ n (w : Word), w.length ≤ n → (sample B w).length ≤ room n

theorem fit (p : Inputs S W m q r) (B : Builder) : ∃ room, Fit S m q B room := by
  obtain ⟨a,b,cfg⟩ := (settings_time p).polyBounded_length.exists_le
  obtain ⟨c,d,val⟩ := (sample_time B).polyBounded_length.exists_le
  refine ⟨fun n ↦ a*(n+1)^b + c*(n+1)^d, by fun_prop, ?_, ?_⟩
  · intro n w hw
    have le := cfg w
    simp only [encBits_apply] at le
    exact le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ hw) _)).trans (Nat.le_add_right _ _))
  · intro n w hw
    have le := val w
    simp only [encBits_apply] at le
    exact le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ hw) _)).trans (Nat.le_add_left _ _))

def spare (room : Nat → Nat) (n : Nat) :=
  n + room n + (ledgerBound (room n) (room n) n + 3) + shadowBound (room n) (room n)

def overhead (room : Nat → Nat) (n : Nat) := 20 * spare room n + 10
def allowance (room : Nat → Nat) (n : Nat) := n + room (overhead room n)
def reserve (room bound : Nat → Nat) (n : Nat) := overhead room n + bound (allowance room n)

variable {room bound : Nat → Nat} {B : Builder} {k : Nat}

theorem overhead_poly (poly : PolynomiallyBounded room) :
    PolynomiallyBounded (overhead room) := by
  unfold overhead spare shadowBound recordBound unitBound ledgerBound viewBudget
    pairBudget listBudget
  fun_prop

theorem reserve_poly (poly : PolynomiallyBounded room) (pb : PolynomiallyBounded bound) :
    PolynomiallyBounded (reserve room bound) :=
  (overhead_poly poly).add (pb.comp (PolynomiallyBounded.id.add (poly.comp (overhead_poly poly))))

theorem Fit.header_le (fit : Fit S m q B room) {tape tags y : Word}
    (le : (windowInput k (clientInput z tape tags y)).length ≤ n) :
    (header S m q z k).length ≤ room n := by
  have lim := fit.setup n _ le
  simp only [settings, windowInput, clientInput, qWho, qTag, left_pair, right_pair, size_unary]
    at lim
  exact lim

theorem counts {cfg : Nat} (le : (header S m q z k).length ≤ cfg) : m z ≤ cfg ∧ q z ≤ cfg := by
  simp only [header, size_pair, unaryWord_length] at le
  omega

theorem Kept.spare_size {st : Veil.Cache (User (m z)) (P z)} (ok : Kept W z i n (M := m z) st)
    (cfg : (header S m q z k).length ≤ room n) (le : i ≤ q z + 1) :
    (publicCache W z (q z) st).length ≤ spare room n := by
  have h := counts cfg
  have cap := ledgerBound_mono h.1 h.2 (le_refl n)
  have len := ok.size le
  unfold spare
  omega

theorem Clean.spare_size {v : Observe.State (User (m z))} (ok : Clean (q z) i v)
    (cfg : (header S m q z k).length ≤ room n) (le : i ≤ q z + 1) :
    (shadow (q z) v).length ≤ spare room n := by
  have h := counts cfg
  have cap := shadowBound_mono h.1 h.2
  have len := ok.size le
  unfold spare
  omega

theorem sampleInput_le {cfg hello outer inner : Word} {x : Nat}
    (hc : cfg.length ≤ spare room n) (hh : hello.length ≤ spare room n)
    (ho : outer.length ≤ spare room n) (hi : inner.length ≤ spare room n)
    (hx : x ≤ spare room n) :
    (sampleInput cfg hello outer inner x).length ≤ overhead room n := by
  simp only [sampleInput, size_pair, unaryWord_length, overhead]
  omega

theorem pack_le {cfg hello outer inner log state : Word}
    (hc : cfg.length ≤ spare room n) (hh : hello.length ≤ spare room n)
    (ho : outer.length ≤ spare room n) (hi : inner.length ≤ spare room n)
    (hl : log.length ≤ spare room n) (hs : state.length ≤ bound (allowance room n)) :
    (pack cfg outer log hello inner state).length ≤ reserve room bound n := by
  simp only [pack, size_pair, reserve, overhead]
  omega

variable {hello : Response (User (m z)) (P z) (bits z)}
    {outer inner : Veil.Cache (User (m z)) (P z)}

theorem Fit.synthetic_le (fit : Fit S m q B room)
    (cfg : (header S m q z k).length ≤ room n) (h : (responseCode S W z hello).length ≤ n)
    (o : Kept W z i n outer) (j : Kept W z i n inner) (le : i ≤ q z+1) (x : User (m z)) :
    (synthetic B (message S z (S.fill z)) (effective q z k) (responseCode S W z hello)
      (publicCache W z (q z) outer) (publicCache W z (q z) inner) x.val).length ≤
      allowance room n := by
  have u := (Nat.le_of_lt_succ x.isLt).trans (counts cfg).1
  have cap := sampleInput_le (room := room) (n := n)
    (cfg.trans (by unfold spare; omega)) (h.trans (by unfold spare; omega))
    (o.spare_size cfg le) (j.spare_size cfg le) (u.trans (by unfold spare; omega))
  have len := fit.snapshot _ _ cap
  simp only [sample, sampleInput, header, qSeen, qTarget, left_pair, right_pair,
    unaryWord_length] at len
  exact len.trans (Nat.le_add_left _ _)

theorem Fit.rebuild_le (fit : Fit S m q B room)
    (cfg : (header S m q z k).length ≤ room n) (h : (responseCode S W z hello).length ≤ n)
    (o : Kept W z i n outer) (j : Kept W z i n inner) (le : i ≤ q z+1) (d : Nat)
    (req : Request (User (m z))) (y : Response (User (m z)) (P z) (bits z))
    (hy : (responseCode S W z y).length ≤ n) :
    (responseCode S W z (Redact.rebuild (S.fill z) (effective q z k) hello inner req
      (Veil.answer (Veil.quiet _) d outer req y))).length ≤ allowance room n := by
  have lo := o.rank.trans (Nat.succ_le_succ le)
  have li := j.rank.trans (Nat.succ_le_succ le)
  rw [← toUser_value B S W z (q z) _ _ d _ _ _ lo li req y]
  cases req with
  | compromise x =>
    simp only [toUser, requestCode, qTag, qWho, left_pair, right_pair, size_unary, ite_true]
    exact fit.synthetic_le cfg h o j le x
  | _ =>
    simp only [toUser, requestCode, qTag, left_pair, size_unary]
    exact hy.trans (Nat.le_add_right _ _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
