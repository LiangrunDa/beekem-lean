module

public import Proofs.BeeKEM.PPT.Frontier.Work

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.Meter (Generator)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {src : Source G}

private theorem wrap_value {A Y : Type} (src : Source G) (f : Step) (z k : Nat)
    (F : X z → A) (out : A → Y → Bool) (u : Word) (y : Y)
    (t : IdealSecret.Bits (Nat.clog 2 (G z).width))
    (ok : ∀ i, f (((z,k),u),src.code z ((G z).get i)) = out (F ((G z).get i)) y) :
    src.wrap f k ((z,u),List.ofFn t) = (Oracle.RandomBits.compile (G z) F).run out (t,y) := by
  simp only [Source.wrap, rank_word, Program.run, Oracle.RandomBits.value]
  by_cases h : (rank _ t).val < (G z).width
  · rw [ite_eq_left h, dite_eq_left h, src.value z ⟨_,h⟩]
    exact ok _
  · rw [ite_eq_right h, dite_eq_right h]

theorem KeyWork.compile {E : KeyEncoding P} {F : ∀ z, Nat → X z → Atomic.Key (P z)}
    (w : KeyWork src E F) : KeyBody E (programs G F) := by
  obtain ⟨f, time, ok⟩ := w
  refine ⟨src.wrap f, ⟨src.count_time F, src.wrap_time time⟩, ?_⟩
  intro k z y t
  exact wrap_value src f z k (F z k) (fun c x ↦ (c x).value)
    (E z y) y t (fun i ↦ ok z k i y)

theorem RootWork.compile {E : RootEncoding P bits}
    {F : ∀ z, Nat → X z → Atomic.Output (P z) (bits z)}
    (w : RootWork src E F) : RootBody E (programs G F) := by
  obtain ⟨f, time, ok⟩ := w
  refine ⟨src.wrap f, ⟨src.count_time F, src.wrap_time time⟩, ?_⟩
  intro k z x b t
  exact wrap_value src f z k (F z k)
    (fun c (y : (P z).PK × IdealSecret.Bits (bits z)) ↦ (c y.1 y.2).value)
    (E z x b) (x,b) t (fun i ↦ ok z k i x b)

theorem pad_time {S : Setup P bits} {W : Wire P} {C : Local}
    (h : Sizes S m q r) (alg : Algorithms S W C) :
    ComputableInPolyTime (fun z ↦ message S z (S.fill z)) encUnary encBits := by
  have zeros := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate h.pairs (.const false))
  have pair := alg.time.pair.comp (ComputableInPolyTime.id'.prod zeros)
  refine pair.snd'.of_enc_eq ?_
  intro z
  change encBits (message S z (S.fill z)) =
    encBits (C.pair (z,List.replicate (S.pairs z).length false)).2
  rw [← List.ofFn_const, alg.keys]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier
