module

public import Proofs.BeeKEM.PPT.Frontier.IntakeShuffle

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select Oracle
open Phase.Learning.Meter (Generator Primitive)

section
variable {α β α' β' γ : Type}

private def SeedMap (A : Generator α) (B : Generator β) (f : α → β) : Prop :=
  ∃ e : Fin A.width ≃ Fin B.width, ∀ w, B.get (e w) = f (A.get w)

private def PairMap (A : Generator α) (B : Generator β)
    (A' : Generator α') (B' : Generator β') (f : α × β → α' × β') : Prop :=
  ∃ e : (Fin A.width × Fin B.width) ≃ (Fin A'.width × Fin B'.width),
    ∀ w, (A'.get (e w).1,B'.get (e w).2) = f (A.get w.1,B.get w.2)

private def separate (A : Generator α) (B : Generator β) :
    Fin (A.both B).width ≃ (Fin A.width × Fin B.width) := finProdFinEquiv.symm

private theorem combine_get (A : Generator α) (B : Generator β)
    (w : Fin A.width × Fin B.width) :
    (A.both B).get ((separate A B).symm w) = (A.get w.1,B.get w.2) := by
  change (A.get (separate A B ((separate A B).symm w)).1,
    B.get (separate A B ((separate A B).symm w)).2) = _
  rw [Equiv.apply_symm_apply]

variable {A : Generator α} {B : Generator β} {A' : Generator α'} {B' : Generator β'}
    {f : α × β → α' × β'}

private theorem PairMap.join (u : PairMap A B A' B' f) :
    SeedMap (A.both B) (A'.both B') f := by
  obtain ⟨e,ok⟩ := u
  refine ⟨(separate A B).trans (e.trans (separate A' B').symm),fun w ↦ ?_⟩
  exact (combine_get A' B' (e (separate A B w))).trans (ok (separate A B w))

private theorem PairMap.flip (u : PairMap A B A' B' f) :
    PairMap B A B' A' (fun w ↦ (f w.swap).swap) := by
  obtain ⟨e,ok⟩ := u
  refine ⟨(Equiv.prodComm _ _).trans (e.trans (Equiv.prodComm _ _)),fun w ↦ ?_⟩
  exact congrArg Prod.swap (ok w.swap)

private theorem PairMap.before (u : PairMap A B A' B' f) (C : Generator γ) :
    PairMap (C.both A) B (C.both A') B' (fun w ↦
      let v := f (w.1.2,w.2)
      ((w.1.1,v.1),v.2)) := by
  obtain ⟨e,ok⟩ := u
  let l := ((separate C A).prodCongr (Equiv.refl (Fin B.width))).trans (Equiv.prodAssoc _ _ _)
  let r := ((separate C A').prodCongr (Equiv.refl (Fin B'.width))).trans (Equiv.prodAssoc _ _ _)
  refine ⟨l.trans (((Equiv.refl _).prodCongr e).trans r.symm),fun w ↦ ?_⟩
  let a := separate C A w.1
  let b := e (a.2,w.2)
  change ((C.both A').get ((separate C A').symm (a.1,b.1)),B'.get b.2) = _
  rw [combine_get]
  exact congrArg (fun v : α' × β' ↦ ((C.get a.1,v.1),v.2)) (ok (a.2,w.2))

private theorem PairMap.after (u : PairMap A B A' B' f) (C : Generator γ) :
    PairMap (A.both C) B (A'.both C) B' (fun w ↦
      let v := f (w.1.1,w.2)
      ((v.1,w.1.2),v.2)) := by
  obtain ⟨e,ok⟩ := u
  let a₁ := (separate A C).trans (Equiv.prodComm _ _)
  let a₂ := (separate A' C).trans (Equiv.prodComm _ _)
  let l := (a₁.prodCongr (Equiv.refl (Fin B.width))).trans (Equiv.prodAssoc _ _ _)
  let r := (a₂.prodCongr (Equiv.refl (Fin B'.width))).trans (Equiv.prodAssoc _ _ _)
  refine ⟨l.trans (((Equiv.refl _).prodCongr e).trans r.symm),fun w ↦ ?_⟩
  let a := separate A C w.1
  let b := e (a.1,w.2)
  change ((A'.both C).get ((separate A' C).symm (b.1,a.2)),B'.get b.2) = _
  rw [combine_get]
  exact congrArg (fun v : α' × β' ↦ ((v.1,C.get a.2),v.2)) (ok (a.1,w.2))

private theorem SeedMap.depend (C : Generator γ) {g : γ → α → β}
    (u : ∀ c, SeedMap A B (g c)) :
    SeedMap (C.both A) (C.both B) (fun w ↦ (w.1,g w.1 w.2)) := by
  unfold SeedMap at u
  choose e ok using u
  apply PairMap.join
  refine ⟨Equiv.prodCongrRight (fun i ↦ e (C.get i)),fun w ↦ ?_⟩
  exact Prod.ext rfl (ok (C.get w.1) w.2)

private theorem SeedMap.before {g : α → β} (u : SeedMap A B g) (C : Generator γ) :
    SeedMap (C.both A) (C.both B) (fun w ↦ (w.1,g w.2)) :=
  SeedMap.depend C (g := fun _ ↦ g) (fun _ ↦ u)

private theorem SeedMap.after {g : α → β} (u : SeedMap A B g) (C : Generator γ) :
    SeedMap (A.both C) (B.both C) (fun w ↦ (g w.1,w.2)) := by
  obtain ⟨e,ok⟩ := u
  apply PairMap.join
  exact ⟨e.prodCongr (Equiv.refl _),fun w ↦ Prod.ext (ok w.1) rfl⟩

end

variable {P : Nat → Suite} (T : Primitive P) (bits m q h Q : Nat → Nat) (z : Nat)
    (M : Order (m z) (q z) (h z))

private theorem tagged_map {β β' : Type} {B : Generator β} {B' : Generator β'}
    {f : Names (P z) (m z) (q z) (h z) × β → Names (P z) (m z) (q z) (h z) × β'}
    (u : PairMap (T.inventory m q h z) B (T.inventory m q h z) B' f) :
    PairMap (RandomBits.tagged T bits m q h z) B (RandomBits.tagged T bits m q h z) B'
      (fun p ↦ let v := f ((scene p.1).1,p.2); (rename p.1 v.1,v.2)) := by
  let g := RandomBits.bitsOf (bits z)
  have row := u.after ((T.row m q h z).vector (q z+1))
  have side := (row.after (g.array (RandomBits.number (q z+1)))).after g
  have reserve := side.after ((g.vector (h z)).vector (q z+1))
  have root := reserve.before ((T.origin z).both g)
  have pool := root.after (((T.pairs z).both (T.extra m q h z)).vector (h z))
  exact pool.after ((T.keys z).vector (h z))

theorem key_perm :
    let A := rawKey T bits m q h Q z
    ∃ e : Fin A.width ≃ Fin A.width, ∀ w, A.get (e w) = keySwap M (A.get w) := by
  let n := sizes m q h z + 1
  let e := Wide.code (m z) (q z) (h z)
  let g := T.pairs z
  let extra := ((T.keys z).vector n).both ((T.coins z).vector n)
  have move (a : Flex.Machine.Address) :
      PairMap (T.inventory m q h z) (g.vector n) (T.inventory m q h z) (g.vector n)
        (exchangeAlongSucc e (M a)) :=
    ⟨swapSuccEquiv g (M a),swap_arraySucc_get g e (M a)⟩
  have inside (a : Flex.Machine.Address) :=
    let u := tagged_map T bits m q h z (move a)
    (((u.flip.before g).after extra).flip.join).before (RandomBits.position n)
  exact SeedMap.depend (RandomBits.address (Q z) (h z))
    (g := fun a w ↦ (keySwap (P := P z) (n := bits z) M (a,w)).2) inside

theorem enc_perm :
    let A := rawEnc T bits m q h Q z
    let B := RandomBits.cipherSamples T (RandomBits.tagged T bits m q h) Q h (sizes m q h) z
    ∃ e : Fin A.width ≃ Fin B.width, ∀ w, B.get (e w) = encSwap M (A.get w) := by
  let n := sizes m q h z
  let e := Wide.code (m z) (q z) (h z)
  let g := T.pairs z
  let extra := ((T.keys z).vector n).both ((T.coins z).vector n)
  have move (a : Flex.Machine.Address) :
      PairMap (T.inventory m q h z) (g.vector n) (T.inventory m q h z) (g.first.vector n)
        (fun p ↦ let v := exchangeAlong e (M a) p; (v.1,Prod.fst ∘ v.2)) := by
    refine ⟨swapEquiv g (M a),fun w ↦ ?_⟩
    refine (congrArg (Prod.mk ((T.inventory m q h z).get (swapEquiv g (M a) w).1))
      (get_first_vector g n (swapEquiv g (M a) w).2)).trans ?_
    exact congrArg (fun v : Names (P z) (m z) (q z) (h z) × (Fin n → Batch.Pair (P z)) ↦
      (v.1,Prod.fst ∘ v.2)) (swap_array_get g e (M a) w)
  have inside (a : Flex.Machine.Address) :=
    let u := tagged_map T bits m q h z (move a)
    (((u.flip.before g.first).flip.join).after extra).before (RandomBits.position n)
  exact SeedMap.depend (RandomBits.address (Q z) (h z))
    (g := fun a w ↦ (encSwap (P := P z) (n := bits z) M (a,w)).2) inside

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
