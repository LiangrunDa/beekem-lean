module

public import Proofs.BeeKEMVariants.D1.Simulation.Requirements

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier BeeKEMVariants.Dynamic.Embedding
open scoped ENNReal

abbrev Gen := ℕ × Word → Word × Word
abbrev Derive := ℕ × Word × Word → Word

variable {L n m q r : ℕ → ℕ}

def generated (L : ℕ → ℕ) (g : Gen) (z : ℕ) (x : Bits (L z)) := g (z,List.ofFn x)
def shared (L : ℕ → ℕ) (g : Gen) (h : Derive) (z : ℕ) (x y : Bits (L z)) :=
  h (z,(generated L g z y).1,(generated L g z x).2)

structure Source (L n : ℕ → ℕ) where
  gen : Gen
  derive : Derive
  length : ComputableInPolyTime L encUnary encUnary
  width : ComputableInPolyTime n encUnary encUnary
  gen_time : ComputableInPolyTime gen (encProd encUnary encBits) (encProd encBits encBits)
  derive_time : ComputableInPolyTime derive (encProd encUnary (encProd encBits encBits)) encBits
  private_length : ∀ z x, (generated L gen z x).2.length = n z
  shared_length : ∀ z x y, (shared L gen derive z x y).length = n z
  unique : ∀ z x y, (generated L gen z x).1 = (generated L gen z y).1 →
    (generated L gen z x).2 = (generated L gen z y).2
  symmetry : ∀ z x y, shared L gen derive z x y = shared L gen derive z y x

namespace Source

def ofInputs {P : ℕ → Suite} {S : Setup P n} {W : Wire P}
    (p : Inputs S W m q r) : Source (fun z ↦ (S.pairs z).length) n where
  gen := p.program.pair
  derive := p.program.share
  length := p.size.pairs
  width := p.size.secret
  gen_time := p.good.time.pair
  derive_time := p.good.time.share
  private_length z x := by simp only [generated,p.good.keys z,PPT.message,List.length_ofFn]
  shared_length z x y := by simp only [shared,generated,p.good.keys z,p.good.share z,List.length_ofFn]
  unique z x y he := by
    simp only [generated,p.good.keys z] at he ⊢
    rw [← S.pointwise z x, ← S.pointwise z y, (W.pk z).injective he]
  symmetry z x y := by
    simp only [shared,generated,p.good.keys z,p.good.share z]
    rw [← S.pointwise z x, ← S.pointwise z y, (S.K z).symmetry]

variable (d : Source L n) (z : ℕ)

abbrev Public := Set.range (fun x ↦ (generated L d.gen z x).1)
abbrev Secret := Set.range (fun x ↦ (generated L d.gen z x).2)

def pk (x : Bits (L z)) : d.Public z := ⟨_,x,rfl⟩
def sk (x : Bits (L z)) : d.Secret z := ⟨_,x,rfl⟩

private theorem of_width {w : Word} {b : ℕ} (eq : w.length = b) :
    List.ofFn (KeyLaw.readBits b w) = w := by
  apply List.ext_getElem
  · rw [List.length_ofFn,eq]
  intro i _ hi
  rw [List.getElem_ofFn]
  exact (congrArg (fun v : Option Bool ↦ v.getD false) (List.getElem?_eq_getElem hi))

theorem code_secret (w : d.Secret z) :
    List.ofFn (KeyLaw.readBits (n z) w.val) = w.val := by
  apply of_width
  obtain ⟨x,hx⟩ := w.property
  rw [← hx]
  exact d.private_length z x

theorem code_shared (u : d.Public z) (v : d.Secret z) :
    List.ofFn (KeyLaw.readBits (n z) (d.derive (z,u.val,v.val))) = d.derive (z,u.val,v.val) := by
  apply of_width
  obtain ⟨x,hx⟩ := v.property
  obtain ⟨y,hy⟩ := u.property
  rw [← hx, ← hy]
  exact d.shared_length z x y

def encode : d.Secret z ↪ Bits (n z) where
  toFun x := KeyLaw.readBits (n z) x.val
  inj' := by
    intro x y h
    apply Subtype.ext
    exact (d.code_secret z x).symm.trans ((congrArg List.ofFn h).trans (d.code_secret z y))

def suite : Suite where
  PK := d.Public z
  SK := d.Secret z
  DK := Bits (n z)
  CT := Unit
  Coins := Unit
  eqPK := inferInstance
  share u v := KeyLaw.readBits (n z) (d.derive (z,u.val,v.val))
  enc _ _ _ := ()
  dec _ _ := none

def keys : Keys (d.suite z) where
  sk a := d.sk z (Classical.choose a.property)
  symmetry a b := by
    change KeyLaw.readBits (n z) (d.derive (z,b.val,(d.sk z (Classical.choose a.property)).val)) =
      KeyLaw.readBits (n z) (d.derive (z,a.val,(d.sk z (Classical.choose b.property)).val))
    have eq := d.symmetry z (Classical.choose a.property) (Classical.choose b.property)
    have spec (u : d.Public z) : (generated L d.gen z (Classical.choose u.property)).1 = u.val :=
      Classical.choose_spec u.property
    rw [shared,shared,spec a,spec b] at eq
    exact congrArg (KeyLaw.readBits (n z)) eq

def decode : Bits (n z) → d.Secret z :=
  let _ : Nonempty (d.Secret z) := ⟨d.sk z (fun _ ↦ false)⟩
  Function.invFun (d.encode z)

theorem decode_encode : Function.LeftInverse (d.decode z) (d.encode z) := by
  let _ : Nonempty (d.Secret z) := ⟨d.sk z (fun _ ↦ false)⟩
  exact Function.leftInverse_invFun (d.encode z).injective

def setup : Setup d.suite n where
  K := d.keys
  pairs z := ⟨L z,fun t ↦ ⟨(d.pk z t,d.sk z t),1⟩⟩
  coins _ := ⟨0,fun _ ↦ ⟨(),1⟩⟩
  pointwise z t := by
    apply Subtype.ext
    exact d.unique z (Classical.choose (d.pk z t).property) t
      (Classical.choose_spec (d.pk z t).property)
  e := d.encode
  decode := d.decode
  parse := d.decode_encode
  key _ := Equiv.refl _
  inverseSteps _ _ := 1

def empty : Unit ↪ Word := ⟨fun _ ↦ [],fun _ _ _ ↦ Subsingleton.elim _ _⟩

def wire : Wire d.suite where
  pk _ := ⟨Subtype.val,Subtype.val_injective⟩
  ct _ := empty

def program : Local := ⟨d.gen,d.derive,fun _ ↦ []⟩

theorem pair_correct : PairCorrect d.setup d.wire d.program := by
  intro z x
  change generated L d.gen z x = ((d.pk z x).val,
    List.ofFn (KeyLaw.readBits (n z) (d.sk z x).val))
  rw [d.code_secret z]
  rfl

theorem share_correct : ShareCorrect d.setup d.wire d.program := by
  intro z u v
  change d.derive (z,u.val,List.ofFn (KeyLaw.readBits (n z) v.val)) =
    List.ofFn (KeyLaw.readBits (n z) (d.derive (z,u.val,v.val)))
  exact (congrArg (fun t ↦ d.derive (z,u.val,t)) (d.code_secret z v)).trans
    (d.code_shared z u v).symm

abbrev Fast (f : ℕ → ℕ) := ComputableInPolyTime f encUnary encUnary

variable (hm : Fast m) (hq : Fast q) (hr : Fast r)

def inputs (hm : Fast m) (hq : Fast q) (hr : Fast r) : Inputs d.setup d.wire m q r where
  size := ⟨hm,hq,hr,d.width,d.length,.const 0⟩
  program := d.program
  good := ⟨⟨d.gen_time,d.derive_time,.const []⟩,d.pair_correct,d.share_correct,fun _ _ _ _ ↦ rfl⟩
  coin := ⟨fun _ ↦ empty,fun _ ↦ [],.const [],fun _ _ ↦ rfl⟩

theorem guarantee (secure : WordHKR L n d.gen d.derive)
    (scan : Scanners (d.inputs hm hq hr)) {A : ℕ → Type} {C : D1Port.Family d.suite n m r A}
    (ok : D1Port.Uniform d.setup d.wire m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta d.setup z (Stage.deploy C q z k)|) :=
  conclude (d.inputs hm hq hr) secure scan ok

end Source
end BeeKEMVariants.Dynamic.Requirements
end
