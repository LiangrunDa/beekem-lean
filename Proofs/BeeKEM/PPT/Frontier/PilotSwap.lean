module

public import Proofs.BeeKEM.PPT.Frontier.PilotBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live Live.Wide Live.Wide.Select Oracle
open Phase.Learning.Meter (Generator)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def combine {P : Suite} {n m q h : Nat} (x y : Plain.Reserve P n m q h) :=
  implant (Derived.tags x.1.1.1) (Intake.initial x.1.1.1)
    (fun u ↦ (x.1.1.1.1 (Wide.init u)).2) y

structure SeedMix {α : Type} (G : Generator α) where
  mix : α → α → α
  perm : Equiv.Perm (Fin G.width × Fin G.width)
  value : ∀ j l, let p := perm (j,l)
    (G.get p.1,G.get p.2) = (mix (G.get j) (G.get l),mix (G.get l) (G.get j))

namespace SeedMix

variable {α β ι : Type} {N : Nat} {G : Generator α} {J : Generator β}

def keep (G : Generator α) : SeedMix G where
  mix x _ := x
  perm := Equiv.refl _
  value _ _ := rfl

def swap (G : Generator α) : SeedMix G where
  mix _ y := y
  perm := Equiv.prodComm _ _
  value _ _ := rfl

private theorem both_get (j : Fin G.width) (l : Fin J.width) :
    (G.both J).get (finProdFinEquiv (j,l)) = (G.get j,J.get l) := by
  simp only [Generator.get,Generator.both,Equiv.symm_apply_apply]

def both (u : SeedMix G) (v : SeedMix J) : SeedMix (G.both J) where
  mix x y := (u.mix x.1 y.1,v.mix x.2 y.2)
  perm :=
    let parts := (finProdFinEquiv (m := G.width) (n := J.width)).symm
    let split := (parts.prodCongr parts).trans (Equiv.prodProdProdComm _ _ _ _)
    split.trans ((u.perm.prodCongr v.perm).trans split.symm)
  value j l := by
    let a := (finProdFinEquiv.symm j : Fin G.width × Fin J.width)
    let b := (finProdFinEquiv.symm l : Fin G.width × Fin J.width)
    let r := u.perm (a.1,b.1)
    let s := v.perm (a.2,b.2)
    change ((G.both J).get (finProdFinEquiv (r.1,s.1)),
      (G.both J).get (finProdFinEquiv (r.2,s.2))) = _
    rw [both_get,both_get]
    exact congrArg₂ (fun p : α × α ↦ fun t : β × β ↦ ((p.1,t.1),(p.2,t.2)))
      (u.value a.1 b.1) (v.value a.2 b.2)

def array (e : ι ≃ Fin N) (u : ι → SeedMix G) : SeedMix (G.array e) where
  mix x y i := (u i).mix (x i) (y i)
  perm :=
    let row := Generator.unpack G.width e
    let cols := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin G.width) (fun _ ↦ Fin G.width)
    let split := (row.prodCongr row).trans cols.symm
    split.trans ((Equiv.piCongrRight fun i ↦ (u i).perm).trans split.symm)
  value j l := by
    let row := Generator.unpack G.width e
    let r i := (u i).perm (row j i,row l i)
    change ((G.array e).get (row.symm (fun i ↦ (r i).1)),
      (G.array e).get (row.symm (fun i ↦ (r i).2))) = _
    simp only [Generator.array_value,row,Equiv.apply_symm_apply]
    erw [G.array_value e j,G.array_value e l]
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst ((u i).value (row j i) (row l i)))
      (funext fun i ↦ congrArg Prod.snd ((u i).value (row j i) (row l i)))

def vector (u : SeedMix G) (N : Nat) : SeedMix (G.vector N) :=
  array (Equiv.refl (Fin N)) fun _ ↦ u

end SeedMix

variable {P : Nat → Suite} {bits : Nat → Nat} (S : Setup P bits) (m q : Nat → Nat) (z : Nat)

local notation "H" => Varying.height q

def layout : SeedMix (Training.trials S m q z) :=
  let g := S.T.pairs z
  let names := SeedMix.array (Wide.code (m z) (q z) (H z))
    (Sum.elim (fun _ ↦ SeedMix.keep g) (fun _ ↦ SeedMix.swap g))
  let origin := (SeedMix.keep g.first).both (SeedMix.swap g)
  let row := origin.both (SeedMix.swap ((S.T.extra m q H z).vector (H z)))
  let draw := names.both (row.vector (q z+1))
  let b := RandomBits.bitsOf (bits z)
  let samples := SeedMix.swap (b.array (RandomBits.number (q z+1)))
  let grid := SeedMix.swap ((b.vector (H z)).vector (q z+1))
  ((draw.both samples).both (SeedMix.swap b)).both grid

private theorem layout_value (x y : Plain.Tapes P bits m q H z) :
    (layout S m q z).mix x y = combine x y := by
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) rfl) rfl) rfl
  cases a <;> rfl

def perm : Equiv.Perm (Training.Draws S m q z × Training.Draws S m q z) :=
  let e := finCongr (Training.width_pow S m q z)
  let both := e.prodCongr e
  both.trans ((layout S m q z).perm.trans both.symm)

theorem perm_get (j l : Training.Draws S m q z) :
    let s := Training.side S m q z
    let p := perm S m q z (j,l)
    (s p.1,s p.2) = (combine (s j) (s l),combine (s l) (s j)) := by
  intro s p
  let e := finCongr (Training.width_pow S m q z)
  let v := (layout S m q z).perm (e j,e l)
  let G := Training.trials S m q z
  change (G.get (e (e.symm v.1)),G.get (e (e.symm v.2))) = _
  rw [e.apply_symm_apply,e.apply_symm_apply]
  exact ((layout S m q z).value (e j) (e l)).trans
    (congrArg₂ Prod.mk (layout_value S m q z (s j) (s l)) (layout_value S m q z (s l) (s j)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
