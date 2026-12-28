module

public import Proofs.BeeKEM.Security.SelectCoins

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory Batch.Path

variable {P : Suite} {m q h : Nat}

def rotate (π : Equiv.Perm (Index m q h)) (s : Row P m q h) : Row P m q h :=
  (s.1, fun l ↦ ((s.2 l).1, (s.2 l).2 ∘ π))

def permute (π : Slot q → Equiv.Perm (Index m q h)) (r : Rows P m q h) : Rows P m q h :=
  fun j ↦ rotate (π j) (r j)

def applyRows (π : Table P m q h → Slot q → Equiv.Perm (Index m q h)) (x : Draw P m q h) :
    Draw P m q h :=
  (x.1, permute (π (table x)) x.2)

def recoin (j : Slot q) (ok : Address m q h → Bool) (x : Draw P m q h) : Draw P m q h :=
  applyRows (fun tab i ↦ if i = j then shuffle j ok tab else Equiv.refl _) x

def recoinAll (ok : Slot q → Address m q h → Bool) (x : Draw P m q h) : Draw P m q h :=
  applyRows (fun tab j ↦ shuffle j (ok j) tab) x

section Point

variable (j : Slot q) (ok : Address m q h → Bool) (mask : Slot q → Address m q h → Bool)
    (x : Draw P m q h)

theorem recoin_now : (recoin j ok x).2 j = rotate (shuffle j ok (table x)) (x.2 j) := by
  simp only [recoin, applyRows, permute, ↓reduceIte]

theorem recoin_else {i : Slot q} (ne : i ≠ j) : (recoin j ok x).2 i = x.2 i := by
  simp only [recoin, applyRows, permute, ite_eq_right ne]
  rfl

theorem recoin_coin (l : Fin h) (a : Index m q h) :
    (((recoin j ok x).2 j).2 l).2 a = ((x.2 j).2 l).2 (shuffle j ok (table x) a) := by
  rw [recoin_now]
  rfl

theorem recoinAll_coin (l : Fin h) (a : Index m q h) :
    (((recoinAll mask x).2 j).2 l).2 a =
      ((x.2 j).2 l).2 (shuffle j (mask j) (table x) a) := rfl

theorem recoin_recipient (l : Fin h) {p : P.PK} (mem : p ∈ List.ofFn (prior j (table x))) :
    (((recoin j ok x).2 j).2 l).2 (recipient j (table x) p) =
      ((x.2 j).2 l).2 (address j ok (table x) p) := by
  rw [recoin_coin, shuffle_recipient j ok (table x) mem]

theorem recoinAll_recipient (l : Fin h) {p : P.PK} (mem : p ∈ List.ofFn (prior j (table x))) :
    (((recoinAll mask x).2 j).2 l).2 (recipient j (table x) p) =
      ((x.2 j).2 l).2 (address j (mask j) (table x) p) := by
  rw [recoinAll_coin, shuffle_recipient j (mask j) (table x) mem]

theorem recoinAll_table : table (recoinAll mask x) = table x := rfl

theorem recoinAll_valid (K : Keys P) : Valid K (recoinAll mask x) ↔ Valid K x := Iff.rfl

end Point

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem rotate_preserving (π : Equiv.Perm (Index m q h)) :
    MeasurePreserving (rotate π) (rowLaw S m q h) (rowLaw S m q h) := by
  let ν := Batch.Pool.extras (P := P) S.keys S.coins (count m q h)
  have mp := (MeasurePreserving.id (Measure.pi fun _ : Index m q h ↦ S.keys)).prod
    (Batch.Pool.read_preserving π.toEmbedding S.coins)
  exact (MeasurePreserving.id S.root).prod (measurePreserving_pi (fun _ : Fin h ↦ ν)
    (fun _ ↦ ν) (f := fun _ ↦ Prod.map id (fun coins a ↦ coins (π a))) (fun _ ↦ mp))

theorem permute_preserving (π : Slot q → Equiv.Perm (Index m q h)) :
    MeasurePreserving (permute π) (rowsLaw S m q h) (rowsLaw S m q h) :=
  measurePreserving_pi (fun _ : Slot q ↦ rowLaw S m q h) (fun _ ↦ rowLaw S m q h)
    (f := fun j ↦ rotate (π j)) (fun j ↦ rotate_preserving S (π j))

variable [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem applyRows_preserving (π : Table P m q h → Slot q → Equiv.Perm (Index m q h)) :
    MeasurePreserving (applyRows π) (draws S m q h) (draws S m q h) := by
  let pub := fun x : Names P m q h ↦ fun a ↦ (x a).1
  have tab : Measurable pub := measurable_pi_iff.mpr
    (fun a ↦ measurable_fst.comp (measurable_pi_apply a))
  have eval : Measurable (fun x : Table P m q h × Rows P m q h ↦ permute (π x.1) x.2) :=
    measurable_from_prod_countable_right fun t ↦ (permute_preserving S (π t)).measurable
  exact (MeasurePreserving.id (namesLaw S m q h)).skew_product
    (g := fun x ↦ permute (π (pub x))) (eval.comp (tab.prodMap measurable_id))
    (ae_of_all _ fun x ↦ (permute_preserving S (π (pub x))).map_eq)

theorem recoin_preserving (j : Slot q) (ok : Address m q h → Bool) :
    MeasurePreserving (recoin j ok) (draws S m q h) (draws S m q h) :=
  applyRows_preserving S (fun tab i ↦ if i = j then shuffle j ok tab else Equiv.refl _)

theorem recoinAll_preserving (ok : Slot q → Address m q h → Bool) :
    MeasurePreserving (recoinAll ok) (draws S m q h) (draws S m q h) :=
  applyRows_preserving S (fun tab j ↦ shuffle j (ok j) tab)

end Proofs.BeeKEM.Security.Live.Wide.Select
