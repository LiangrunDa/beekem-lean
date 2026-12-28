module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialSaved

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

open Head.Relay
variable {B : ℕ} {rs : List (Material.Report M)} {done : View}

def Spent (rs : List (Material.Report M)) (done : View) : Prop :=
  ∀ p ∈ rs, (Material.names p.2).toFinset.image Material.number ⊆ done

theorem spent (last : n ≤ Q) (x : Fin M) :
    Spent (bought tr n x) (Material.marks (tr.base n).state x) :=
  fun _ mem ↦ Finset.image_mono Material.number (settled tr last mem)

theorem Spent.rows (ok : Spent rs done) :
    ∀ t ∈ Material.rows rs, t.2 ∈ done := by
  intro t mem
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  exact ok p hp (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hk))

theorem later (B : ℕ) (z : Device) (xs : Material.Rows)
    (prior : z.t.bank.later ⊆ done) (safe : ∀ t ∈ xs, t.2 ∈ done) :
    (xs.foldl (Device.insertOne B) z).t.bank.later ⊆ done := by
  induction xs generalizing z with
  | nil => exact prior
  | cons p xs ih =>
    refine ih _ ?_ (fun t ht ↦ safe t (List.mem_cons_of_mem _ ht))
    have once : (z.t.bank.raise B).later = z.t.bank.later := by rw [Bank.raise]; split <;> rfl
    have grow := Finset.insert_subset_iff.mpr (And.intro (safe p (List.mem_cons_self ..)) prior)
    simp only [Device.insertOne,Table.install,Bank.step,Bank.add]
    split <;> simp [*]

structure Paid (B : ℕ) (z : Device) (done : View) : Prop where
  valid : z.Good B
  span : ∀ g, z.t.span g ⊆ done
  later : z.t.bank.later ⊆ done

theorem Spent.paid (ok : Spent rs done) (wide : 0 < B) :
    Paid B (Material.device B rs) done := by
  obtain ⟨good,_,link⟩ := Device.scan wide (Material.rows rs)
  refine ⟨good,?_,later B Device.base _ (Finset.empty_subset _) ok.rows⟩
  intro g i hi
  exact ok.rows (g,i) ((link g i).mp hi)

variable {z : Device}

theorem Paid.clear (ok : Paid B z done) (g : ℕ) :
    Material.settled B z done g = true :=
  (Material.settled_iff ok.valid done g).mpr (ok.span g)

theorem Paid.watch (ok : Paid B z done) (out : i ∉ done) : z.t.watch i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g obs
  exact out (ok.span g (Finset.mem_union_left _ ((ok.valid.1.inverse i g).mp obs)))

theorem Paid.static (ok : Paid B z done) (le : done ⊆ u) :
    z.t.debt done = z.t.debt u ∧ Material.used B z done = Material.used B z u := by
  constructor
  · funext g
    have sub : z.t.hot g ⊆ done := (Finset.subset_union_left).trans (ok.span g)
    rw [Table.debt,Table.debt,Finset.sdiff_eq_empty_iff_subset.mpr sub,
      Finset.sdiff_eq_empty_iff_subset.mpr (sub.trans le)]
  rw [Material.used,Material.used,Finset.inter_eq_left.mpr ok.later,
    Finset.inter_eq_left.mpr (ok.later.trans le)]

theorem Paid.each (ok : Paid B z done) (keys : List ℕ) (new : ∀ a ∈ keys, a ∉ done) :
    Material.changes z keys = 2 * keys.length := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    have eq := ih (fun b hb ↦ new b (List.mem_cons_of_mem _ hb))
    unfold Material.changes at eq ⊢
    rw [List.map_cons,List.sum_cons,eq,ok.watch (new a (List.mem_cons_self ..)),
      Finset.card_empty,List.length_cons]
    omega

end Proofs.BeeKEM.Variants.C1.ChainMaterial
