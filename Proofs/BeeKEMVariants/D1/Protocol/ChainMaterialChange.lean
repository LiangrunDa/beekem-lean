module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialWatch

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

open Head.Relay
variable {B : ℕ} {rs : List (Material.Report M)} {done : View}

theorem exact_keys {keys : List ℕ} (put : Material.Puts tr q x keys) :
    (Material.gained tr q x) = keys.toFinset := by
  have eq := put.1
  rw [Material.flip_all] at eq
  apply Finset.eq_of_subset_of_card_le
  · rw [Material.gained,← eq]
    intro i hi
    obtain ⟨h,out⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp h).resolve_right out
  rw [Material.number_new,← put.2]
  exact List.toFinset_card_le keys

theorem before_change {keys : List ℕ}
    (z : Device) (ok : Paid B z (Material.marks (tr.idx q).state x))
    (put : Material.Puts tr q x keys) :
    Material.changes z keys = 2 * HotWire.committed tr q x ∧
    (∀ i ∈ keys, z.t.watch i = ∅) ∧
    z.t.debt (Material.marks (tr.idx q).state x) =
      z.t.debt (Material.marks (tr.base (q.val+1)).state x) ∧
    Material.used B z (Material.marks (tr.idx q).state x) =
      Material.used B z (Material.marks (tr.base (q.val+1)).state x) := by
  have new : ∀ i ∈ keys, i ∉ Material.marks (tr.idx q).state x := by
    intro i hi
    have h := List.mem_toFinset.mpr hi
    rw [← exact_keys tr put] at h
    exact (Finset.mem_sdiff.mp h).2
  exact ⟨(ok.each keys new).trans (congrArg (2 * ·) put.2),fun i hi ↦ ok.watch (new i hi),
    ok.static (Material.grows (tr.certified q).valid (tr.log_inc q) x)⟩

def storage (B n : ℕ) (x : Fin M) := Material.device B (bought tr n x)

theorem resident_paid (wide : 0 < B) (q : Fin Q) (x : Fin M) :
    Paid B (storage tr B q.val x) (Material.marks (tr.idx q).state x) := by
  rw [tr.old]
  exact (spent tr q.isLt.le x).paid wide

theorem fresh_once (wide : 0 < B) (q : Fin Q) (x : Fin M) :
    let z := storage tr B q.val x
    Material.changes z (Material.writes tr q x) = 2 * HotWire.committed tr q x ∧
      (∀ i ∈ Material.writes tr q x, z.t.watch i = ∅) ∧
      z.t.debt (Material.marks (tr.idx q).state x) =
        z.t.debt (Material.marks (tr.base (q.val+1)).state x) ∧
      Material.used B z (Material.marks (tr.idx q).state x) =
        Material.used B z (Material.marks (tr.base (q.val+1)).state x) :=
  before_change tr _ (resident_paid tr wide q x)
    ⟨(Material.updated tr q x).1,(Material.updated tr q x).2.1⟩

theorem trial_spent (src : Home.Origin tr q.val i b r e)
    (full : Home.Ordinary tr q x i) :
    Spent (trial tr q.val x b e) (Material.marks (tr.idx q).state x) := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  rw [Home.Ordinary,tr.old,src.rank] at full
  rw [tr.old]
  intro p hp
  rcases List.mem_append.mp hp with old | fresh
  · exact spent tr q.isLt.le x p old
  rw [List.mem_singleton] at fresh
  subst p
  exact Finset.image_mono Material.number (covered tr pub src.before q.isLt.le full)

theorem ordinary_paid (wide : 0 < B) (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) :
    Paid B (storage tr B (q.val+1) x) (Material.marks (tr.idx q).state x) := by
  obtain ⟨b,u,e,src,eq⟩ := staged tr hit
  rw [storage,eq]
  exact (trial_spent tr src full).paid wide

theorem ordinary_change (wide : 0 < B) (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (src : Home.Origin tr q.val i b r e) (full : Home.Ordinary tr q x i) :
    let z := storage tr B (q.val+1) x
    let key := Material.number (Meta.causal tr b e).name
    z.t.watch key = ∅ ∧ Material.changes z [key] = 2 ∧
      z.t.debt (Material.marks (tr.idx q).state x) =
        z.t.debt (Material.marks (tr.base (q.val+1)).state x) ∧
      Material.used B z (Material.marks (tr.idx q).state x) =
        Material.used B z (Material.marks (tr.base (q.val+1)).state x) := by
  have eq := before_change tr _ (ordinary_paid tr wide hit full) (Material.put_one tr hit src full)
  rw [HotWire.ordinary_added tr hit full] at eq
  exact ⟨eq.2.1 _ (List.mem_cons_self ..),eq.1,eq.2.2⟩

end Proofs.BeeKEM.Variants.C1.ChainMaterial
