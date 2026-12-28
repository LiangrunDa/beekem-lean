module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialStore

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

theorem step (clean : Bare h) (only : incoming tr q x = [.real h])
    (put : Material.Puts tr q x [Material.number h.name]) :
    Fast (store tr q.val x) (store tr (q.val+1) x) h := by
  have prev := good tr q.isLt.le le_rfl x
  have now := (stored tr q x).1
  rw [batch,only,List.map_cons,List.map_nil,keep clean] at now
  apply receipt prev.valid prev.ready (layout tr q.val x) _ now
  intro seen
  have mem := (bit tr q.isLt.le x h.name).mp seen
  have gain : Material.number h.name ∈ Material.gained tr q x := by
    rw [exact_keys tr put]
    exact List.mem_toFinset.mpr (List.mem_cons_self ..)
  obtain ⟨_,no⟩ := Finset.mem_sdiff.mp gain
  rw [tr.old] at no
  exact no (Finset.mem_image_of_mem _ (of_decide_eq_true mem))

theorem bare_ready (last : n ≤ Q) {h : Header (Fin M)} (clear : Bare h)
    (x : Fin M) (flag : Bool) :
    Ready (cache tr n x).cache (.real (Sig := Unit) h) ↔
      HotWire.scan (D1Paid.done (D1Paid.received (tr.base n).state x)) flag h.refs = true := by
  have only (j : ℕ) (mem : Sum.inr j ∈ h.refs) : False := by
    have hit : j ∈ h.refs.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    unfold Bare at clear
    simp [clear] at hit
  simp only [Ready,Packet.refs,List.forall_mem_map,HotWire.scan,List.all_eq_true]
  exact forall_congr' fun r ↦ forall_congr' fun mem ↦ by
    cases r with
    | inl name => exact bit tr last x name
    | inr j => exact (only j mem).elim

theorem matched (clean : Bare (Meta.causal tr b e)) (src : Home.Origin tr q.val i b r e)
    (x : Fin M) :
    ((store tr q.val x).dispatch (.real (Meta.causal tr b e))).success = true ↔
      Home.Ordinary tr q x i := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have old := good tr q.isLt.le le_rfl x
  have sent : pool tr q.val (.real (Meta.causal tr b e)) := by
    refine ⟨_,?_,keep clean⟩
    rw [← Meta.causal_stable tr pub src.before q.isLt.le]
    exact .main (D1Paid.issued_archive tr pub src.before q.isLt.le)
  have saved := Directory.Archive.dispatch_spec old.valid old.source (consistent tr q.isLt.le) sent
  rw [(Directory.Depot.dispatch_eq (layout tr q.val x) old.valid _).1.success,saved.ready]
  have result := (bare_ready tr q.isLt.le clean x _).trans
    (HotWire.named_scan tr pub src.before q.isLt.le x)
  rw [Home.Ordinary,tr.old,src.rank]
  exact result

theorem marked (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    ((store tr q.val x).register (.real (Meta.causal tr b e))).saved.ready =
      Stamp.mark tr q x (Stamp.fields tr b e).name := by
  have pub := Stage.Index.event_iff.mpr src.actual
  rw [Bool.eq_iff_iff,registered (good tr q.isLt.le le_rfl x).valid (layout tr _ x)]
  change Known (cache tr q.val x).cache (.inl (Meta.causal tr b e).name) ↔ _
  rw [Meta.author_count tr pub]
  exact bit tr q.isLt.le x _

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
