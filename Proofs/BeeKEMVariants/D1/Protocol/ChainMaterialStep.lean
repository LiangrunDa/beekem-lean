module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialRun

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem previous (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) (x : Fin M) :
    AllReady (held tr q.val x) :=
  loaded (Directory.Archive.valid_empty M Unit) (fun _ _ h ↦ by contradiction) _
    (built tr (direct tr (back tr line lt.le last) q.isLt.le) q.isLt.le
      ((tr.base q.val).state.hist.sub x) ((tr.base q.val).state.hist.localClosed x))

theorem outside (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) {h : Header (Fin M)}
    (one : incoming tr q x = [.real h]) :
    ¬Known (held tr q.val x).cache (.inl h.name) := by
  have mem : Packet.real h ∈ incoming tr q x := by rw [one]; exact List.mem_cons_self ..
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
  rw [Finset.mem_sort] at hi
  obtain ⟨new,out⟩ := Finset.mem_sdiff.mp hi
  have prev := prior tr (direct tr line last) last lt.le x
  have src := (Home.progress tr (show q.val+1 ≤ n from lt) last).hist.seen
    ((tr.base (q.val+1)).state.hist.sub x new)
  have name := (issued tr last src).2
  rw [eq] at name
  intro old
  obtain ⟨j,hj,same⟩ := (prev.known _).mp old
  have seen := (Home.progress tr lt.le last).hist.seen ((tr.base q.val).state.hist.sub x hj)
  have clash := address_injective (tr.sound n last).valid src seen
    (Sum.inl.inj (name.symm.trans same))
  exact out (clash.symm ▸ hj)
theorem step (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) {h : Header (Fin M)}
    (one : incoming tr q x = [.real h]) :
    Fast (storeAt tr q.val x) (storeAt tr (q.val+1) x) h := by
  have prev := prior tr (direct tr line last) last lt.le x
  have now := (stored tr line last lt x).1
  rw [one] at now
  exact receipt prev.valid (previous tr line last lt x) (layout tr q.val x)
    (outside tr line last lt one) now

theorem simple (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) {h : Header (Fin M)}
    (one : incoming tr q x = [.real h]) (few : h.refs.length ≤ 1) :
    let d := storeAt tr q.val x
    let reg := d.register (.real h)
    let ack := reg.state.release reg.slot
    reg.lines ≤ 8 ∧ ack.frames ≤ 3 ∧
    (d.dispatch (.real h)).frames ≤ 50 * Directory.wireBits (.real (Sig := Unit) h) + 4 := by
  obtain ⟨_,_,_,_,lines,_,_,price,_,cost⟩ := step tr line last lt one
  dsimp only
  omega
end Proofs.BeeKEM.Variants.C1.ChainMaterial
