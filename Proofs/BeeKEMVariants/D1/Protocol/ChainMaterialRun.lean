module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialDepot

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

def AllReady (a : Book M) : Prop := ∀ k v, a.cell k = some v → v.ready = true

theorem released {a : Book M} (v : a.Valid) (ok : AllReady a) (p : Meta.Item M)
    (hit : (a.dispatch p).success = true) : AllReady (a.dispatch p).state := by
  let r := a.register p
  have reg : Directory.Archive.Registered a p r := Directory.Archive.register_spec v p
  change (r.state.release r.slot).success = true at hit
  change AllReady (r.state.release r.slot).state
  rw [Directory.Archive.release,reg.saved] at hit ⊢
  dsimp only at hit ⊢
  rw [ite_eq_left hit]
  intro k val h
  by_cases same : k = r.slot
  · simp only [same,Directory.Archive.write,Function.update_self] at h
    rw [← Option.some.inj h]
  simp only [Directory.Archive.write,Function.update_of_ne same,reg.old k same] at h
  exact ok k val h
theorem loaded {a a' : Book M} (v : a.Valid) (ok : AllReady a)
    (ps : List (Meta.Item M)) (hit : (a.applyAll ps).1 = some a') : AllReady a' := by
  induction ps generalizing a with
  | nil =>
    obtain rfl : a = a' := Option.some.inj hit
    exact ok
  | cons p ps ih =>
    simp only [Directory.Archive.applyAll] at hit
    split at hit
    · rename_i yes
      have saved := Directory.Archive.register_spec v p
      exact ih (Directory.Archive.release_spec saved.valid saved.saved).valid
        (released v ok p yes) hit
    contradiction

theorem fresh_register {a : Book M} (v : a.Valid) (ok : AllReady a) (p : Meta.Item M)
    (out : ¬Known a.cache p.id) : (a.register p).added = true := by
  apply (Directory.Archive.register_spec v p).first.mpr
  cases h : a.read p.id with
  | none => rfl
  | some w =>
    obtain ⟨k,_,mem⟩ := Option.bind_eq_some_iff.mp h
    exact (out ⟨w.packet.refs,by
      rw [Directory.Archive.cache,h,Option.bind_some,Directory.Archive.present]
      simp [ok k w mem]⟩).elim
def Fast (d after : Depot M) (h : Header (Fin M)) : Prop :=
  let p : Meta.Item M := .real h
  let reg := d.register p
  let ack := reg.state.release reg.slot
  reg.added = true ∧ reg.saved.packet = p ∧ reg.saved.ready = false ∧
    reg.state.cell reg.slot = some reg.saved ∧ reg.lines ≤ 4*(h.refs.length + 1) ∧
    reg.frames ≤ 50*Directory.wireBits p ∧
    ack.success = true ∧ ack.frames = h.refs.length+2 ∧ ack.state = after ∧
    (d.dispatch p).frames ≤ 50*Directory.wireBits p + h.refs.length + 3

theorem dispatched {d after : Depot M} {p : Meta.Item M}
    (yes : (d.applyAll [p]).1 = some after) :
    (d.dispatch p).success = true ∧ (d.dispatch p).state = after := by
  simp only [Directory.Depot.applyAll] at yes
  split at yes
  · exact ⟨by assumption,Option.some.inj yes⟩
  contradiction
theorem release_cost {a : Book M} {k : Directory.Handle} {v : Directory.Record M Unit}
    (ok : a.Valid) (saved : a.cell k = some v) (yes : (a.release k).success = true) :
    (a.release k).frames = v.packet.refs.length+2 := by
  simp only [Directory.Archive.release,saved,Directory.Archive.inspect_eq a (ok.links saved)] at yes ⊢
  rw [(check_cost ..).2 yes]

theorem receipt {a : Book M} {d after : Depot M} {h : Header (Fin M)}
    (v : a.Valid) (clean : AllReady a) (agree : Directory.Depot.Layout a d)
    (out : ¬ Known a.cache (.inl h.name)) (done : (d.applyAll [.real h]).1 = some after) :
    Fast d after h := by
  let p : Meta.Item M := .real h
  let reg := d.register p
  let ack := reg.state.release reg.slot
  have fresh := fresh_register v clean p out
  have ok := Directory.Archive.register_spec v p
  obtain ⟨step,stored,price,_,_⟩ := Directory.Depot.registered agree v p
  obtain ⟨yes,same⟩ := dispatched done
  change ack.success = true at yes
  have len : p.refs.length = h.refs.length := List.length_map ..
  have limit : reg.lines ≤ 4*(h.refs.length+1) := by
    simpa only [fresh,ite_true,len] using step.lines
  have read := Directory.Depot.release_eq step.layout ok.valid (ok.valid.live ok.saved)
  have count : ack.frames = h.refs.length + 2 := by
    change ((d.register p).state.release (d.register p).slot).success = true at yes
    rw [step.slot,read.success] at yes
    change ((d.register p).state.release (d.register p).slot).frames = _
    rw [step.slot,read.frames,release_cost ok.valid ok.saved yes,(ok.fresh fresh).1,len]
  refine ⟨step.added.trans fresh,?_,?_,stored,limit,price,yes,count,same,?_⟩
  · exact (congrArg Directory.Record.packet step.saved).trans (ok.fresh fresh).1
  · exact (congrArg Directory.Record.ready step.saved).trans (ok.fresh fresh).2
  change reg.frames + ack.frames + 1 ≤ 50 * Directory.wireBits p + h.refs.length + 3
  change reg.frames ≤ 50 * Directory.wireBits p at price
  omega
end Proofs.BeeKEM.Variants.C1.ChainMaterial
