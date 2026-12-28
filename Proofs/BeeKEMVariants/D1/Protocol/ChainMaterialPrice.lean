module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialQuiet
public import Proofs.BeeKEMVariants.D1.Index.DirectoryWire

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

def digits (M t : ℕ) := D1Wire.Meta.width (max (t+2) (M+2))

theorem mass {ns : List ℕ} {u : ℕ} (ok : Meta.Fits u ns) :
    Directory.Wire.mass ns ≤ ns.length * Meta.width u := by
  have h := List.sum_le_length_nsmul (ns.map Meta.width) (Meta.width u) (by
    intro k hk
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hk
    exact Meta.width_mono (ok i mem))
  simpa only [Directory.Wire.mass,List.length_map,smul_eq_mul] using h

theorem address_bits (pub : tr.Posted b e) (single : ¬forked tr b e) :
    Directory.wireBits (.real (Sig := Unit) (Meta.causal tr b e)) ≤ 6 * digits M b.val := by
  have few : (Meta.causal tr b e).refs.length ≤ 1 := (HotWire.bounds tr pub).2 single
  have count : ((Meta.heads tr.anchor).put (Meta.causal tr b e)).length ≤ 6 := by
    have := Meta.heads_bound tr.anchor (Meta.causal tr b e)
    omega
  have ok := Meta.causal_fits tr pub (le_max_left (b.val+2) (M+2)) (le_max_right ..)
  exact (Directory.Wire.id_bound tr.anchor (Meta.causal tr b e)).trans
    ((mass ok).trans (Nat.mul_le_mul_right _ count))

theorem ticks (pub : tr.Posted b e) (single : ¬forked tr b e)
    (job : Charge tr q x (Meta.causal tr b e)) :
    let p : Meta.Item M := .real (Meta.causal tr b e)
    let d := storeAt tr q.val x
    (d.dispatch p).frames ≤ 300 * digits M b.val + 4 := by
  exact job.steps.2.2.trans (by have := address_bits tr pub single; omega)

end Proofs.BeeKEM.Variants.C1.ChainMaterial
