module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialRoute

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem posted (line : Chain tr n) (last : n ≤ Q) (lt : b.val < n)
    (pub : tr.Posted b e) : Charge tr b e.author (Meta.causal tr b e) :=
  charge tr line last lt ((HotWire.bounds tr pub).2 (serial tr line lt last e))
    (sent tr pub) (Material.published tr pub)

theorem arrived (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) (full : Home.Ordinary tr q x i)
    (src : Home.Origin tr q.val i b r e) : Charge tr q x (Meta.causal tr b e) := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  exact charge tr line last lt ((HotWire.bounds tr pub).2
    (serial tr line (src.before.trans lt) last e)) (one tr hit full src)
    (Material.put_one tr hit src full)

theorem success (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) (full : Home.Ordinary tr q x i) :
    ∃ b u e c, Home.Origin tr q.val i b u e ∧
      Stamp.Receiver tr q x i (Stamp.fields tr b e) false ∧
      Charge tr q x (Meta.causal tr b e) ∧
      run tr q b e x = some ⟨storeAt tr (q.val+1) x, ⟨true,true⟩, some c,
        ((storeAt tr q.val x).dispatch (.real (Meta.causal tr b e))).frames⟩ ∧
      Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
        (Permit.write (Home.cache tr q.val x) c) := by
  obtain ⟨b,u,e,src,_,recv,c,route,change⟩ := Stamp.accepted tr hit full
  have single := one tr hit full src
  refine ⟨b,u,e,c,src,recv,arrived tr line last lt hit full src,?_,change⟩
  have all := direct tr (back tr line lt.le last) q.isLt.le
  obtain ⟨_,_,_,_,_,_,out⟩ := Home.receive_source tr hit
  have move : Material.ordinary tr q b e x = some c := by
    dsimp only [Material.ordinary]
    rw [Stamp.mark_eq tr src x,decide_eq_false out]
    exact route
  have now := (stored tr line last lt x).1
  rw [single] at now
  rw [result tr all src full]
  rw [move,paid tr full,(dispatched now).2]
  rfl

end Proofs.BeeKEM.Variants.C1.ChainMaterial
