module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialWire

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem skipped (denied : (tr.idx q).plan (tr.cmd q) = .deny) (x : Fin M) :
    storeAt tr (q.val+1) x = storeAt tr q.val x := by
  rw [storeAt,(HotWire.refused tr denied).2.2,tr.old]
  rfl

def Outcome (q b : Fin Q) (x : Fin M) (i : ℕ) (e : Event (Fin M)) (out : Option (Result M)) :
    Prop :=
  let d := storeAt tr q.val x
  let h := Meta.causal tr b e
  let cost := (d.dispatch (.real h)).frames
  match out with
  | none => ¬ Home.Ordinary tr q x i
  | some y =>
    Home.Ordinary tr q x i ∧ y.flags = D1Paid.checks (tr.idx q).state x i ∧
      y.state = storeAt tr (q.val+1) x ∧ y.frames = cost ∧
      (tr.idx q).plan (tr.cmd q) = (if y.change.isSome then .receive x i else .deny) ∧
      Home.cache tr (q.val+1) = y.change.elim (Home.cache tr q.val) (fun c ↦
        Function.update (Home.cache tr q.val) x (Permit.write (Home.cache tr q.val x) c))

theorem exact_run (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n)
    (src : Home.Origin tr q.val i b r e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x)) :
    Outcome tr q b x i e (run tr q b e x) := by
  have all := direct tr (back tr line lt.le last) q.isLt.le
  by_cases full : Home.Ordinary tr q x i
  · have decision := (Stamp.receiver tr src cmd full (Stamp.mark_eq tr src x)).2.2
    rw [result tr all src full]
    refine ⟨full,rfl,?_,rfl,decision.1,decision.2⟩
    have how : (tr.idx q).plan (tr.cmd q) =
        (if (Material.ordinary tr q b e x).isSome then .receive x i else .deny) := decision.1
    split at how
    · have next := (stored tr line last lt x).1
      rw [one tr how full src] at next
      rw [ite_eq_left (by assumption)]
      exact (dispatched next).2
    rw [ite_eq_right (by assumption)]
    exact (skipped tr how x).symm
  have none : run tr q b e x = none := by
    cases h : run tr q b e x with
    | none => rfl
    | some y => exact (full ((selected tr all src x).mp (by rw [h]; rfl))).elim
  rw [none]
  exact full

end Proofs.BeeKEM.Variants.C1.ChainMaterial
