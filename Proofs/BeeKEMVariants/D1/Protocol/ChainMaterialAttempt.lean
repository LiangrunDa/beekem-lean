module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialConfirm

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

def run (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) :=
  let f := Stamp.fields tr b e
  attempt (store tr q.val x) x f.name (Meta.causal tr b e) f
    (Home.cache tr q.val x).tally.size ((Stamp.visits x f).map (Home.rows tr q x))

theorem selected (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    (run tr q b e x).isSome = true ↔
      Bare (Meta.causal tr b e) ∧ Home.Ordinary tr q x i := by
  by_cases clean : Bare (Meta.causal tr b e)
  · rw [and_iff_right clean,← matched tr clean src x]
    unfold Bare at clean
    simp only [run,attempt,clean,and_self,ite_true,Directory.Depot.dispatch]
    split <;> simp [*]
  unfold Bare at clean
  simp only [run,attempt,Bare,clean,false_and,ite_false,Option.isSome_none,Bool.false_eq_true]

theorem result (clean : Bare (Meta.causal tr b e)) (src : Home.Origin tr q.val i b r e)
    (full : Home.Ordinary tr q x i) :
    let h := Meta.causal tr b e
    let d := store tr q.val x
    let change := Material.ordinary tr q b e x
    run tr q b e x = some ⟨if change.isSome then (d.dispatch (.real h)).state else d,
      D1Paid.checks (tr.idx q).state x i,change,(d.dispatch (.real h)).frames⟩ := by
  have ready := (matched tr clean src x).mpr full
  unfold Bare at clean
  simp only [Directory.Depot.dispatch] at ready
  simp only [run,attempt,clean,and_self,ite_true,ready,marked tr src x,paid tr full]
  rfl

def Outcome (q b : Fin Q) (x : Fin M) (i : ℕ) (e : Event (Fin M)) (out : Option (Result M)) :
    Prop :=
  let d := store tr q.val x
  let h := Meta.causal tr b e
  let cost := (d.dispatch (.real h)).frames
  match out with
  | none => ¬ (Bare h ∧ Home.Ordinary tr q x i)
  | some y =>
    Bare h ∧ Home.Ordinary tr q x i ∧ y.flags = D1Paid.checks (tr.idx q).state x i ∧
      y.state = store tr (q.val+1) x ∧ y.frames = cost ∧
      (tr.idx q).plan (tr.cmd q) = (if y.change.isSome then .receive x i else .deny) ∧
      Home.cache tr (q.val+1) = y.change.elim (Home.cache tr q.val) (fun c ↦
        Function.update (Home.cache tr q.val) x (Permit.write (Home.cache tr q.val x) c))

theorem exact_run (src : Home.Origin tr q.val i b r e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x)) :
    Outcome tr q b x i e (run tr q b e x) := by
  by_cases take : Bare (Meta.causal tr b e) ∧ Home.Ordinary tr q x i
  · obtain ⟨clean,full⟩ := take
    have decision := (Stamp.receiver tr src cmd full (Stamp.mark_eq tr src x)).2.2
    rw [result tr clean src full]
    refine ⟨clean,full,rfl,?_,rfl,decision.1,decision.2⟩
    have how : (tr.idx q).plan (tr.cmd q) =
        (if (Material.ordinary tr q b e x).isSome then .receive x i else .deny) := decision.1
    split at how
    · have next := (stored tr q x).1
      rw [batch,one tr how full src,List.map_cons,List.map_nil,keep clean] at next
      rw [ite_eq_left (by assumption)]
      exact (dispatched next).2
    rw [ite_eq_right (by assumption)]
    exact (skipped tr how x).symm
  have none : run tr q b e x = none := by
    cases h : run tr q b e x with
    | none => rfl
    | some y => exact (take ((selected tr src x).mp (by rw [h]; rfl))).elim
  rw [none]
  exact take

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
