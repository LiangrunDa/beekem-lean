module

public import Proofs.BeeKEMVariants.D1.Paths.AccessFee

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

theorem resetting {n steps r : ℕ} {fork : Prop}
    (width : r = n) (work : steps ≤ 2+12*n) (empty : ¬fork → n = 1) :
    HeaderFee (1+r+steps) n fork := by
  constructor
  · intro single
    have one := empty single
    omega
  intro
  omega

theorem editing {n steps r : ℕ} {fork : Prop} {c : Change}
    (width : D1Path.nextSize r c = n) (work : steps ≤ 5+4*Nat.clog 2 (r+1))
    (single : ¬fork) : HeaderFee (2+(1+steps)) n fork := by
  have near : r+1 ≤ n+2 := by
    cases c <;> simp only [D1Path.nextSize] at width <;> omega
  have height := Nat.clog_mono_right 2 near
  exact ⟨fun _ ↦ by omega,fun h ↦ False.elim (single h)⟩

theorem reset_length (pub : tr.Posted q a) (off : (Address.args tr q a).source = none) :
    (Address.list e (Address.args tr q a).births).length = (tr.frame q).n := by
  have good : (Address.args tr q a).good (tr.idx q).state.hist a
      (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
  rw [D1Reset.Input.good,off] at good
  obtain ⟨no,births,_⟩ := good
  unfold Trace.Posted at pub
  rw [Address.list,List.length_map,births,Trace.frame,Stage.Index.work,pub]
  dsimp only
  rw [Stage.publish,(D1Reset.no_source _ _ _).mpr no]
  rfl

theorem Origin.build (ok : Origin tr n i q) (stored : Stored tr e n x ids s)
    (unique : Address.Distinct e (insert i ids)) (zero : (e 0).val = 0)
    (past : (tr.base n).state.hist.dag.past i ⊆ ids) :
    HeaderFee (s.prepare x (D1Access.item tr e n i)) ((tr.base n).book i).n
      (D1Wire.forked tr q ((tr.base n).state.hist.event i)) := by
  let a := (tr.base n).state.hist.event i
  have good : (Address.args tr q a).good (tr.idx q).state.hist a
      (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
  unfold a at good
  rw [ok.version,ok.item,Site.prepare,Packet.reads,instruction]
  dsimp only
  cases src : (Address.args tr q ((tr.base n).state.hist.event i)).source with
  | none =>
    rw [D1Reset.Input.good,src] at good
    obtain ⟨empty,_,_⟩ := good
    obtain ⟨_,_,work⟩ := Address.actual_rebuild tr x ok.pub src zero (s.reader (e i) a)
      (ok.reader stored unique past src)
    rw [ok.rank] at work
    exact resetting (reset_length ok.pub src) work
      (fun single ↦ (D1Wire.initial_dirty tr ok.pub (empty.resolve_right single)).1)
  | some j =>
    rw [D1Reset.Input.good,src] at good
    obtain ⟨seen,eq⟩ := good
    have earlier : j ∈ ids := by
      apply past
      rw [ok.past,eq]
      exact Finset.mem_insert_self ..
    obtain ⟨cell,found,_,prev,size,_⟩ := stored.localAt _ earlier
    rw [ok.earlier_header x seen] at prev size
    obtain ⟨_,_,work,width⟩ := Address.actual_hot tr x ok.pub src rfl prev size
    rw [ok.rank] at work
    dsimp only
    rw [found]
    exact editing width work (Address.single tr src)

end BeeKEMVariants.Dynamic.D1Access
