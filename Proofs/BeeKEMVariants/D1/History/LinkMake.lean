module

public import Proofs.BeeKEMVariants.D1.History.Link
public import Proofs.BeeKEMVariants.D1.Machine.BatchBound

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Link
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic.Embedding

variable {Q M : ℕ} {A : Type} {e : A ↪ Word}

def make (M now : ℕ) (work amended plan : Word) : D1Batch.Info :=
  D1Batch.make M (active M work plan) (links M now work amended plan)

theorem make_eq (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    make M q.val (Flat.encode (c.work q u)) (D1Logic.Lookup.table (c.amend q u))
      (D1Port.decisionCode (c.plan u)) = D1Batch.info c q u :=
  D1Batch.make_eq (fun o ↦ active_eq c q u o.val) (links_eq c q u)

@[fun_prop] theorem make_time {m now : A → ℕ} {work amended plan : A → Word}
    (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime now e encUnary)
    (hw : ComputableInPolyTime work e encBits)
    (ht : ComputableInPolyTime amended e encBits)
    (hp : ComputableInPolyTime plan e encBits) :
    ComputableInPolyTime (fun x ↦ make (m x) (now x) (work x) (amended x) (plan x))
      e D1Batch.infoEncoding := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact D1Batch.make_time (active := fun x ↦ active (m x) (work x) (plan x))
    (links := fun x ↦ links (m x) (now x) (work x) (amended x) (plan x)) hm
    (active_time (hm.comp p) (hw.comp p) (hp.comp p) i)
    (fun r ↦ links_time (hm.comp p) (hn.comp p) (hw.comp p) (ht.comp p) (hp.comp p) i (.const r))

theorem make_size (M now : ℕ) (work amended plan : Word) :
    (make M now work amended plan).length = M+1 := by
  rw [make,D1Batch.make,List.length_map,List.length_range]

theorem edge_length {now o : ℕ} (before : now < Q) (inside : o ≤ M)
    (work amended plan : Word) :
    (Sensor.edgeEncoding (links M now work amended plan o false,
      links M now work amended plan o true)).length ≤ 3*(Q*(M+1))+10 := by
  have l := output_length before inside work amended plan false
  have r := output_length before inside work amended plan true
  simp only [Sensor.edgeEncoding,length_encProd]
  omega

theorem make_length {now : ℕ} (before : now < Q) (M : ℕ) (work amended plan : Word) :
    (D1Batch.infoEncoding (make M now work amended plan)).length ≤ D1Batch.infoBound Q M := by
  rw [D1Batch.infoBound,show 6*(Q*(M+1))+27 = 2*(3*(Q*(M+1))+13)+1 by omega]
  refine (length_encList_le D1Batch.slotEncoding _ (b := 3*(Q*(M+1))+13) ?_).trans ?_
  · intro v hv
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    have h := edge_length before (Nat.le_of_lt_succ (List.mem_range.mp ho)) work amended plan
    simp only [D1Batch.slotEncoding,length_encProd,encBool_apply,List.length_cons,List.length_nil]
    omega
  rw [make_size]

end BeeKEMVariants.Dynamic.D1Link
end
