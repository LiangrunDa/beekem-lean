import Scratch.BeeKEMPPT.Research.matrix.RecordLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} {D N : ℕ}

structure Stages (σ : Type) where
  plan : ℕ × Word × Word × Word → σ × List ℕ
  run : ℕ × σ × Word × Word × Word × Word → Bool

structure Time (s : σ ↪ Word) (A : Stages σ) : Prop where
  plan : ComputableInPolyTime A.plan
    (encProd encUnary (encProd encBits (encProd encBits encBits))) (encProd s (encList encUnary))
  run : ComputableInPolyTime A.run
    (encProd encUnary (encProd s (encProd encBits (encProd encBits (encProd encBits encBits)))))
    encBool

def layer (D : ℕ) (choice : List ℕ) (i : ℕ) : ℕ :=
  let j := choice.getD i 0
  if j < D then j else 0

def selected (D N : ℕ) (choice : List ℕ) (cells : Word) : Word :=
  Fields.tab N (fun i => Fields.get (Fields.get cells (layer D choice i)) i)

def score (A : Stages σ) (z D N : ℕ) (ω : Word) (v : Word × Word × Word × Word) : Bool :=
  let record := v.2.2.1
  let front := Fields.left record
  let t := A.plan (z,ω,v.1,Fields.left front)
  A.run (z,t.1,Fields.right front,v.2.1,selected D N t.2 (Fields.right record),v.2.2.2)

def positions (D N : ℕ) (hd : 0 < N → 0 < D) (choice : List ℕ) (i : Fin N) : Fin D :=
  ⟨layer D choice i.val,by
    simp only [layer]
    split
    · assumption
    · exact hd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem positions_valid (hd : 0 < N → 0 < D) (v : Fin N → Fin D) :
    positions D N hd (List.ofFn (fun i => (v i).val)) = v := by
  funext i
  apply Fin.ext
  simp only [positions,layer]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact ite_eq_left (v i).isLt

def model (S : Setup R bits) (W : Wire R) (A : Stages σ) (z D N : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D) : Player (R z) D N (bits z) σ where
  plan q old :=
    let t := A.plan (z,ω,W.pk z q,Fields.arr (fun i => Fields.pairCode S W z (old i)))
    (t.1, positions D N hd t.2)
  run st f p ct y :=
    if A.run (z,st,Fields.publicCode W z f,W.pk z p,Fields.cipherCode W z ct,List.ofFn y)
    then 1 else 0

theorem selected_value (W : Wire R) (z : ℕ) (hd : 0 < N → 0 < D) (choice : List ℕ)
    (cells : Fin D → Fin N → (R z).CT) :
    selected D N choice (Fields.arr fun j => Fields.cipherCode W z (cells j)) =
    Fields.cipherCode W z (fun i => cells (positions D N hd choice i) i) := by
  unfold selected Fields.cipherCode
  apply Fields.tab_eq
  intro i
  let j := positions D N hd choice i
  have eq : layer D choice i.val = j.val := rfl
  rw [eq, Fields.get_arr, Fields.get_arr]

theorem score_write (S : Setup R bits) (W : Wire R) (A : Stages σ) (z : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D) (q p : (R z).PK) (r : Packet (R z) D N) (y : Bits (bits z)) :
    (if score A z D N ω (W.pk z q,W.pk z p,Record.Machine.write S W z r,List.ofFn y)
      then 1 else 0 : ℝ) =
      project (model S W A z D N ω hd) q p r y := by
  simp only [score, Record.Machine.write, Fields.left_pair, Fields.right_pair,
    selected_value W z hd, project, model]

section Time

variable {Y : Type} {e : Y ↪ Word} {z d n : Y → ℕ} {g : Y → List ℕ}
    {ω q p recd u : Y → Word} {s : σ ↪ Word} {A : Stages σ}

theorem selected_time (hd : ComputableInPolyTime d e encUnary)
    (hn : ComputableInPolyTime n e encUnary)
    (hg : ComputableInPolyTime g e (encList encUnary)) (hr : ComputableInPolyTime recd e encBits) :
    ComputableInPolyTime (fun a => selected (d a) (n a) (g a) (recd a)) e encBits := by
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have j := listGetDWithInput (hg.comp x) i 0
  have actual := (unary_lt' j (hd.comp x)).ite_decide j (.const 0)
  exact Fields.tab_time (f := fun a i => Fields.get (Fields.get (recd a) (layer (d a) (g a) i)) i)
    hn (Fields.get_time (Fields.get_time (hr.comp x) actual) i)

theorem score_time (ht : Time s A) (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits) (hq : ComputableInPolyTime q e encBits)
    (hp : ComputableInPolyTime p e encBits) (hr : ComputableInPolyTime recd e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime
      (fun a => score A (z a) (d a) (n a) (ω a) (q a,p a,recd a,u a)) e encBool := by
  have front := Fields.left_time hr
  have t := ht.plan.comp (hz.prod (hω.prod (hq.prod (Fields.left_time front))))
  have focus := Fields.right_time front
  have selected := selected_time hd hn t.snd' (Fields.right_time hr)
  exact ht.run.comp (hz.prod (t.fst'.prod (focus.prod (hp.prod (selected.prod hu)))))

end Time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection
