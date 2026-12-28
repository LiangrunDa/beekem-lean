module

public import Proofs.BeeKEM.Security.PhaseTrafficLongFamily
public import Proofs.BeeKEM.Security.PhaseTrafficFrontierIndex
public import Proofs.BeeKEM.Security.PhaseLearningColorCostThin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

namespace Sparse

open Learning.BatchFit.Prune
open Pack.Labeling
open Learning.Joint.Meter.Color
open Cost (Tick ViewBound)
open Frontier (users)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

variable {r : Nat}

abbrev Index (m q : Nat) := Fin ((m+1)*(q+3))

def flag (q : Nat) (qs : List (Query (User m))) (j : Index m q) :=
  let z := finProdFinEquiv.symm j
  decide (0 < (snapshot q qs z.1).val ∧ snapshot q qs z.1 = z.2)

theorem flag_iff {j : Index m q} :
    flag q qs j = true ↔ 0 < (snapshot q qs (finProdFinEquiv.symm j).1).val ∧
      snapshot q qs (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2 :=
  decide_eq_true_iff

theorem positive :
    0 < (snapshot q qs x).val ↔ x ∈ users qs := by
  rw [Nat.pos_iff_ne_zero,Ne,snapshot_zero]
  simp [users,Scan.mem_leaks]

theorem count :
    (Thin.ids (flag q qs)).length = (users qs).card := by
  let f := fun i : Index m q ↦ (finProdFinEquiv.symm i).1
  let A := (Thin.ids (flag q qs)).toFinset
  have nd : (Thin.ids (flag q qs)).Nodup := (List.nodup_finRange _).filter _
  have mem (i : Index m q) : i ∈ A ↔
      f i ∈ users qs ∧ snapshot q qs (f i) = (finProdFinEquiv.symm i).2 := by
    simp only [A,List.mem_toFinset,Thin.mem_ids,flag_iff,positive,f]
  have inj : Set.InjOn f A := by
    intro i hi j hj eq
    apply finProdFinEquiv.symm.injective
    exact Prod.ext eq (((mem i).mp hi).2.symm.trans
      ((congrArg (snapshot q qs) eq).trans ((mem j).mp hj).2))
  have image : A.image f = users qs := by
    ext u
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ((mem i).mp hi).1
    intro hu
    refine Finset.mem_image.mpr ⟨finProdFinEquiv (u,snapshot q qs u),?_⟩
    simp only [mem,f,Equiv.symm_apply_apply,hu,and_self]
  rw [← List.toFinset_card_of_nodup nd,← Finset.card_image_of_injOn inj,image]

theorem flag_eq {ys : List (Query (User m))}
    (same : flag q qs = flag q ys) : snapshot q qs = snapshot q ys := by
  funext u
  have eq (v : Fin (q+3)) : (0 < (snapshot q qs u).val ∧ snapshot q qs u = v) ↔
      (0 < (snapshot q ys u).val ∧ snapshot q ys u = v) := by
    have yes := congrFun same (finProdFinEquiv (u,v))
    rw [Bool.eq_iff_iff,flag_iff,flag_iff,Equiv.symm_apply_apply] at yes
    exact yes
  rcases Nat.eq_zero_or_pos (snapshot q qs u).val with left | left
  · rcases Nat.eq_zero_or_pos (snapshot q ys u).val with right | right
    · exact Fin.ext (left.trans right.symm)
    · exact ((eq _).mpr ⟨right,rfl⟩).2
  exact ((eq _).mp ⟨left,rfl⟩).2.symm

def size (m q r : Nat) := ((m+1)*(q+3)+1)^r

def number (q r : Nat) (t : Transcript (User m)) : Fin (size m q r) :=
  Thin.write r (Thin.ids (flag q t.log))

theorem equal {v : Transcript (User m)} (few : (users t.log).card ≤ r)
    (other : (users v.log).card ≤ r) (same : number q r t = number q r v) :
    snapshot q t.log = snapshot q v.log := by
  have a := Thin.recover (bits := flag q t.log) ((count (q := q)).trans_le few)
  have b := Thin.recover (bits := flag q v.log) ((count (q := q)).trans_le other)
  exact flag_eq (a.symm.trans ((congrArg Thin.test same).trans b))

def step (q : Nat) (qs : List (Query (User m))) (j : Index m q) : Tick Bool :=
  let z := finProdFinEquiv.symm j
  let key := digit q qs z.1
  ⟨decide (0 < key.value.val ∧ key.value = z.2),key.steps + 11⟩

theorem step_value {j : Index m q} : (step q qs j).value = flag q qs j := by
  simp only [step,digit,scan_value,flag,snapshot]
  rfl

def fare (q : Nat) := (q+1)*(4*(q+1)+8)+1+4+11

theorem step_steps (j : Index m q) (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (step q qs j).steps ≤ fare q :=
  Nat.add_le_add_right (Nat.add_le_add_right
    ((scan_steps (x := (finProdFinEquiv.symm j).1) views).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)) 4) 11

def rule (m q r : Nat) : Shard.Rule m q (size m q r) (m+2) :=
  ⟨Nat.pow_pos (Nat.succ_pos _),Feature.author m q,number q r⟩

def code (m q r : Nat) : Shard.Meter.Program (rule m q r) :=
  ⟨Feature.authorProgram m q,fun t ↦ ID.run r (step q t.log),
    by intro t; simp only [ID.run_value,step_value,rule,number]; rfl⟩

def price (m q r : Nat) := ID.cost ((m+1)*(q+3)) (fare q) r

theorem price_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ price (m z) (q z) r) :=
  let u := pm.add (PolyBound.const 1)
  let v := pq.add (PolyBound.const 1)
  let c := v.mul (((PolyBound.const 4).mul v).add (PolyBound.const 8))
  ID.poly (u.mul (pq.add (PolyBound.const 3)))
    (((c.add (PolyBound.const 1)).add (PolyBound.const 4)).add (PolyBound.const 11))
    (PolyBound.const r)

theorem size_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ size (m z) (q z) r) :=
  Thin.poly ((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 3))) r

theorem buckets {pool : Set (Learning.HeldOut.Trace m)}
    (ok : ∀ t ∈ pool, Timeline t.dag t.log ∧ Serial 1 t.log ∧ Clear q t ∧
      (users t.log).card ≤ r) :
    Shard.Buckets (rule m q r) k 2 pool := by
  intro c
  by_cases used : ∃ y ∈ pool, number q r y = c
  · obtain ⟨y,mem,rfl⟩ := used
    refine ⟨mark (snapshot q y.log),?_⟩
    rintro v ⟨inside,same⟩
    obtain ⟨time,seq,clear,small⟩ := ok _ inside
    rw [← equal small (ok y mem).2.2.2 same]
    exact ⟨0,clear.between time seq k⟩
  refine ⟨mark (fun _ ↦ 0),?_⟩
  rintro v ⟨inside,same⟩
  exact (used ⟨v,inside,same⟩).elim

end Sparse

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
