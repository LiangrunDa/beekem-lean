module

public import Proofs.BeeKEM.Security.CommonCostPrefixCalculate
public import Proofs.BeeKEM.Security.CommonPrefixStep
public import Proofs.BeeKEM.Security.SelectCostStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick scanBound scan_poly)
open Cost.Exposed (size)
open Cost.Path (gather gather_value gather_steps)
open Cost.Repeat (retained_length)
open Select.Meter (release release_value release_steps approved approved_value approved_steps
  scan_poly_bound)

variable {P : Suite} {m q h : Nat} (a : Stock P m q h)

def wallet : Tick (Book P) :=
  let ids := gather fun i : Index m q h ↦ ⟨(code m q h).symm i,4⟩
  let pairs := Cost.collect (fun x ↦ ⟨a.pair? x,9⟩) ids.value
  ⟨pairs.value,ids.steps+pairs.steps+2⟩

theorem wallet_value : (wallet a).value = a.wallet := by
  simp only [wallet,gather_value,Cost.collect_value,Stock.wallet]

theorem wallet_length : (wallet a).value.length ≤ count m q h := by
  rw [wallet_value,Stock.wallet]
  exact (List.length_filterMap_le _ _).trans List.length_ofFn.le

def walletCost (N : Nat) := N*7+1+scanBound N 9+2

theorem wallet_steps : (wallet a).steps ≤ walletCost (count m q h) := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (gather_steps (p := 4) (fun _ ↦ le_rfl))
  exact Cost.collect_steps (by rw [gather_value,List.length_ofFn]) (fun _ _ ↦ le_rfl)

theorem wallet_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ walletCost (N z)) :=
  (((pn.mul (PolyBound.const 7)).add (PolyBound.const 1)).add
    (scan_poly pn (PolyBound.const 9))).add (PolyBound.const 2)

variable (hh : 0 < h) (fill : P.SK) (k : Nat)
    (s : Public.State (User m) P) (req : Request (User m))

def step : Tick (Public.Frame (User m) P × Bool) :=
  match req, s.1 with
  | .compromise u, _ =>
    let bk := wallet a
    let ps := (a.processor hh fill).retained s.1 k u
    let held := release fill bk.value ps
    let guard := approved bk.value ps
    let snap := Later.Meter.report s.1 u held.value
    let ans : Public.Frame (User m) P :=
      ⟨s, .inl (.snapshot snap), 0, s.1.elim ∅ fun g ↦ g.inbox u, false⟩
    ⟨(ans,guard.value),bk.steps + held.steps + guard.steps + 14⟩
  | .update u, some g =>
    let tree := g.tree u
    let key := info u tree
    if key.value.1.isSome then
      let path := patch a hh g.rank u tree
      let next := g.issue u (.update u path.value (tree.direct u))
      ⟨(⟨(next.state,s.2),.inl next.reply,next.op,next.seen,false⟩,a.present g.rank),
        key.steps + path.steps + 20⟩
    else ⟨(⟨(some g,s.2),.inl .denied,0,∅,false⟩,true),key.steps + 7⟩
  | _, _ => ⟨((a.processor hh fill).plain k s req,true),9⟩

theorem step_value : (step a hh fill k s req).value =
    ((a.processor hh fill).plain k s req,a.ready hh fill k s.1 req) := by
  cases req with
  | compromise =>
    simp only [step, wallet_value,release_value,approved_value]
    rfl
  | update u =>
    rcases s with ⟨_ | g, used⟩
    · rfl
    simp only [step,info_value,patch_value a hh fill,Public.Inputs.plain,Public.Inputs.process,
      Stock.ready]
    cases (((g.tree u).key u).isSome) <;> rfl
  | _ => rfl

def keyCost (q : Nat) := 2*(q+2)*11

theorem key_steps (g : Public.Group (User m) P) (u : User m) (room : g.seen.card ≤ q+1) :
    (info u (g.tree u)).steps ≤ keyCost q := by
  have fit := Wide.Meter.fits room u
  exact (Nat.le_add_right _ 6).trans
    ((info_steps u fit.perfect).trans (Nat.mul_le_mul_right 11 (leaves fit)))

def stepCost (q N : Nat) :=
  walletCost N + Select.Meter.scan q N + Select.Meter.scan q N +
    keyCost q + updateCost q N + 30

theorem step_steps (room : size s.1 ≤ q+1) :
    (step a hh fill k s req).steps ≤ stepCost q (count m q h) := by
  unfold step
  split
  · rename_i u
    have len := (retained_length (a.processor hh fill) s.1 k u).trans (Nat.succ_le_succ room)
    exact (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (wallet_steps a) (release_steps fill _ (wallet_length a) len))
      (approved_steps _ (wallet_length a) len)) 14).trans (by unfold stepCost; omega)
  · rename_i u g eq
    rw [eq] at room
    have cost := key_steps g u room
    dsimp only
    split
    · have x := patch_steps a hh g.rank u (Wide.Meter.fits room u)
      exact (Nat.add_le_add_right (Nat.add_le_add cost x) 20).trans (by unfold stepCost; omega)
    · exact (Nat.add_le_add_right cost 7).trans (by unfold stepCost; omega)
  · change 9 ≤ _
    unfold stepCost
    omega

theorem key_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ keyCost (q z)) :=
  ((PolyBound.const 2).mul (pq.add (PolyBound.const 2))).mul (PolyBound.const 11)

theorem step_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ stepCost (q z) (N z)) :=
  let fee := scan_poly_bound pq pn
  ((((wallet_poly pn).add fee).add fee).add (key_poly pq)).add (update_poly pq pn) |>.add
    (PolyBound.const 30)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
