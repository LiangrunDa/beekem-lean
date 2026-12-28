module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsRun
public import Proofs.BeeKEM.Security.PhaseTrafficFrontierCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open List
open Cost (Tick ViewBound)
open IdealSecret SingleChallenge Wide Wide.Select

variable {m q d k n : Nat} {g : DAG} {qs : List (Query (User m))}
    {t : Transcript (User m)}

open Phase.Traffic.Frontier.Work (replay_steps replay_value)
open Wide.Select.Common.Pack.Syntax (dag)

def decode (qs : List (Query (User m))) : Tick (Transcript (User m)) :=
  let start := Phase.Traffic.Frontier.Work.replay none qs
  ⟨⟨dag start.value,qs,false,false⟩,start.steps+5⟩

theorem decode_value (qs : List (Query (User m))) :
    (decode qs).value = entry qs := by
  simp only [decode,replay_value]
  rfl

def ask (k : Nat) (qs : List (Query (User m))) (h : Nat) : Tick Bool :=
  let part := qs.take h
  let t := decode part
  let now := Cost.check t.value.dag k part
  ⟨now.value,6*part.length+t.steps+now.steps+9⟩

theorem ask_iff (k : Nat) (qs : List (Query (User m))) (h : Nat) :
    (ask k qs h).value = true ↔ BeePred (replay (qs.take h)) k (qs.take h) := by
  simp only [ask,decode_value,Cost.check_iff,entry]

def lastIndex (k : Nat) (qs : List (Query (User m))) : Nat → Tick Nat
  | 0 => ⟨0,1⟩
  | h+1 =>
    let now := ask k qs (h+1)
    if now.value then ⟨h+1,now.steps+4⟩ else
      let prev := lastIndex k qs h
      ⟨prev.value,now.steps+4+prev.steps⟩

theorem last_spec (k : Nat) (qs : List (Query (User m))) (h : Nat) :
    let i := (lastIndex k qs h).value
    i ≤ h ∧ BeePred (replay (qs.take i)) k (qs.take i) ∧
      ∀ j, j ≤ h → BeePred (replay (qs.take j)) k (qs.take j) → j ≤ i := by
  induction h with
  | zero =>
    refine ⟨le_rfl,?_,fun _ l _ ↦ l⟩
    simp only [lastIndex,List.take_zero]
    exact fun _ _ _ hit ↦ (List.not_mem_nil hit).elim
  | succ h ih =>
    simp only [lastIndex]
    split
    · rename_i yes
      exact ⟨le_rfl,(ask_iff ..).mp yes,fun _ l _ ↦ l⟩
    rename_i no
    refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,?_⟩
    intro j le safe
    apply ih.2.2 j _ safe
    by_contra! gt
    obtain rfl : j = h+1 := by omega
    exact no ((ask_iff ..).mpr safe)

def latest (k : Nat) (qs : List (Query (User m))) :=
  qs.take (lastIndex k qs qs.length).value

def margin (k : Nat) (qs : List (Query (User m))) :=
  qs.take ((latest k qs).length+1)

theorem latest_pre (k : Nat) (qs : List (Query (User m))) : latest k qs <+: qs :=
  take_prefix ..

theorem latest_safe (k : Nat) (qs : List (Query (User m))) :
    BeePred (replay (latest k qs)) k (latest k qs) :=
  (last_spec k qs _).2.1

theorem latest_top {front : List (Query (User m))} (sub : front <+: qs)
    (safe : BeePred (replay front) k front) : front <+: latest k qs := by
  apply prefix_take_iff.mpr
  refine ⟨sub,(last_spec k qs qs.length).2.2 front.length sub.length_le ?_⟩
  rwa [← prefix_iff_eq_take.mp sub]

theorem latest_eq (safe : BeePred (replay qs) k qs) : latest k qs = qs :=
  (latest_pre k qs).eq_of_length_le (latest_top (prefix_refl _) safe).length_le

theorem margin_pre (k : Nat) (qs : List (Query (User m))) : margin k qs <+: qs :=
  take_prefix ..

theorem margin_iff {front : List (Query (User m))} {r : Query (User m)} :
    (front ++ [r]) <+: margin k qs ↔ (front ++ [r]) <+: qs ∧ front <+: latest k qs := by
  simp only [margin,prefix_take_iff,List.length_append,List.length_singleton,Nat.succ_le_succ_iff]
  exact ⟨fun h ↦ ⟨h.1,prefix_of_prefix_length_le ((prefix_append _ [r]).trans h.1)
    (latest_pre _ _) h.2⟩,fun h ↦ ⟨h.1,h.2.length_le⟩⟩

theorem margin_eq (safe : BeePred (replay qs) k qs) : margin k qs = qs := by
  rw [margin,latest_eq safe,take_of_length_le (Nat.le_succ _)]

def askPrice (Q : Nat) :=
  6 * Q + (15 * Q + 1 + 5) + Cost.checkBound Q Q + 9

theorem ask_steps (k h : Nat) (len : qs.length ≤ q) (views : ViewBound qs q) :
    (ask k qs h).steps ≤ askPrice q := by
  have pr := take_prefix h qs
  have le := pr.length_le.trans len
  have paid : (Cost.check (decode (qs.take h)).value.dag k (qs.take h)).steps ≤ Cost.checkBound q q :=
    Cost.check_steps le (fun x s mem ↦ views x s (pr.subset mem))
  have graph : (decode (qs.take h)).steps ≤ 15*q+1+5 := by
    simp only [decode,replay_steps]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) _
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ le) graph) paid) _

theorem index_steps (k h : Nat) (len : qs.length ≤ q) (views : ViewBound qs q) :
    (lastIndex k qs h).steps ≤ h * (askPrice q + 4) + 1 := by
  induction h with
  | zero => simp only [lastIndex,Nat.zero_mul,Nat.zero_add,le_refl]
  | succ h ih =>
    have ok := ask_steps k (h+1) len views
    simp only [lastIndex,Nat.succ_mul]
    split <;> dsimp only <;> omega

def cut (k e : Nat) (qs : List (Query (User m))) : Tick (List (Query (User m))) :=
  let last := lastIndex k qs qs.length
  ⟨qs.take (last.value+e),last.steps+8*qs.length+6⟩

theorem cut_latest (k : Nat) (qs : List (Query (User m))) :
    (cut k 0 qs).value = latest k qs := rfl

theorem cut_margin (k : Nat) (qs : List (Query (User m))) :
    (cut k 1 qs).value = margin k qs := by
  rw [margin,latest,List.length_take,min_eq_left (last_spec k qs qs.length).1]
  rfl

def cutPrice (Q : Nat) := Q * (askPrice Q + 4) + 1 + 8 * Q + 6

theorem cut_steps (k e : Nat) (len : qs.length ≤ q) (views : ViewBound qs q) :
    (cut k e qs).steps ≤ cutPrice q :=
  Nat.add_le_add_right (Nat.add_le_add
    ((index_steps k _ len views).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _))
    (Nat.mul_le_mul_left _ len)) _

theorem cut_poly {Q : Nat → Nat} (pq : PolyBound Q) :
    PolyBound (fun z ↦ cutPrice (Q z)) :=
  let graph := (((PolyBound.const 15).mul pq).add (PolyBound.const 1)).add (PolyBound.const 5)
  let per := ((((PolyBound.const 6).mul pq).add graph).add (Cost.check_poly pq pq)).add
    (PolyBound.const 9)
  (((pq.mul (per.add (PolyBound.const 4))).add (PolyBound.const 1)).add
    ((PolyBound.const 8).mul pq)).add (PolyBound.const 6)

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
