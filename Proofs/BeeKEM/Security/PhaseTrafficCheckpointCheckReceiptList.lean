module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckReceipt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Receipt

open Live.Wave
open Pack.Syntax (state)

variable {U Ω T : Type} {P : Suite} {n : Nat}

variable {rs : List (Request U)} {ys : List (Response U P n)} {b : Bool}

theorem Walk.performed {front : List (Request U)} {tail : Tail U P n}
    {hist : List (Response U P n)} (ok : Walk (perform tail front hist) rs ys b) :
    ∃ seen rest more, rs = front ++ rest ∧ ys = seen ++ more ∧ seen.length = front.length ∧
      Walk (tail (hist ++ seen)) rest more b := by
  induction front generalizing rs ys hist with
  | nil => exact ⟨[],rs,ys,rfl,rfl,rfl,by simpa [perform] using ok⟩
  | cons r front ih =>
    rw [perform] at ok
    cases ok with
    | ask y after =>
      obtain ⟨seen,rest,more,rfl,rfl,len,h⟩ := ih after
      exact ⟨y :: seen,rest,more,rfl,rfl,congrArg Nat.succ len,by simpa using h⟩

theorem Walk.last {front : List (Request U)} {judge : Round.Judge U P n}
    {hist : List (Response U P n)}
    (ok : Walk (perform (fun xs ↦ .stop (judge xs)) front hist) rs ys b) :
    rs = front ∧ ys.length = front.length ∧ b = judge (hist ++ ys) := by
  obtain ⟨seen,rest,more,rfl,rfl,len,h⟩ := ok.performed
  cases h
  simp only [List.append_nil,len,and_self]

theorem get {c : Kind U} {cs : List (Kind U)} {i : Nat}
    {out : Public.Root U P → Bits n} {policy : ReadTree.Policy (Bits n)}
    (all : List.Forall₂ (Reflects out policy) cs ys) (hit : cs[i]? = some c) :
    ∃ y, ys[i]? = some y ∧ Reflects out policy c y := by
  induction all generalizing i with
  | nil => simp at hit
  | cons h _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      exact ⟨_,rfl,hit ▸ h⟩
    | succ i => exact ih hit

variable {cs : List (Kind U)} {j i d : Nat} {u : U}
    {out : Public.Root U P → Bits n} {policy : ReadTree.Policy (Bits n)}

theorem disclosed (all : List.Forall₂ (Reflects out policy) cs ys)
    (hit : cs[d]? = some (.reveal u i)) :
    ∃ root, root.author = u ∧ root.op = i ∧ ys[d]? = some (.inr (some (out root))) := by
  obtain ⟨_|(_|z),hs,good⟩ := get all hit
  · contradiction
  · contradiction
  obtain ⟨p,a,e,rfl⟩ := good
  exact ⟨p,a,e,hs⟩

theorem challenged (all : List.Forall₂ (Reflects out policy) cs ys)
    (hit : cs[d]? = some (.challenge u i j)) :
    ∃ root, root.author = u ∧ root.op = i ∧
      ys[d]? = some (.inr (some (policy (i-1) j (out root)))) := by
  obtain ⟨_|(_|z),hs,good⟩ := get all hit
  · contradiction
  · contradiction
  obtain ⟨p,a,e,rfl⟩ := good
  exact ⟨p,a,e,hs⟩

theorem standard (all : List.Forall₂ (Reflects out policy) cs ys)
    (hit : cs[d]? = some .ordinary) : ∃ z, ys[d]? = some (.inl z) := by
  obtain ⟨z|(_|_),hs,good⟩ := get all hit
  · exact ⟨z,hs⟩
  · contradiction
  · contradiction

end Receipt

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
