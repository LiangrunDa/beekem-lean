module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Labeling Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

open Joint (Pair combine screen)
open Many (atVertex)

theorem enough (m q W : Nat → Nat) (r d z : Nat) (hr : 0 < r) :
    trials m q (fun i ↦ Many.Exact.groups m q W r d i + 1) W d z * 2 ≤
      (Many.limit m q W (r+1) d z)^(r+1) := by
  let u := Many.limit m q W (r+1) d z
  let b := m z+1+(q z+1)*W z
  let c := Teach.capacity (m z) (q z) (r+2) (W z)
  let a := scale d z
  have large : b + 1 ≤ u := by
    have h : b ≤ c := Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (show b + 1 ≤ c + (z+1) by omega)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (scale_pos d z)))
  have extra : b + (z+1) ≤ (z+1)*u^r := by
    have big : b + 1 ≤ u^r := large.trans (Nat.le_self_pow (by omega) u)
    nlinarith [Nat.mul_le_mul_left (z+1) big]
  calc
    _ = 2 * a * (c*u^r + (b+(z+1))) := by
      unfold trials Many.Exact.groups Many.Exact.width
      dsimp only [u,c,a,b,Teach.capacity]
      ring
    _ ≤ 2 * a * (c*u^r + (z+1)*u^r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left extra _)
    _ = u ^ (r+1) := by
      rw [← add_mul,← mul_assoc,pow_succ',show 2*a*(c+(z+1)) = u from rfl]

theorem proper {u r : Nat} {edge : Fin n → Fin n → Bool}
    (pos : 0 < u) (bound : 0 < r → n ≤ u^(r+1))
    (symm : ∀ a b, edge a b = edge b a)
    (existsC : ∃ c : Fin n → Fin (r+2), ∀ a b, edge a b = true → c a ≠ c b) :
    ∀ a b, edge a b = true →
      Many.Exact.color r u pos n edge a ≠ Many.Exact.color r u pos n edge b := by
  cases r with
  | succ r => exact Many.Exact.proper pos (bound (Nat.succ_pos _)) symm existsC
  | zero =>
    obtain ⟨c,hc⟩ := existsC
    have ok : Many.Colorable edge (List.finRange n) 2 := ⟨c,fun x _ y _ ↦ hc x y⟩
    intro x y hit eq
    have val := congrArg Fin.val eq
    simp only [Many.Exact.color,Many.Exact.paint,atVertex,Vector.getElem_ofFn,Fin.val_cast] at val
    exact Many.Exact.induced_proper symm _ ok x (List.mem_finRange x) y
      (List.mem_finRange y) hit (Fin.ext val)

def Eligible (q k : Nat) (pool : Set (Trace m)) (v : Pair m) : Prop :=
  ∀ b, Game.Accept k true (v b) → possible q k (v b) = true → v b ∈ pool

theorem screened {pool : Set (Trace m)} {v : Trace m}
    (ok : Game.Accept k true v → possible q k v = true → v ∈ pool) :
    clean q k (screen k v) ∈ Greedy.allowed pool := by
  by_cases h : Game.Accept k true v
  · rw [Joint.screen_eq k h,clean]
    split
    · exact Or.inl (ok h ‹_›)
    · exact Or.inr rfl
  have miss : verdict k v ≠ true := by
    simpa only [Ne,Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff] using h
  rw [screen,ite_eq_right miss,clean]
  exact Or.inr (by split <;> rfl)

theorem ready {F : Feature m q W} {r u : Nat} {pool : Set (Trace m)}
    (ok : Feasible F k (r+2) pool) (pos : 0 < u) (bound : 0 < r → t*2 ≤ u^(r+1)) :
    Ready (Many.Exact.plan (rule F) r u pos) k t {v | Eligible q k pool v} := by
  intro v inside
  let Z := clean q k ∘ combine k v
  have inc (a) : Z a ∈ Greedy.allowed pool := screened (inside _ _)
  obtain ⟨d,good⟩ := (ok.allowed (by omega)).pairs inc
  apply wallet_iff.mpr
  exact proper (edge := fun a b ↦ edge F k (Z a) (Z b)) pos bound
    (fun _ _ ↦ symm ..) ⟨d,wallet_iff.mp good⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
