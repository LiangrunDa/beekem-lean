module

public import Proofs.BeeKEMVariants.D1.Play.Fresh

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

open Preload

def Ordered (t : Diagram Q M W) (seen : Set (Addr Q M)) (lo : ℕ) :=
  t.Fresh Prod.fst seen ∧ t.Chronological lo

variable {t : Diagram Q M W} {seen : Set (Addr Q M)} {lo : ℕ}

theorem Ordered.save (h : Ordered t seen lo) (r : Request (Fin M)) (a : Report Q M P S W) :
    Ordered (Play.save r a t) seen lo := by
  induction t generalizing seen lo with
  | leaf => exact ⟨trivial,trivial⟩
  | ask point next ih =>
    have hl (w : W) := ih w (seen := insert point.1 seen) (lo := point.2.val+1)
      ⟨h.1.2 w,h.2.2 w⟩
    exact ⟨⟨h.1.1,fun w ↦ (hl w).1⟩,h.2.1,fun w ↦ (hl w).2⟩

variable (e : Setup Q M P S W)

theorem ordered (u : Strategy (Fin M) (Reply M P S W)) (ok : Valid s)
    (used : ∀ i ∈ seen, Marked s i) (lt : lo ≤ challengeCount s.idx.state.log) :
    Ordered (diagram e s u) seen lo := by
  induction u generalizing s seen lo with
  | stop => exact ⟨trivial,trivial⟩
  | ask req next ih =>
    rw [diagram]
    dsimp only
    split
    · rename_i before
      let q : Fin Q := ⟨_,before⟩
      have step (v : Option W) {seen : Set (Addr Q M)} {lo : ℕ} :=
        ih (respond e s q req v).reply (seen := seen) (lo := lo)
          (valid_next e (r := req) ok (q := q) rfl v)
      cases h : loc s ⟨_,before⟩ req with
      | none =>
        exact (step none (seen := seen) (lo := lo)
          (fun i mem ↦ marked_next e ok rfl _ (used i mem))
          (by rw [respond_count]; omega)).save _ _
      | some a =>
        obtain ⟨fresh,mark,clock,cost⟩ := consume e ok rfl h
        have tail (w : W) := (step (some w) (seen := insert a.1 seen) (lo := a.2.val+1)
          (by
            intro i hi
            rcases Set.mem_insert_iff.mp hi with rfl | hi
            · exact mark _
            exact marked_next e ok rfl _ (used i hi))
          (by rw [respond_count,clock,cost])).save req (respond e s q req (some w))
        exact ⟨⟨fun h ↦ fresh (used _ h),fun w ↦ (tail w).1⟩,
          lt.trans_eq clock.symm,fun w ↦ (tail w).2⟩
    · exact (ih (denied (S := S) s).reply ok used lt).save _ _

theorem fill (h : t.Fresh Prod.fst seen) (f : Point Q M → W) (base : Addr Q M → W) :
    ∃ g : Addr Q M → W, t.run f = t.run (g ∘ Prod.fst) ∧ ∀ i ∈ seen, g i = base i := by
  induction t generalizing base seen with
  | leaf => exact ⟨base,rfl,fun _ _ ↦ rfl⟩
  | ask a next ih =>
    obtain ⟨g,run,kept⟩ := ih (f a) (h.2 (f a)) (Function.update base a.1 (f a))
    have at_a : g a.1 = f a := (kept _ (Set.mem_insert _ _)).trans (Function.update_self ..)
    refine ⟨g,?_,?_⟩
    · simp only [Tree.run,Function.comp_apply,at_a,run]
    intro i mem
    have ne : i ≠ a.1 := fun eq ↦ h.1 (eq ▸ mem)
    rw [kept _ (Set.mem_insert_of_mem _ mem),Function.update_of_ne ne]

theorem at_start (x : Fin M) (u : Strategy (Fin M) (Reply M P S W)) :
    Ordered (diagram e (Public.init x) u) ∅ 0 :=
  ordered e u (Stage.Index.initial x _) (by simp) (Nat.zero_le _)

end BeeKEMVariants.Dynamic.Play
