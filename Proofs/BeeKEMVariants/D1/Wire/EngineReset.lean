module

public import Proofs.BeeKEMVariants.D1.Wire.EngineEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap Roster D1Path D1Reset

variable {Q M i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {e : ℕ → Fin Q} {flags : Fin Q → Bool}
    {xs : List ℕ} {v : Version Q M}

def enqueue : List (Fin Q) → List (Node (Ref Q)) → Codec.Meter (List (Node (Ref Q)) × ℕ)
  | [],acc => ⟨(acc,0),2⟩
  | j::js,acc =>
    let t := enqueue js (.leaf (j,0)::acc)
    ⟨(t.val.1,t.val.2+1),t.ticks+12⟩

def refresh (M : ℕ) (now : Fin Q) (is : List (Fin Q)) : Codec.Meter (D1Reset.Work (Ref Q)) :=
  let r := enqueue is []
  let w := fill (fresh M now) (.leaf (now,0)) (r.val.2-1) ⟨r.val.1,[],0⟩
  ⟨w,r.ticks+8*w.moved+8*w.pops+8*w.pushes+16*w.out.rounds+8⟩

theorem enqueue_spec (acc : List (Node (Ref Q))) {t : Layout (Ref Q)}
    (spec : ∀ k, (h : k < xs.length) → t (i+k) = .leaf (e xs[k],0)) :
    enqueue (xs.map e) acc = ⟨(block t i xs.length ++ acc,xs.length),12*xs.length+2⟩ := by
  induction xs generalizing i acc with
  | nil => simp [enqueue,block]
  | cons a as ih =>
    have first : t i = .leaf (e a,0) := spec 0 (by simp)
    have tail (k : ℕ) (h : k < as.length) : t (i+1+k) = .leaf (e as[k],0) := by
      rw [show i+1+k = i+(k+1) by omega]
      exact spec (k+1) (by simpa)
    rw [List.map_cons,enqueue,ih _ tail,List.length_cons,block_snoc,List.append_assoc,first]
    rfl

theorem refreshed (born : lookup flags i = some q) (e : ℕ → Fin Q) (M : ℕ)
    (pos : 0 < xs.length) :
    let r := refresh M (e i) (xs.map e)
    let w := layout q M xs
    Correct r.val.out (localTree flags e w) (fresh M (e i)) w.dirty ∧
      r.ticks = 60*w.dirty.card+30 := by
  let t := localTree flags e (layout q M xs)
  let nm := fresh M (e i)
  have spec (k : ℕ) (h : k < xs.length) : t (xs.length+k) = .leaf (e xs[k],0) := by
    dsimp only [t,localTree,layout,Function.comp_apply]
    rw [rebuild_leaf _ _ (leaf_iff.mpr (by omega))]
    simp
    rfl
  have front := enqueue_spec [] spec
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change xs.length = k+1 at h
  have formed : Formed k t nm := by
    intro j hj
    rw [← h] at hj
    simp only [t,localTree,layout,Function.comp_apply,Roster.rebuild,fork_eq j hj hj,rename]
    rw [locate_parent born]; rfl
  let queue : Queue (Node (Ref Q)) := ⟨block t (k+1) (k+1),[],0⟩
  have ready : queue.items = block t (k+1) (k+1) := by simp [queue,Queue.items]
  obtain ⟨ok,moved,pops,pushes⟩ := fill_spec (.leaf (e i,0)) ready formed
  change Correct _ t nm (parents xs.length) ∧ _ = 60*(parents xs.length).card+30
  rw [refresh,front,List.append_nil,h]
  refine ⟨ok,?_⟩
  change 12*(k+1)+2 + 8*(fill nm (.leaf (e i,0)) k queue).moved + 8*(fill nm (.leaf (e i,0)) k queue).pops +
    8*(fill nm (.leaf (e i,0)) k queue).pushes + 16*(fill nm (.leaf (e i,0)) k queue).out.rounds + 8 = _
  rw [moved,pops,pushes,ok.count,Heap.rebuild]
  simp only [queue,Queue.potential,List.length_nil]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
