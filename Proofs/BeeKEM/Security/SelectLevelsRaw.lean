module

public import Proofs.BeeKEM.Security.SelectLevelsEngine
public import Proofs.BeeKEM.Security.SelectSeparate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

theorem rebuild_same (M : Profile m q) {j : Slot q} (side : Draw P m q h) (pool : Index m q h → P.PK)
    {vs us : Fin h → Version P} (foc : ∀ r, (vs r).focus = (us r).focus) :
    rebuild M j side pool vs = rebuild M j side pool us := by
  funext a
  unfold rebuild
  cases fromSlot M j a with
  | inl => rfl
  | inr v => cases v with
    | inl => rfl
    | inr l => exact foc l

open Public.Layer
open Plain (clip width slot_eq read)

variable (M : Profile m q) (hh : 0 < h) (fill : P.SK) (j : Slot q) (side : Draw P m q h)
    (pool : Index m q h → P.PK) {vs us : Fin h → Version P}

theorem patch_same (foc : ∀ r, (vs r).focus = (us r).focus)
    (p : Public.Root (User m) P)
    (eq : Repeated.slot q p.op = j → ∀ r : Fin h, r.val < width q h p.op p.tree.depth →
      vs r = us r) :
    (clip q h (render M hh fill j pool side vs)).patch p.author p.op p.tree =
    (clip q h (render M hh fill j pool side us)).patch p.author p.op p.tree := by
  simp only [clip, render, machine, rebuild_same M side pool foc]
  simp only [packet, List.reverse_reverse]
  congr 2
  apply List.ext_getElem
  · simp
  intro k h₁ h₂
  have lt : k < width q h p.op p.tree.depth := by
    simp only [List.length_take, List.length_ofFn] at h₁
    omega
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  dsimp only
  split
  · rename_i active
    rw [eq active.1 _ lt]
  · rfl

variable (g : MapKey P n) (a : Plain.Grid n q h) (tag : P.PK) {d₁ d₂ : Fin h → Bits n}

theorem separated (pad : Bits n) (bk : Book P) (l : Fin h)
    (foc : ∀ r, (vs r).focus = (us r).focus)
    (before : ∀ r : Fin h, r < l → vs r = us r) (except : ∀ r, r ≠ l → d₁ r = d₂ r) :
    Separated
      (expose fill bk (clip q h (render M hh fill j pool side vs)))
      (expose fill bk (clip q h (render M hh fill j pool side us)))
      (read hh pad (blend g M side a j tag d₁)) (read hh pad (blend g M side a j tag d₂)) (j.val+1) := by
  constructor
  · simp only [expose, clip, render, machine, rebuild_same M side pool foc]
  · rfl
  · intro p away
    unfold Plain.read blend
    split
    · rename_i ok
      have ne : Repeated.slot q p.op ≠ j := fun h ↦ away (slot_eq ok h)
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
    · rfl
  · intro p away
    apply patch_same M hh fill j side pool foc p
    intro same r lt
    unfold width at lt
    split at lt
    · rename_i ok
      exact (away (slot_eq ⟨ok.1,ok.2.1⟩ same)).elim
    · exact (Nat.not_lt_zero _ lt).elim
  · intro p _
    by_cases short : width q h p.op p.tree.depth ≤ l.val
    · exact .inr (patch_same M hh fill j side pool foc p (fun _ r lt ↦ before r (lt.trans_le short)))
    left
    unfold width at short
    split at short
    · rename_i ok
      have ne : FlexEnd.level hh p ≠ l := by
        intro same
        rw [← same, FlexEnd.level_eq hh p ok.2.2] at short
        exact short le_rfl
      unfold Plain.read blend
      rw [ite_eq_left ⟨ok.1,ok.2.1⟩, ite_eq_left ⟨ok.1,ok.2.1⟩]
      by_cases same : Repeated.slot q p.op = j
      · rw [same, Function.update_self, Function.update_self, except _ ne]
      · rw [Function.update_of_ne same, Function.update_of_ne same]
    · exact (short (Nat.zero_le _)).elim

section Raw

variable (M : Profile m q) (test : Transcript (User m) → Bool) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m) (pad : Bits n)
    (i j : Slot q) (b : Bool)

def rawCell : Raw.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  encode := e
  fill := fill
  observe pool w vs d :=
    observe M test hh (plain e) fill k pad i j b pool w (Derived.tags w.1.1.1 j) A vs d

theorem aligned : (rawCell M test hh e fill k A pad i j b).Aligned := by
  intro l pool w vs us a d foc before except
  let x := w.1.1.1
  let bk := book M.leaves x
  have sep := separated M hh fill j x pool (plain e) w.2 (Derived.tags x j) pad bk l foc before except
  let B := monitor M (rebuild M j x pool us) bk A
  have eq := sep.tree
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad)) k B
  simp only [rawCell, observe]
  rw [rebuild_same M (j := j) x pool foc]
  exact Public.Layer.Paired.map eq test

theorem raw_run (K : Keys P) (w : Plain.Trial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    (rawCell M test hh e fill k A pad i j b).run c ((rowSource M j).load w) =
      full M test hh (plain e) fill k (fun _ ↦ A) pad i b s
        (refreshRaw (scene M K j) j w) := by
  let t := (rowSource M j).load w
  let d' := fun l : Fin h ↦ if l.val < c then t.2 l else e (t.1.1.2 l).1.2
  refine observe_eq M test hh (plain e) fill k (fun _ ↦ A) pad i j b K
    (Plain.strip w) w.1.1.1.2.2 w.2 d' s c range now ?_
  intro l active
  simp only [d', t, Boundary.Source.load, Boundary.Source.put, rowSource, active,
    ↓reduceIte, pick, Plain.strip, plain]

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
