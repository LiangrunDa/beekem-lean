module

public import Proofs.BeeKEM.Security.PhaseLearningBatchHelly

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

open Greedy (Serves Fits allowed)

variable {F : Feature m q W} {pool : Set (Trace m)} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

def Cover (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ D : Online m q B, ∀ x ∈ pool, ∃ i, Serves F k D i x

def decode (a : Code m q B W) : Online m q B where
  initial i u := a (i,.inl u)
  read i s xs := match Feature.unpack W xs with
    | some z => a (i,.inr (s,z))
    | none => false

theorem decoded (a : Code m q B W) (i : Fin B) (x : Trace m) :
    Serves F k (decode a) i x ↔ ValidMask (Common.all m) k x
      (((lookup F a).planWith throughRow).selected i x) := by
  simp only [Serves,decode,lookup,Online.planWith,Pack.RowPlan.selected,Feature.cut,
    Feature.unpack_key]

theorem Trains.uniform {C : Plan m q B W} (h : Trains k C pool) :
    ∃ a : Code m q B W, ∀ y, Joint.Eligible k pool y → y ∉ reject C.field k a := by
  classical
  by_contra! miss
  choose y inside bad using miss
  let e := Fintype.equivFin (Code m q B W)
  let v := y ∘ e.symm
  have check := h _ v (fun i ↦ inside _)
  let a := code C k v
  apply passes C k v check (e a)
  simpa only [v,Function.comp_apply,Equiv.symm_apply_apply] using bad a

theorem Trains.cover {C : Plan m q B W} (h : Trains k C pool)
    (win : ∀ x ∈ pool, Game.Accept k true x) : Cover C.field k B pool := by
  obtain ⟨a,good⟩ := h.uniform
  refine ⟨decode a,?_⟩
  intro x mem
  by_contra! no
  apply good (fun _ ↦ x) (fun _ _ ↦ mem)
  refine ⟨true,win x mem,?_⟩
  rintro ⟨i,valid⟩
  exact no i ((decoded ..).mpr valid)

theorem Cover.allowed (pos : 0 < B) (h : Cover F k B pool) :
    Cover F k B (Greedy.allowed pool) := by
  obtain ⟨D,serve⟩ := h
  refine ⟨D,?_⟩
  rintro x (hx | blank)
  · exact serve x hx
  exact ⟨⟨0,pos⟩,Joint.empty_valid blank _⟩

theorem Cover.fit (ok : Cover F k B pool) (inside : ∀ a, v a ∈ pool) :
    ∃ d : α → Fin B, (F.data v d (Common.all m)).Clear k := by
  obtain ⟨D,serve⟩ := ok
  choose d pass using fun a ↦ serve _ (inside a)
  exact ⟨d,Labeling.Covers.clear (D := D) pass⟩

theorem cover_iff :
    Cover F k B pool ↔ ∃ d : pool → Fin B, (F.data Subtype.val d (Common.all m)).Clear k := by
  refine ⟨fun ok ↦ ok.fit (fun a ↦ a.2),?_⟩
  rintro ⟨d,ok⟩
  exact ⟨_,fun x hx ↦ ⟨d ⟨x,hx⟩,ok.covers ⟨x,hx⟩⟩⟩

theorem Helly.cover_iff_color (h : Helly F k pool) :
    Cover F k B pool ↔ ∃ d : pool → Fin B,
      ∀ a b : pool, edge F k a b = true → d a ≠ d b := by
  rw [cover_iff]
  apply exists_congr
  intro c
  rw [h.clear_iff fun a ↦ a.2]
  exact ⟨fun ok a b bad same ↦ (edge_true.mp bad) (ok a b same),
    fun ok a b same ↦ by_contra fun miss ↦ ok a b (edge_true.mpr miss) same⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
