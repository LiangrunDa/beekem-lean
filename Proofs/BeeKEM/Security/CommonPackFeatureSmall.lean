module

public import Proofs.BeeKEM.Security.CommonPackFeatureRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

variable {α : Type} {m q B W : Nat}

def bound (m q B W : Nat) := (((m+1)+(q+1)*W+1)^2)^B

theorem assignment_card (m q B W : Nat) :
    Fintype.card (Assignment m q B W) = bound m q B W := by
  simp [Assignment,Rule,Cell,User,Slot,bound,pow_two]

theorem bound_poly {m q W : Nat → Nat} (B : Nat)
    (pm : PolyBound m) (pq : PolyBound q) (pw : PolyBound W) :
    PolyBound (fun z ↦ bound (m z) (q z) B (W z)) := by
  have one := PolyBound.const 1
  have x := ((pm.add one).add ((pq.add one).mul pw)).add one
  unfold bound
  induction B with
  | zero => simpa only [pow_zero] using one
  | succ B ih =>
    simp only [pow_succ,pow_zero,one_mul] at ih ⊢
    exact ih.mul (x.mul x)

variable (F : Feature m q W) (use : Access m) (k : Nat) (trace : α → Transcript (User m))

def Preserves (B : Nat) {n : Nat} (f : Fin n → α) : Prop :=
  ∀ T : Table m q B W, (∀ a, F.Accepts use k T (trace a)) ↔
    ∀ b, F.Accepts use k T (trace (f b))

theorem representatives (B : Nat) :
    ∃ n ≤ bound m q B W, ∃ f : Fin n → α, Function.Injective f ∧ F.Preserves use k trace B f := by
  classical
  let Seen := {r : Assignment m q B W // ∃ a, ∀ i, F.Reports use k (trace a) (r i)}
  choose pick occurs using fun r : Seen ↦ r.property
  let L := Finset.univ.image pick
  let e : Fin L.card ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let f (a : Fin L.card) := (e a).val
  have size : L.card ≤ bound m q B W := by
    rw [← assignment_card]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    exact Fintype.card_le_of_injective (Subtype.val : Seen → _) Subtype.val_injective
  refine ⟨L.card,size,f,Subtype.val_injective.comp e.injective,fun T ↦
    ⟨fun ok b ↦ ok (f b),?_⟩⟩
  intro ok a
  rw [accepts_iff]
  intro r hit
  let b : Seen := ⟨r,a,hit⟩
  let x : L := ⟨pick b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
  have yes := ok (e.symm x)
  rw [show f (e.symm x) = pick b from congrArg Subtype.val (e.apply_symm_apply x),
    accepts_iff] at yes
  exact yes r (occurs b)

theorem fit_iff {n : Nat} (pos : 0 < B) (f : Fin n → α) :
    (Labeling.fit B (trace ∘ f) F.cut use k).isSome = true ↔
      ∃ T : Table m q B W, ∀ b, F.Accepts use k T (trace (f b)) := by
  rw [Labeling.fit_iff_local _ _ _ _ _ pos]
  refine (F.exists_iff (trace ∘ f) use k pos).symm.trans ?_
  exact exists_congr fun T ↦ forall_congr' fun b ↦
    (F.accepts_earliest use k T (trace (f b)) pos).symm

def AllSmall (B : Nat) : Prop :=
  ∀ n ≤ bound m q B W, ∀ f : Fin n → α, Function.Injective f →
    (Labeling.fit B (trace ∘ f) F.cut use k).isSome = true

theorem all_small_iff (pos : 0 < B) :
    F.AllSmall use k trace B ↔ ∃ T : Table m q B W, ∀ a, F.Accepts use k T (trace a) := by
  obtain ⟨n,room,f,inj,same⟩ := F.representatives use k trace B
  constructor
  · intro each
    obtain ⟨T,ok⟩ := (F.fit_iff use k trace pos f).mp (each n room f inj)
    exact ⟨T,(same T).mpr ok⟩
  rintro ⟨T,ok⟩ d _ g _
  exact (F.fit_iff use k trace pos g).mpr ⟨T,fun b ↦ ok (g b)⟩

theorem trained {n : Nat} {f : Fin n → α} {C : Labeling.Cache m q B}
    (pos : 0 < B) (rep : F.Preserves use k trace B f)
    (ok : Labeling.fit B (trace ∘ f) F.cut use k = some C) (a : α) :
    F.Accepts use k (tabulate W C.online) (trace a) := by
  refine (rep _).mpr (fun b ↦ ?_) a
  rw [accepts_earliest _ _ _ _ _ pos,plan_eq]
  exact Labeling.fit_covers B _ _ _ _ pos ok b

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
