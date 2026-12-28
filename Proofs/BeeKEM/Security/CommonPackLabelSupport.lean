module

public import Proofs.BeeKEM.Security.CommonPackLabelCache

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α β : Type} {m q B k n : Nat} {i : Fin B} {s : Slot q}
    {xs : List (Query (User m))} {u : User m} {S : Labeling α m q B}

def sample (S : Labeling α m q B) (f : β → α) : Labeling β m q B :=
  ⟨S.trace ∘ f, S.group ∘ f, S.cut, S.use⟩

theorem Covers.sample {D : Online m q B} (ok : S.Covers D k) (f : β → α) :
    (S.sample f).Covers D k := fun a ↦ ok (f a)

theorem Clear.sample (ok : S.Clear k) (f : β → α) : (S.sample f).Clear k :=
  (ok.covers.sample f).clear

theorem Demand.of_sample {f : β → α} (must : (S.sample f).Demand i s xs) :
    S.Demand i s xs := by
  induction must with
  | target a j hit => exact .target (f a) j hit
  | earlier a l j _ edge ih => exact .earlier (f a) l j ih edge

def prepend (a : α) (f : Fin n → α) : Fin (n+1) → α := Fin.cons a f

theorem prepend_group {a : α} {f : Fin n → α} (first : S.group a = i)
    (others : ∀ b, S.group (f b) = i) : ∀ b, S.group (prepend a f b) = i := by
  intro b
  cases b using Fin.cases with
  | zero => exact first
  | succ b => simpa only [prepend,Fin.cons_succ] using others b

theorem Demand.prepend {f : Fin n → α} (must : (S.sample f).Demand i s xs) (a : α) :
    (S.sample (prepend a f)).Demand i s xs := by
  apply Demand.of_sample (f := @Fin.succ n)
  change (S.sample ((Labeling.prepend a f) ∘ Fin.succ)).Demand i s xs
  have eq : Labeling.prepend a f ∘ Fin.succ = f := by
    funext j
    simp only [Labeling.prepend, Function.comp_apply,Fin.cons_succ]
  rw [eq]
  exact must

theorem Demand.support (must : S.Demand i s xs) :
    ∃ n, n + s.val ≤ q+1 ∧ ∃ f : Fin n → α,
      (∀ b, S.group (f b) = i) ∧ (S.sample f).Demand i s xs := by
  induction must with
  | target a j hit =>
    have := j.isLt
    exact ⟨1,by omega,fun _ ↦ a,fun _ ↦ rfl,.target 0 j hit⟩
  | earlier a s j _ edge ih =>
    obtain ⟨d,room,f,same,must⟩ := ih
    have lt : s.val < j.val := edge.lt
    exact ⟨d+1,by omega,Labeling.prepend a f,prepend_group rfl same,
      .earlier 0 s j (must.prepend a) edge⟩

theorem Initial.support (must : S.Initial i u) :
    ∃ n, n ≤ q+2 ∧ ∃ f : Fin n → α, (∀ b, S.group (f b) = i) ∧ (S.sample f).Initial i u := by
  obtain ⟨a,rfl,j,need,edge⟩ := must
  obtain ⟨d,room,f,same,localNeed⟩ := need.support
  exact ⟨d+1,by omega,prepend a f,prepend_group rfl same,0,rfl,j,localNeed.prepend a,edge⟩

theorem Initial.prepend {f : Fin n → α} (must : (S.sample f).Initial i u) (a : α) :
    (S.sample (prepend a f)).Initial i u := by
  obtain ⟨b,rfl,j,need,edge⟩ := must
  refine ⟨b.succ,?_,j,?_,?_⟩ <;>
    simp only [sample,view,Function.comp_apply,Labeling.prepend,Fin.cons_succ]
  · exact need.prepend a
  exact edge

def LocalChecks (S : Labeling α m q B) (k : Nat) : Prop :=
  ∀ n ≤ q+3, ∀ (f : Fin n → α) (i : Fin B), (∀ b, S.group (f b) = i) →
    (S.sample f).check k = true

theorem clear_iff_local : S.Clear k ↔ S.LocalChecks k := by
  constructor
  · exact fun ok _ _ f _ _ ↦ ((S.sample f).check_iff k).mpr (ok.sample f)
  intro localChecks a x z leak
  constructor
  · intro selected
    obtain ⟨n,room,f,same,localNeed⟩ := ((S.user_iff a x).mp selected).support
    let T := S.sample (prepend a f)
    have valid : T.Clear k :=
      (T.check_iff k).mp (localChecks (n+1) (by omega) _ _ (prepend_group rfl same))
    exact (valid 0 x z leak).1 ((T.user_iff 0 x).mpr (localNeed.prepend a))
  intro j selected
  obtain ⟨n,room,f,same,localNeed⟩ := ((S.row_iff a j).mp selected).support
  let T := S.sample (prepend a f)
  have valid : T.Clear k :=
    (T.check_iff k).mp (localChecks (n+1) (by omega) _ _ (prepend_group rfl same))
  exact (valid 0 x z leak).2 j ((T.row_iff 0 j).mpr (localNeed.prepend a))

theorem compatible_iff : (∃ D, S.Covers D k) ↔ S.LocalChecks k :=
  clear_iff.symm.trans clear_iff_local

theorem exists_iff_local (trace : α → Transcript (User m)) (cut : Slice m q)
    (use : Access m) (k : Nat) (pos : 0 < B) :
    (∃ D : Online m q B, ∀ a, ((D.planWith cut).earliest pos k use).ok (trace a) = true) ↔
      ∃ group : α → Fin B, (Labeling.mk trace group cut use).LocalChecks k := by
  rw [exists_iff]
  exact exists_congr fun _ ↦ clear_iff_local

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
