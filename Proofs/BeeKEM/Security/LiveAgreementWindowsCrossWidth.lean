module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossProjection

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open VCD.Input.Training

def Compact (q B : Nat) (xs : Set (Trace m)) : Prop :=
  ∃ (tag : Trace m → Fin B) (kept : Trace m → Wide.Slot q → Prop),
    (∀ t ∈ xs, Roots (Common.all m) t (kept t)) ∧
    ∀ t ∈ xs, ∀ v ∈ xs, tag t = tag v → kept t = kept v ∧
      ∀ i, kept t i → Journal.word i t = Journal.word i v

theorem Compact.sub {ys : Set (Trace m)} (ok : Compact q B xs) (sub : ys ⊆ xs) :
    Compact q B ys := by
  obtain ⟨tag,kept,all,same⟩ := ok
  exact ⟨tag,kept,fun _ h ↦ all _ (sub h),fun _ h _ f ↦ same _ (sub h) _ (sub f)⟩

theorem Compact.sparse (ok : Compact q B xs) (real : ∀ t ∈ xs, Replayed t)
    (F : Feature m q W) (k : Nat) : VCD.Input.sparse F k xs B := by
  obtain ⟨tag,kept,all,same⟩ := ok
  suffices h : VCD.Input.sparse F k xs (Fintype.card (Fin B)) by simpa using h
  apply Projection.sparse F k tag
  intro a ha b hb eq
  obtain ⟨pick,word⟩ := same a ha b hb eq
  exact (all a ha).eq (pick.symm ▸ all b hb) (real a ha) (real b hb) word

theorem Compact.width (ok : Compact q B xs) (real : ∀ t ∈ xs, Replayed t)
    (k : Nat) (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.width q k Y ≤ B :=
  (Panel.compares q k Y).lower (Panel.drawn q k Y)
    ((ok.sub sub).sparse (fun _ mem ↦ real _ (sub mem)) (VCD.Input.Ordinary.observation m q) k)

theorem Compact.pass (ok : Compact q B xs) (real : ∀ t ∈ xs, Replayed t)
    (yes : VCD.Clear q k xs) (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.pass q k B Y = true :=
  Panel.pass_iff.mpr ⟨fun _ mem ↦ yes _ (sub mem),ok.width real k Y sub⟩

def price (q L d : Nat) := L*(q+2)^d

theorem price_poly {q L : Nat → Nat} (pq : PolyBound q) (pL : PolyBound L) (d : Nat) :
    PolyBound (fun z ↦ price (q z) (L z) d) :=
  pL.mul (BatchFit.Many.Meter.pow_poly (pq.add (PolyBound.const 2)) d)

def tag (a : Fin L) (f : Fin d → Fin (q+2)) : Fin (price q L d) :=
  finProdFinEquiv (a,finFunctionFinEquiv f)

theorem tag_inj {a b : Fin L} {f r : Fin d → Fin (q+2)}
    (eq : tag a f = tag b r) : a = b ∧ f = r := by
  have h := Prod.mk.inj (finProdFinEquiv.injective eq)
  exact ⟨h.1,finFunctionFinEquiv.injective h.2⟩

def Shared (q : Nat) (xs : Set (Trace m)) (label : Trace m → Fin L) : Prop :=
  ∀ t ∈ xs, ∀ v ∈ xs, label t = label v → ∀ i : Wide.Slot q,
    Common.Targets (Common.all m) t.log i → Common.Targets (Common.all m) v.log i →
    Journal.word i t = Journal.word i v

theorem Shared.of_prefix
    (order : ∀ t ∈ xs, ∀ v ∈ xs, label t = label v →
      Journal.key t.log <+: Journal.key v.log ∨ Journal.key v.log <+: Journal.key t.log) :
    Shared q xs label := by
  intro a ha b hb eq i l r
  rcases order a ha b hb eq with pre | pre
  · exact word_of_prefix l pre
  exact (word_of_prefix r pre).symm

def targets (q : Nat) (t : Trace m) : Finset (Wide.Slot q) :=
  Finset.univ.filter fun i ↦ Common.target (Common.all m) t.log i

theorem mem_targets : i ∈ targets q t ↔ Common.Targets (Common.all m) t.log i := by
  simp only [targets,Finset.mem_filter,Finset.mem_univ,true_and,Common.target_iff]

def maxima (q : Nat) (t : Trace m) : Finset (Wide.Slot q) :=
  (targets q t).filter fun i ↦ ∀ j ∈ targets q t,
    i ∈ (rosterDescent t.dag t.log).reached j j.val → i = j

theorem mem_maxima : i ∈ maxima q t ↔ Common.Targets (Common.all m) t.log i ∧
    ∀ j, Common.Targets (Common.all m) t.log j → RosterDepends t.dag t.log j i → i = j := by
  simp only [maxima,Finset.mem_filter,mem_targets,roster_reached]

theorem maxima_roots (q : Nat) (t : Trace m) :
    Roots (Common.all m) t (fun i ↦ i ∈ maxima q t) := by
  refine ⟨fun _ h ↦ (mem_maxima.mp h).1,?_⟩
  intro j hit
  let S := (targets q t).filter fun a ↦ j ∈ (rosterDescent t.dag t.log).reached a a.val
  have yes : S.Nonempty :=
    ⟨j,Finset.mem_filter.mpr ⟨mem_targets.mpr hit,roster_reached.mpr .refl⟩⟩
  obtain ⟨a,mem,high⟩ := Finset.exists_max_image S id yes
  obtain ⟨target,link⟩ := Finset.mem_filter.mp mem
  have desc := roster_reached.mp link
  refine ⟨a,mem_maxima.mpr ⟨mem_targets.mp target,?_⟩,desc⟩
  intro b active path
  exact le_antisymm path.depends.le (high b (Finset.mem_filter.mpr
    ⟨mem_targets.mpr active,roster_reached.mpr (path.trans desc)⟩))

def positions (q d : Nat) (t : Trace m) (j : Fin d) : Fin (q+2) :=
  (finSuccEquiv (q+1)).symm ((maxima q t).sort (· ≤ ·))[j.val]?

theorem mem_positions (small : (maxima q t).card ≤ d) :
    i ∈ maxima q t ↔ ∃ j : Fin d, finSuccEquiv (q+1) (positions q d t j) = some i := by
  rw [← Finset.mem_sort (· ≤ ·),List.mem_iff_getElem?]
  simp only [positions,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨l,eq⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    rw [Finset.length_sort] at lt
    exact ⟨⟨l,lt.trans_le small⟩,eq⟩
  rintro ⟨j,h⟩
  exact ⟨_,h⟩

theorem Shared.short (same : Shared q xs label)
    (short : ∀ t ∈ xs, (maxima q t).card ≤ d) : Compact q (price q L d) xs := by
  refine ⟨fun t ↦ tag (label t) (positions q d t),fun t i ↦ i ∈ maxima q t,
    fun t _ ↦ maxima_roots q t,?_⟩
  intro a ha b hb eq
  obtain ⟨branch,slots⟩ := tag_inj eq
  have set : maxima q a = maxima q b := by
    ext i
    rw [mem_positions (short a ha),mem_positions (short b hb),slots]
  refine ⟨congrArg (fun s : Finset (Wide.Slot q) ↦ fun i ↦ i ∈ s) set,fun i mem ↦ same _ ha _ hb branch _ (mem_maxima.mp mem).1 ?_⟩
  exact (mem_maxima.mp (show i ∈ maxima q b by rwa [← set])).1

def Columns (q d : Nat) (xs : Set (Trace m)) (label : Trace m → Fin L) : Prop :=
  ∃ col : Trace m → Fin d → Finset (Wide.Slot q),
    (∀ t ∈ xs, ∀ i, Common.Targets (Common.all m) t.log i ↔ ∃ c, i ∈ col t c) ∧
    ∀ t ∈ xs, ∀ v ∈ xs, label t = label v → ∀ c,
      col t c ⊆ col v c ∨ col v c ⊆ col t c

theorem Shared.columns (same : Shared q xs label) (ok : Columns q d xs label) :
    Compact q (price q L d) xs := by
  obtain ⟨col,hit,nested⟩ := ok
  let sizes := fun t c ↦ (⟨(col t c).card,Nat.lt_succ_of_le
    (by simpa [Wide.Slot] using Finset.card_le_univ (col t c))⟩ : Fin (q+2))
  refine ⟨fun t ↦ tag (label t) (sizes t),fun t ↦ Common.Targets (Common.all m) t.log,
    fun t _ ↦ Roots.all _ t,?_⟩
  intro a ha b hb eq
  obtain ⟨branch,lengths⟩ := tag_inj eq
  have cols : col a = col b := by
    funext c
    have le : (col a c).card = (col b c).card := congrArg Fin.val (congrFun lengths c)
    rcases nested _ ha _ hb branch c with sub | sub
    · exact Finset.eq_of_subset_of_card_le sub le.ge
    exact (Finset.eq_of_subset_of_card_le sub le.le).symm
  have target (i : Wide.Slot q) :
      Common.Targets (Common.all m) a.log i ↔ Common.Targets (Common.all m) b.log i := by
    rw [hit _ ha,hit _ hb,cols]
  exact ⟨funext fun i ↦ propext (target i),fun i mem ↦ same _ ha _ hb branch _ mem
    ((target i).mp mem)⟩

theorem Shared.single (same : Shared q xs label)
    (nested : ∀ t ∈ xs, ∀ v ∈ xs, label t = label v →
      targets q t ⊆ targets q v ∨ targets q v ⊆ targets q t) :
    Compact q (L*(q+2)) xs := by
  have one : Columns q 1 xs label :=
    ⟨fun t _ ↦ targets q t,fun _ _ _ ↦ by simp only [mem_targets,exists_const],
      fun _ a _ b eq _ ↦ nested _ a _ b eq⟩
  simpa only [price,pow_one] using same.columns one

end Projection

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
