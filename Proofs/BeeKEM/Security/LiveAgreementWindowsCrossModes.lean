module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossPast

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

open Phase.Traffic

namespace Causal

variable {a b : User m} {l : Wide.Slot q} {e : Nat} {P : Suite} {Ω : Type}
    {s : BeeKEM.Sample (User m) P}

open VCD.Input.Training

def agree (t v : Trace m) (i : Wide.Slot q) : Bool :=
  ((t.dag.atEvent (i.val+1)).sort (· ≤ ·)).all fun e ↦
    decide (t.dag.past e = v.dag.past e) &&
      decide (Roster.eventAt t.log e = Roster.eventAt v.log e)

theorem agree_iff : agree t v i = true ↔ Past t v i := by
  simp only [agree,List.all_eq_true,Finset.mem_sort,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨fun e he ↦ (h e he).1,fun e he ↦ (h e he).2⟩,
    fun h e he ↦ ⟨h.graph e he,h.event e he⟩⟩

theorem included (left : Exact t) (right : Exact v)
    (all : ∀ i ∈ maxima q t, i ∈ maxima q v ∧ Preserves t v i) :
    Neighborhood.Sub (Common.least q (Common.all m) t) (Common.least q (Common.all m) v) := by
  have move (a : Wide.Slot q) (goal : Common.Targets (Common.all m) t.log a) :
      ∃ i, Common.Targets (Common.all m) v.log i ∧
        RosterDepends t.dag t.log i a ∧ Preserves t v i := by
    obtain ⟨c,hit,link⟩ := (maxima_roots q t).covers a goal
    obtain ⟨other,saved⟩ := all _ hit
    exact ⟨c,(mem_maxima.mp other).1,link,saved⟩
  constructor
  · intro u sel
    obtain ⟨a,goal,b,path,init⟩ := Common.least_initial.mp sel
    obtain ⟨c,hit,link,saved⟩ := move _ goal
    exact Common.least_initial.mpr ⟨c,hit,saved.initial left right ⟨b,link.trans path,init⟩⟩
  intro j sel
  obtain ⟨a,goal,path⟩ := Common.least_row.mp sel
  obtain ⟨c,hit,link,saved⟩ := move _ goal
  exact Common.least_row.mpr ⟨c,hit,saved.path left right (link.trans path)⟩

abbrev Modes (m q L : Nat) := Wide.Slot q → Trace m → Fin L

def localPrice (q L d : Nat) := ((q+1)*L+1)^d

theorem local_poly {q L : Nat → Nat} (pq : PolyBound q) (pL : PolyBound L) (d : Nat) :
    PolyBound (fun z ↦ localPrice (q z) (L z) d) :=
  let one := PolyBound.const 1
  BatchFit.Many.Meter.pow_poly (((pq.add one).mul pL).add one) d

def keys (d : Nat) (label : Modes m q L) (t : Trace m) (r : Fin d) :
    Option (Wide.Slot q × Fin L) :=
  (finSuccEquiv (q+1) (positions q d t r)).map fun i ↦ (i,label i t)

theorem mem_keys (tag : Modes m q L) (few : (maxima q t).card ≤ d) {p : Fin L} :
    (∃ r, keys d tag t r = some (i,p)) ↔ i ∈ maxima q t ∧ tag i t = p := by
  rw [mem_positions few]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,hp⟩ := Prod.mk.inj eq
    exact ⟨⟨r,hj⟩,hp⟩
  rintro ⟨⟨r,h⟩,rfl⟩
  exact ⟨r,Option.map_eq_some_iff.mpr ⟨_,h,rfl⟩⟩

structure Bounded (q d L : Nat) (xs : Set (Trace m)) : Prop where
  few : ∀ t ∈ xs, (maxima q t).card ≤ d
  group : ∃ tag : Modes m q L,
    ∀ t ∈ xs, ∀ v ∈ xs, ∀ i ∈ maxima q t, i ∈ maxima q v → tag i t = tag i v →
      Preserves t v i

theorem Bounded.of_past (real : ∀ t ∈ xs, Ground t)
    (few : ∀ t ∈ xs, (maxima q t).card ≤ d) (tag : Modes m q L)
    (same : ∀ t ∈ xs, ∀ v ∈ xs, ∀ i ∈ maxima q t, i ∈ maxima q v → tag i t = tag i v →
      Past t v i) :
    Bounded q d L xs :=
  ⟨few,tag,fun _ ha _ hc s left right eq ↦
    (same _ ha _ hc s left right eq).preserves (real _ ha) (real _ hc)⟩

theorem Bounded.sub {ys : Set (Trace m)} (ok : Bounded q d L xs) (sub : ys ⊆ xs) :
    Bounded q d L ys := by
  obtain ⟨tag,same⟩ := ok.group
  exact ⟨fun _ h ↦ ok.few _ (sub h),tag,fun _ ha _ hb ↦ same _ (sub ha) _ (sub hb)⟩

theorem Bounded.sparse (ok : Bounded q d L xs) (real : ∀ t ∈ xs, Exact t)
    (F : Feature m q W) (k : Nat) : VCD.Input.sparse F k xs (localPrice q L d) := by
  obtain ⟨tag,same⟩ := ok.group
  have le (a) (ha : a ∈ xs) (b) (hb : b ∈ xs) (eq : keys d tag a = keys d tag b) :
      Neighborhood.Sub (Common.least q (Common.all m) a) (Common.least q (Common.all m) b) := by
    apply included (real _ ha) (real _ hb)
    intro l mem
    have marked := (mem_keys tag (ok.few a ha)).mpr ⟨mem,rfl⟩
    rw [eq] at marked
    obtain ⟨other,matching⟩ := (mem_keys tag (ok.few b hb)).mp marked
    exact ⟨other,same _ ha _ hb _ mem other matching.symm⟩
  let labels := Fin d → Option (Wide.Slot q × Fin L)
  have count : Fintype.card labels = localPrice q L d := by
    simp only [labels,Wide.Slot,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
      Fintype.card_fin,localPrice]
  rw [← count]
  apply Projection.sparse F k (keys d tag)
  intro a ha b hb eq
  have left := le _ ha _ hb eq
  have right := le _ hb _ ha eq.symm
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  exact ⟨funext fun u ↦ Bool.eq_iff_iff.mpr ⟨left.1 u,right.1 u⟩,
    funext fun j ↦ Bool.eq_iff_iff.mpr ⟨left.2 j,right.2 j⟩⟩

theorem Bounded.width (ok : Bounded q d L xs) (real : ∀ t ∈ xs, Exact t)
    (k : Nat) (Y : Fin n → Trace m) (sub : Set.range Y ⊆ xs) :
    Panel.width q k Y ≤ localPrice q L d :=
  (Panel.compares q k Y).lower (Panel.drawn q k Y)
    ((ok.sub sub).sparse (fun _ h ↦ real _ (sub h)) (VCD.Input.Ordinary.observation m q) k)

end Causal
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
