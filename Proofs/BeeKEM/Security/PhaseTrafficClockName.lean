module

public import Proofs.BeeKEM.Security.PhaseTrafficClockMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {W : Nat} {F : Feature m q W}

def Stable (F : Feature m q W) : Prop :=
  ∀ i qs ys, List.Forall₂ Weakens qs ys → F.get i qs = F.get i ys

def label (F : Feature m q W) (t : Trace m) (i : Wide.Slot q) :=
  F.get i (throughRow i t.log)

theorem Stable.label_eq (stable : Stable F) (weak : List.Forall₂ Weakens t.log w.log) :
    label F t i = label F w i :=
  stable i _ _ (Polar.Stagger.through weak)

def Distinct (F : Feature m q W) (t : Trace m) : Prop :=
  ∀ i j, IsUpdate t.log (i.val+1) → IsUpdate t.log (j.val+1) →
    label F t i = label F t j → i = j

abbrev Entry (m W : Nat) := User m ⊕ Fin W
abbrev Diagram (m W : Nat) := Fin W → Fin W → Entry m W → Prop

def immediate (F : Feature m q W) (t : Trace m) (j : Wide.Slot q) : Entry m W → Prop
  | .inl x => RosterInitial t.dag t.log j x
  | .inr n => ∃ i, RosterRow t.dag t.log j i ∧ label F t i = n

def Describes (F : Feature m q W) (C : Diagram m W) (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ j, RosterDepends t.dag t.log i j →
    ∀ p, immediate F t j p ↔ C (label F t i) (label F t j) p

variable {C : Diagram m W}

structure Paired (F : Feature m q W) (C : Diagram m W)
    (t w : Trace m) (i j : Wide.Slot q) : Prop where
  same : label F t i = label F w j
  first : Describes F C t i
  second : Describes F C w j

theorem Paired.step (h : Paired F C t w i j)
    (l : RosterDepends t.dag t.log i a) (r : RosterDepends w.dag w.log j b)
    (eq : label F t a = label F w b) (p : Entry m W) :
    immediate F t a p ↔ immediate F w b p := by
  rw [h.first _ l,h.second _ r,h.same,eq]

theorem Paired.lift (h : Paired F C t w i j) (path : RosterDepends t.dag t.log i a) :
    ∃ b, RosterDepends w.dag w.log j b ∧ label F t a = label F w b := by
  induction path with
  | refl => exact ⟨j,.refl,h.same⟩
  | @tail u v p step ih =>
    obtain ⟨b,dep,eq⟩ := ih
    obtain ⟨c,edge,same⟩ := (h.step p dep eq (.inr (label F t v))).mp ⟨v,step,rfl⟩
    exact ⟨c,dep.tail edge,same.symm⟩

theorem Paired.needs (h : Paired F C t w i j) (need : RosterNeeds t.dag t.log i x) :
    RosterNeeds w.dag w.log j x := by
  obtain ⟨a,dep,hx⟩ := need
  obtain ⟨b,path,same⟩ := h.lift dep
  exact ⟨b,path,(h.step dep path same (.inl x)).mp hx⟩

def group (F : Feature m q W) (t : Trace m) : Fin (W+1) :=
  Learning.Teach.Meter.Group.index ((Learning.Teach.Meter.Group.target q t).map (label F t))

theorem group_hit (quiet : Alone q t) (hit : Targets (Common.all m) t.log i) :
    group F t = (label F t i).succ := by
  rw [group,located hit quiet]
  rfl

def rule (F : Feature m q W) : Shard.Rule m q (W+1) W :=
  ⟨Nat.succ_pos _,F,group F⟩

structure Normal (F : Feature m q W) (C : Diagram m W) (t : Trace m) : Prop where
  alone : Alone q t
  unique : Distinct F t
  records : ∀ i : Wide.Slot q, Targets (Common.all m) t.log i → Describes F C t i

theorem Normal.paired (left : Normal F C t) (right : Normal F C w)
    (eq : group F t = group F w) (hit : Targets (Common.all m) t.log i) :
    ∃ j : Wide.Slot q, Targets (Common.all m) w.log j ∧ Paired F C t w i j := by
  rw [group_hit left.alone hit,group] at eq
  cases found : Learning.Teach.Meter.Group.target q w with
  | none =>
    rw [found] at eq
    exact (Fin.succ_ne_zero _ eq).elim
  | some j =>
    have target := Learning.Teach.Meter.Group.found found
    rw [found] at eq
    exact ⟨j,target,Fin.succ_injective _ eq,left.records _ hit,right.records _ target⟩

theorem reached (hit : Targets (Common.all m) t.log i)
    (path : RosterDepends t.dag t.log i a) : IsUpdate t.log (a.val+1) :=
  Bands.Mirror.active_least _ (Common.least_row.mpr ⟨i,hit,path⟩)

open Pack.Labeling (Limits permitted_initial permitted_row)

theorem Normal.separate (left : Normal F C t) (right : Normal F C w)
    (eq : group F t = group F w) (possible : Filtered.possible q k w = true)
    (c : Neighborhood.Coord m q) : clash F k w t c = false := by
  have ok := Scan.outsideWallet_iff.mp (show Scan.outsideWallet
    (Common.least q (Common.all m) w) w.log k = true from possible)
  simp only [clash,Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,Bool.not_eq_false',beq_iff_eq]
  cases c with
  | inl x =>
    intro need _
    obtain ⟨i,hit,h⟩ := Common.least_initial.mp need
    obtain ⟨j,other,pair⟩ := left.paired right eq hit
    exact permitted_initial.mpr fun z leak ↦
      (ok x z leak).1 (Common.least_initial.mpr ⟨j,other,pair.needs h⟩)
  | inr a =>
    intro need labelEq
    obtain ⟨i,hit,path⟩ := Common.least_row.mp need
    obtain ⟨j,other,pair⟩ := left.paired right eq hit
    obtain ⟨b,dep,same⟩ := pair.lift path
    simp only [tag,Learning.Joint.limits,Limits.atSite,Pack.Labeling.siteOf,
      Feature.cut,Feature.unpack_key,Option.some.injEq] at labelEq
    apply permitted_row.mpr
    intro x z leak seen up
    obtain rfl := right.unique _ _ (reached other dep) ⟨x,up⟩ (same.symm.trans labelEq)
    exact (ok x z leak).2 _ (Common.least_row.mpr ⟨j,other,dep⟩) seen up

theorem Normal.compatible (left : Normal F C t) (right : Normal F C w)
    (eq : group F t = group F w) (pt : Filtered.possible q k t = true)
    (pw : Filtered.possible q k w = true) : edge F k t w = false := by
  simp only [edge,List.any_eq_false,Pack.Labeling.mem_coords,true_implies,
    Bool.not_eq_true,Bool.or_eq_false_iff]
  exact fun c ↦ ⟨right.separate left eq.symm pt c,left.separate right eq pw c⟩

theorem buckets {pool : Set (Trace m)} {C : Fin (r+2) → Diagram m W}
    (ok : ∀ t ∈ pool, ∃ a, Normal F (C a) t)
    (possible : ∀ t ∈ pool, Filtered.possible q k t = true) :
    Shard.Buckets (rule F) k (r+2) pool := by
  choose c reg using fun t : pool ↦ ok t t.2
  refine Shard.buckets_iff.mpr ⟨c,?_⟩
  intro a b same hit eq
  have left := reg a
  rw [eq] at left
  have good := left.compatible (reg b) same (possible a a.2) (possible b b.2)
  exact Bool.false_ne_true (good.symm.trans hit)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
