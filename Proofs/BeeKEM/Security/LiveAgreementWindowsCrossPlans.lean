module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossJournal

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

namespace Script

open Phase.Learning.BatchFit

structure Table (m q B : Nat) where
  rows : Vector (Vector (Option (List (Query (User m)))) (q+1)) B

namespace Table

variable (T : Table m q B) {c : Fin B}

def atRow (c : Fin B) (i : Wide.Slot q) := T.rows[c.val][i.val]

def active (c : Fin B) (i : Wide.Slot q) := (T.atRow c i).isSome = true

def Small : Prop := ∀ c i qs, T.atRow c i = some qs →
  qs.length ≤ q+1 ∧ Journal.key qs = qs

structure Matches (c : Fin B) (t : Trace m) : Prop where
  roots : Roots (Common.all m) t (T.active c)
  agrees : ∀ i, T.active c i → T.atRow c i = some (Journal.word i t)

def Includes (xs : Set (Trace m)) : Prop := ∀ t ∈ xs, ∃ c, T.Matches c t

def bit (c : Fin B) (read : Mask m q → Bool) : Bool :=
  (List.finRange (q+1)).any fun i ↦ (T.atRow c i).any fun qs ↦ read (mask i qs)

def demand (c : Fin B) : Mask m q :=
  ⟨fun a ↦ T.bit c (fun M ↦ M.initial a),fun a ↦ T.bit c (fun M ↦ M.row a)⟩

def online : Online m q B :=
  ⟨fun c ↦ (T.demand c).initial,fun c i _ ↦ (T.demand c).row i⟩

variable {T}

theorem Matches.bit_iff (ok : T.Matches c t) (real : Replayed t) (read : Mask m q → Bool) :
    T.bit c read = true ↔ ∃ i, T.active c i ∧ read (rosterLeast t.dag t.log i) = true := by
  simp only [bit,List.any_eq_true,List.mem_finRange,true_and]
  refine exists_congr fun i ↦ ?_
  by_cases hit : T.active c i
  · rw [ok.agrees i hit,Option.any_some,mask_word real,and_iff_right hit]
  have off : T.atRow c i = none := Option.not_isSome_iff_eq_none.mp hit
  simp [off,hit]

theorem Matches.eq (ok : T.Matches c t) (real : Replayed t) :
    T.demand c = Common.least q (Common.all m) t := by
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  constructor
  · change (T.demand c).initial = (Common.least q (Common.all m) t).initial
    funext a
    rw [Bool.eq_iff_iff,Common.least_initial,demand,ok.bit_iff real]
    simp only [rosterLeast_initial]
    constructor
    · rintro ⟨i,hit,need⟩
      exact ⟨i,ok.roots.target i hit,need⟩
    rintro ⟨j,goal,b,path,last⟩
    obtain ⟨i,hit,older⟩ := ok.roots.covers j goal
    exact ⟨i,hit,b,older.trans path,last⟩
  change (T.demand c).row = (Common.least q (Common.all m) t).row
  funext j
  rw [Bool.eq_iff_iff,Common.least_row,demand,ok.bit_iff real]
  simp only [rosterLeast_row]
  constructor
  · rintro ⟨i,hit,path⟩
    exact ⟨i,ok.roots.target i hit,path⟩
  rintro ⟨a,goal,path⟩
  obtain ⟨i,hit,older⟩ := ok.roots.covers a goal
  exact ⟨i,hit,older.trans path⟩

theorem Matches.between (ok : T.Matches c t) (real : Replayed t)
    (clear : Common.clear q (Common.all m) k t = true) (F : Feature m q W) :
    Prune.Between F k T.online c t := by
  apply Prune.of_valid
  change Common.ValidMask (Common.all m) k t (T.demand c)
  rw [ok.eq real]
  exact Common.exists_valid_iff_least.mp (Common.clear_iff.mp clear)

theorem Includes.compact (ok : T.Includes xs) (pos : 0 < B) : Compact q B xs := by
  classical
  let cap : Trace m → Fin B := fun t ↦
    if h : t ∈ xs then Classical.choose (ok t h) else ⟨0,pos⟩
  have fit (t) (mem : t ∈ xs) : T.Matches (cap t) t := by
    simp only [cap,dite_eq_left mem]
    exact Classical.choose_spec (ok t mem)
  refine ⟨cap,fun t ↦ T.active (cap t),fun t h ↦ (fit t h).roots,?_⟩
  intro u hu v hv eq
  refine ⟨congrArg T.active eq,fun i hi ↦ ?_⟩
  have left := (fit u hu).agrees i hi
  rw [eq] at left
  exact Option.some.inj (left.symm.trans ((fit v hv).agrees i (eq ▸ hi)))

end Table

def table (source : Fin B → Wide.Slot q → Option (List (Query (User m)))) : Table m q B :=
  ⟨Vector.ofFn fun c ↦ Vector.ofFn (source c)⟩

@[simp] theorem table_at (source : Fin B → Wide.Slot q → Option (List (Query (User m))))
    (c : Fin B) (i : Wide.Slot q) : (table source).atRow c i = source c i := by
  simp only [Table.atRow,table,Vector.getElem_ofFn,Fin.eta]

end Script

theorem Compact.table (ok : Compact q B xs) (len : ∀ t ∈ xs, t.log.length ≤ q+1) :
    ∃ T : Script.Table m q B, T.Small ∧ T.Includes xs := by
  classical
  obtain ⟨tag,kept,valid,same⟩ := ok
  let supports (c : Fin B) (i : Wide.Slot q) :=
    ∃ t ∈ xs, tag t = c ∧ kept t i
  let source (c : Fin B) (i : Wide.Slot q) :=
    if h : supports c i then some (Journal.word i (Classical.choose h)) else none
  refine ⟨Script.table source,?_,?_⟩
  · intro c i qs get
    rw [Script.table_at] at get
    simp only [source] at get
    split at get
    · rename_i h
      obtain rfl := Option.some.inj get
      exact ⟨(List.length_filter_le _ _).trans ((through_length _ _).trans
        (len _ (Classical.choose_spec h).1)),Script.key_twice _⟩
    contradiction
  intro t ht
  have agrees (i) (yes : kept t i) :
      (Script.table source).atRow (tag t) i = some (Journal.word i t) := by
    have h : supports (tag t) i := ⟨t,ht,rfl,yes⟩
    simp only [Script.table_at,source,dite_eq_left h]
    obtain ⟨mem,hc,hit⟩ := Classical.choose_spec h
    exact congrArg some ((same _ mem _ ht hc).2 i hit)
  have active : (Script.table source).active (tag t) = kept t := by
    funext i
    apply propext
    constructor
    · intro h
      simp only [Script.Table.active,Script.table_at,source] at h
      split at h
      · rename_i existsT
        obtain ⟨mem,hc,hit⟩ := Classical.choose_spec existsT
        exact ((same _ mem _ ht hc).1 ▸ hit)
      contradiction
    exact fun yes ↦ by simp only [Script.Table.active,agrees _ yes,Option.isSome_some]
  refine ⟨tag t,?_,?_⟩
  · rw [active]
    exact valid _ ht
  rw [active]
  exact agrees

theorem compact_iff {B : Nat} (pos : 0 < B) (len : ∀ t ∈ xs, t.log.length ≤ q+1) :
    Compact q B xs ↔ ∃ T : Script.Table m q B, T.Small ∧ T.Includes xs :=
  ⟨fun ok ↦ ok.table len,fun ⟨_,_,ok⟩ ↦ ok.compact pos⟩

end Projection

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
