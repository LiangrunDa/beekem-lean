module

public import Proofs.BeeKEMVariants.D1.Paths.ResetBuild
public import Proofs.BeeKEMVariants.D1.Paths.PathStation

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {α K : Type} {M Q i j k : ℕ} {xs : List ℕ} {t : Layout α}

structure Row (M : ℕ) (K : Type) where
  born : ℕ
  slot : ℕ
  owner : Fin M
  key : K

abbrev Reader (M : ℕ) (K : Type) := ℕ → Fin M × K

def row (read : Reader M K) (i j : ℕ) : Row M K :=
  let pair := read j
  ⟨j,i,pair.1,pair.2⟩

structure Leaves (α : Type) (M : ℕ) (K : Type) where
  front : List (Node α)
  rows : List (Row M K)
  reads : ℕ

def prepare (tag : ℕ ↪ α) (read : Reader M K) :
    ℕ → List ℕ → List (Node α) → Leaves α M K
  | _,[],acc => ⟨acc,[],0⟩
  | i,j::js,acc =>
    let r := row read i j
    let z := prepare tag read (i+1) js (.leaf (tag j)::acc)
    ⟨z.front,r::z.rows,z.reads+1⟩

variable (tag : ℕ ↪ α) (read : Reader M K)

theorem prepare_front (acc : List (Node α))
    (spec : ∀ k, (h : k < xs.length) → t (i+k) = .leaf (tag xs[k])) :
    (prepare tag read i xs acc).front = block t i xs.length ++ acc := by
  induction xs generalizing i acc with
  | nil => simp [prepare,block]
  | cons a as ih =>
    have first : t i = .leaf (tag a) := spec 0 (by simp)
    have tail (k : ℕ) (h : k < as.length) : t (i+1+k) = .leaf (tag as[k]) := by
      rw [show i+1+k = i+(k+1) by omega]
      exact spec (k+1) (by simpa)
    rw [prepare]
    dsimp only
    rw [ih _ tail,List.length_cons,block_snoc,List.append_assoc,first]
    rfl

theorem prepare_tally (i : ℕ) (xs : List ℕ) (acc : List (Node α)) :
    let p := prepare tag read i xs acc
    p.rows.map Row.born = xs ∧ p.reads = xs.length := by
  induction xs generalizing i acc with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨e,c⟩ := ih (i+1) (.leaf (tag j)::acc)
    simp only [prepare,List.map_cons,e,c,List.length_cons]
    exact ⟨rfl,trivial⟩

theorem prepare_mem (i : ℕ) (xs : List ℕ) (acc : List (Node α)) (r : Row M K) :
    r ∈ (prepare tag read i xs acc).rows ↔
      ∃ k, ∃ h : k < xs.length, r = row read (i+k) xs[k] := by
  induction xs generalizing i acc with
  | nil => simp [prepare]
  | cons j js ih =>
    simp only [prepare,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨k,h,rfl⟩)
      · exact ⟨0,by simp,rfl⟩
      refine ⟨k+1,by simpa,?_⟩
      rw [List.getElem_cons_succ,show i+1+k = i+(k+1) by omega]
    rintro ⟨_ | k,h,rfl⟩
    · exact .inl rfl
    refine .inr ⟨k,by simpa using h,?_⟩
    rw [List.getElem_cons_succ,show i+1+k = i+(k+1) by omega]

theorem all_front (nm : ℕ → α) (xs : List ℕ) :
    (prepare tag read xs.length xs []).front =
      block (Roster.rebuild tag nm xs) xs.length xs.length := by
  rw [prepare_front tag read (t := Roster.rebuild tag nm xs),List.append_nil]
  intro k h
  rw [rebuild_leaf tag nm (leaf_iff.mpr (by omega))]
  simp

theorem row_spec (nm : ℕ → α) (xs : List ℕ) (r : Row M K) :
    r ∈ (prepare tag read xs.length xs []).rows ↔
      r.slot ∈ leaves xs.length ∧ Roster.rebuild tag nm xs r.slot = .leaf (tag r.born) ∧
      r.owner = (read r.born).1 ∧ r.key = (read r.born).2 := by
  rw [prepare_mem]
  constructor
  · rintro ⟨k,h,rfl⟩
    have hit : xs.length+k ∈ leaves xs.length := leaf_iff.mpr (by omega)
    refine ⟨hit,?_,rfl,rfl⟩
    change Roster.rebuild tag nm xs (xs.length+k) = .leaf (tag xs[k])
    rw [rebuild_leaf tag nm hit]
    simp
  rintro ⟨h,he,own,key⟩
  rw [rebuild_leaf tag nm h,Node.leaf.injEq,EmbeddingLike.apply_eq_iff_eq] at he
  have b := leaf_iff.mp h
  refine ⟨r.slot-xs.length,by omega,?_⟩
  rw [he,Nat.add_sub_of_le b.1]
  cases r
  simp_all only [row]

end BeeKEMVariants.Dynamic.D1Reset
