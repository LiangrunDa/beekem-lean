module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseLoad

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage

variable {P W α : Type} {Q M j : ℕ} {q : Fin Q} {f : Fin Q → Bool}

theorem bounded (born : lookup f j = some q) : 0 < j ∧ j ≤ Q := by
  have length : (Birth.issued f q.val).length ≤ q.val := by
    apply List.length_filter_le _ _ |>.trans
    rw [List.length_take]
    exact min_le_left ..
  rw [(lookup_iff.mp born).2]
  exact ⟨by omega,length.trans_lt q.isLt⟩

def get (xs : Array (Option α)) (i : ℕ) := xs[i]?.join

theorem get_write (xs : Array (Option α)) (i : ℕ) (x : α) (bounds : i < xs.size) :
    get (xs.setIfInBounds i (some x)) = Function.update (get xs) i (some x) := by
  funext j
  by_cases eq : i = j
  · subst j
    simp [get,bounds]
  simp [get,eq,Ne.symm eq]

structure Arrays (Q M : ℕ) (P W : Type) where
  nodes : Array (Option (Controller.Packet P W))
  tops : Array (Option (Controller.Packet P W))

namespace Arrays

def valid (t : Arrays Q M P W) := t.nodes.size = Q*(M+1) ∧ t.tops.size = Q+1

def blank (Q M : ℕ) (P W : Type) : Arrays Q M P W :=
  ⟨Array.replicate (Q*(M+1)) none,Array.replicate (Q+1) none⟩

def cache (t : Arrays Q M P W) : Cache Q M P W :=
  ⟨fun a ↦ get t.nodes a.val,get t.tops⟩

theorem valid_blank (Q M : ℕ) (P W : Type) : (blank Q M P W).valid := by simp [valid,blank]

def loadOne (t : Arrays Q M P W) (j : ℕ) (b : Fin Q) : Patch P W → Arrays Q M P W
  | [] => t
  | (o,v)::tail =>
    let s := loadOne t j b tail
    let ns := s.nodes
    let ts := s.tops
    if h : 0 < o ∧ o < M then
      ⟨ns.setIfInBounds (slot (M := M) b ⟨o,by omega⟩).val (some v),ts⟩
    else if o = M then ⟨ns,ts.setIfInBounds j (some v)⟩
    else ⟨ns,ts⟩

variable {t : Arrays Q M P W}

theorem loadOne_ok (ok : t.valid) (bounds : j ≤ Q) (q : Fin Q) (xs : Patch P W) :
    (loadOne t j q xs).valid ∧ (loadOne t j q xs).cache = store t.cache j q xs := by
  induction xs with
  | nil => exact ⟨ok,rfl⟩
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    obtain ⟨validTail,eq⟩ := ih
    rw [loadOne,store,← eq]
    let u := loadOne t j q xs
    obtain ⟨nd,tp⟩ := validTail
    by_cases h : 0 < o ∧ o < M
    · simp only [h]
      let a := slot q (⟨o,by omega⟩ : Fin (M+1))
      have room : a.val < u.nodes.size := a.isLt.trans_eq nd.symm
      refine ⟨by simp [valid,nd,tp],?_⟩
      dsimp only [cache]
      congr 1
      funext b
      change get (u.nodes.setIfInBounds a.val (some v)) b.val =
        Function.update (fun c : Addr Q M ↦ get u.nodes c.val) a (some v) b
      rw [get_write _ _ _ room]
      by_cases hb : b = a
      · subst b
        simp
      simp [hb,show b.val ≠ a.val from fun e ↦ hb (Fin.ext e)]
    simp only [h,↓reduceDIte]
    by_cases e : o = M
    · simp only [e,↓reduceIte]
      have room : j < u.tops.size := (Nat.lt_succ_of_le bounds).trans_eq tp.symm
      refine ⟨by simp [valid,nd,tp],?_⟩
      dsimp only [cache]
      rw [get_write _ _ _ room]
    simp only [e,↓reduceIte]
    exact ⟨⟨nd,tp⟩,trivial⟩

end Arrays
end BeeKEMVariants.Dynamic.D1Traverse
