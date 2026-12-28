module

public import Proofs.BeeKEMVariants.D1.Index.PriceWidthRange

@[expose] public section

namespace BeeKEMVariants.Dynamic.PriceWidth

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {M Q T i d : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {α β γ A : Type}

theorem height_le (n : ℕ) : Nat.clog 2 (n+1) ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide))

theorem capacity_le (p b coeff : ℕ) (live : Bool) (group auth : Word)
    (early : i ≤ T) (room : d ≤ 2*M) :
    Meta.capacity M i p b coeff d live group auth ≤
      Meta.contextBits group auth + coeff*bound M T p b + payload p b d live :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (main p b live early room)) _) _

structure Posted (tr : Trace Q M α β γ A) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (T p b : ℕ) : Prop where
  actual : Meta.width (Meta.maxMain M q.val (payload p b (tr.frame q).dirty.card a.row.isSome)) ≤
    bound M T p b
  index : Meta.indexBits tr.anchor
    (Meta.record tr q a (payload p b (tr.frame q).dirty.card a.row.isSome)) ≤ bound M T p b
  localEdit : ∀ live, Meta.width (Meta.maxMain M q.val
    (payload p b (2*Nat.clog 2 ((tr.frame q).n+1)) live)) ≤ bound M T p b
  rebuild : ∀ live, Meta.width (Meta.maxMain M q.val
    (payload p b ((tr.frame q).n-1) live)) ≤ bound M T p b
  session : ∀ live, Meta.width (Meta.maxMain M q.val
    (payload p b (Nat.clog 2 (tr.frame q).n) live)) ≤ bound M T p b

variable (tr : Trace Q M α β γ A)

theorem posted_at (pub : tr.Posted q a) (early : q.val ≤ T) (p b : ℕ) :
    Posted tr q a T p b := by
  have names := (Meta.main_sizes tr pub).2
  have tree := (frame_cost tr pub).2.1
  have h := (height_le (tr.frame q).n).trans names
  have dirty : (tr.frame q).dirty.card ≤ 2*M := by omega
  have post := main p b a.row.isSome early dirty
  refine ⟨post,(Meta.index_upper tr pub _).trans post,?_,?_,?_⟩
  · exact fun live ↦ main p b live early (Nat.mul_le_mul_left 2 h)
  · exact fun live ↦ main p b live early (by omega)
  intro live
  have h' := (Nat.clog_mono_right 2 (Nat.le_succ (tr.frame q).n)).trans h
  exact main p b live early (by omega)

theorem posted (pub : tr.Posted q a) (p b : ℕ) :
    Posted tr q a (Q-1) p b :=
  posted_at tr pub (by omega) p b

theorem auxiliary (p b : ℕ) {n : ℕ} (last : n ≤ Q) {y : Fin M}
    {v : Head.Note (Fin M) Unit} (mem : v ∈ Meta.papers tr n y) (group auth : Word) :
    Meta.indexBits tr.anchor (Meta.attach (tr.base n).state v group auth).info ≤
      bound M (Q-1) p b :=
  (Meta.aux_upper tr last mem group auth).trans (aux M p b (by omega))

end BeeKEMVariants.Dynamic.PriceWidth
