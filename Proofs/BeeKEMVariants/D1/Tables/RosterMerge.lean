module

public import Proofs.BeeKEMVariants.D1.Tables.RosterChain

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {is : List Nat} {b : Batch M} {k : Key M}

namespace Batch

def first (b : Batch M) (idx : Range.Index) (xs : List (Key M)) :=
  cut true idx.n b.cap xs

def keep (b : Batch M) (idx : Range.Index) (xs : List (Key M)) :=
  (b.first idx xs).1.filter fun k ↦ decide (user k ∉ b.gone)

def extra (b : Batch M) (old : Fin M → Option Nat) :=
  (b.fresh.filter fun k ↦ ¬ (old (user k) = some (stamp k) ∧ b.allows k)).sort

def merge (b : Batch M) (idx : Range.Index) (old : Fin M → Option Nat)
    (xs : List (Key M)) :=
  (b.keep idx xs).merge (b.extra old) fun a c ↦ decide (a ≤ c)

theorem first_mem (rep : Range.Index.Represents g.dag g.event s idx) :
    k ∈ (b.first idx (rows g s)).1 ↔ k ∈ rows g s ∧ stamp k ≤ b.cap := by
  rw [first,rep.count,cut_mem]
  simp

theorem keep_mem (rep : Range.Index.Represents g.dag g.event s idx) :
    k ∈ b.keep idx (rows g s) ↔ k ∈ rows g s ∧ b.allows k := by
  rw [keep,List.mem_filter,first_mem rep,decide_eq_true_eq,allows,and_assoc]

theorem keep_sorted (b : Batch M) (idx : Range.Index) :
    (b.keep idx (rows g s)).Pairwise (· < ·) :=
  (cut_sorted _ _ _ (sorted g s)).filter _

theorem extra_mem : k ∈ b.extra (binding g s) ↔
    k ∈ b.fresh ∧ ¬ (k ∈ rows g s ∧ b.allows k) := by
  rw [extra,Finset.mem_sort,Finset.mem_filter,binding_at,key_user]

theorem extra_sorted (b : Batch M) (old : Fin M → Option Nat) :
    (b.extra old).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem extra_length (b : Batch M) (old : Fin M → Option Nat) :
    (b.extra old).length ≤ b.fresh.card := by
  rw [extra,Finset.length_sort]
  exact Finset.card_filter_le _ _

theorem merge_nodup (rep : Range.Index.Represents g.dag g.event s idx) (b : Batch M) :
    (b.merge idx (binding g s) (rows g s)).Nodup := by
  rw [merge,(List.merge_perm_append _).nodup_iff,List.nodup_append]
  refine ⟨(keep_sorted b idx).nodup,(extra_sorted b _).nodup,?_⟩
  rintro x left _ right rfl
  exact (extra_mem.mp right).2 ((keep_mem rep).mp left)

theorem merge_mem (rep : Range.Index.Represents g.dag g.event s idx) (b : Batch M) (k : Key M) :
    k ∈ b.merge idx (binding g s) (rows g s) ↔
      k ∈ rows g s ∧ b.allows k ∨ k ∈ b.fresh := by
  rw [merge,List.mem_merge,keep_mem rep,extra_mem]
  tauto

theorem merge_sorted (b : Batch M) (idx : Range.Index) :
    (b.merge idx (binding g s) (rows g s)).Pairwise (· ≤ ·) := by
  let f : Key M → Key M → Bool := fun x y ↦ decide (x ≤ y)
  have tr : ∀ i j k, f i j → f j k → f i k := by
    simp only [f,decide_eq_true_eq]
    exact fun _ _ _ ↦ le_trans
  have tot : ∀ i j, f i j || f j i := by
    simp only [f,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total
  have h₁ := (b.keep_sorted (g := g) (s := s) idx).imp (fun {_ _} lt ↦ lt.le)
  have h₂ := (b.extra_sorted (binding g s)).imp (fun {_ _} lt ↦ lt.le)
  simpa only [merge,f,decide_eq_true_eq] using
    (List.pairwise_merge (le := f) tr tot (b.keep idx (rows g s)) (b.extra (binding g s))
      (by simpa only [f,decide_eq_true_eq] using h₁)
      (by simpa only [f,decide_eq_true_eq] using h₂))

end Batch

theorem Chain.merge_eq (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    let b := prepare idx (drops g s) (packets g is)
    b.merge idx (binding g s) (rows g s) = rows g t := by
  intro b
  apply List.Perm.eq_of_pairwise' (b.merge_sorted idx)
    ((sorted g t).imp fun {_ _} lt ↦ lt.le)
  apply (List.perm_ext_iff_of_nodup (Batch.merge_nodup rep b) (sorted _ _).nodup).mpr
  intro k
  exact (Batch.merge_mem rep b k).trans (chain.key_iff rep k).symm

theorem Chain.listAt_eq (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    let as := packets g is
    let b := prepare idx (drops g s) as
    read (as.foldl rekey (last g s)) (b.merge idx (binding g s) (rows g s)) =
      Stage.listAt g t := by
  dsimp only
  rw [chain.merge_eq rep,(chain.metadata rep).1,read_rows]

theorem Chain.reads (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    let b := prepare idx (drops g s) (packets g is)
    let ys := b.first idx (rows g s)
    let n := (Roster.roster g t).card
    ys.1.length ≤ n + is.length ∧ ys.2 ≤ n + is.length + 1 ∧
      (b.extra (binding g s)).length ≤ is.length := by
  intro b ys n
  have size' : b.gone.card ≤ is.length ∧ b.fresh.card ≤ is.length := by
    simpa only [b,packets,List.length_map] using prepare_size idx (drops g s) (packets g is)
  have old {k} (mem : k ∈ ys.1.toFinset) : k ∈ rows g s ∧ stamp k ≤ b.cap :=
    (Batch.first_mem rep).mp (List.mem_toFinset.mp mem)
  have inj : Set.InjOn user (↑ys.1.toFinset : Set (Key M)) := by
    intro a ha c hc eq
    have stampA := ((rows_mem a).mp (old ha).1).2
    have stampC := ((rows_mem c).mp (old hc).1).2
    rw [eq] at stampA
    exact (key_eq_iff a (stamp c) (user c)).mpr ⟨stampA.symm.trans stampC,eq⟩
  have sub : ys.1.toFinset.image user ⊆ Roster.members g t ∪ b.gone := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    by_cases gone : user k ∈ b.gone
    · exact Finset.mem_union.mpr (.inr gone)
    have kept : k ∈ rows g t :=
      (chain.key_iff rep k).mpr (.inl ⟨(old hk).1,(old hk).2,gone⟩)
    exact Finset.mem_union.mpr (.inl (Roster.mem_members.mpr ((rows_mem k).mp kept).1))
  have nd : ys.1.Nodup := (cut_sorted true idx.n b.cap (sorted g s)).nodup
  have length : ys.1.length ≤ n + is.length := by
    have count := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [Finset.card_image_iff.mpr inj,List.toFinset_card_of_nodup nd,Roster.card_members] at count
    exact count.trans (Nat.add_le_add (Nat.le_refl _) size'.1)
  exact ⟨length,(cut_reads _ _ _ _).trans (Nat.succ_le_succ length),
    (b.extra_length _).trans size'.2⟩

end BeeKEMVariants.Dynamic.HotRoster
