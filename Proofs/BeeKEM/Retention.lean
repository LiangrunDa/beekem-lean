module

public import Proofs.BeeKEM.Origin

@[expose] public section

namespace Proofs.BeeKEM

theorem mem_newest {s : View} {n k : Nat} (hn : n ∈ s) :
    n ∈ (s.sort (· ≥ ·)).take k ↔ (s.filter (n < ·)).card < k := by
  let l := s.sort (· ≥ ·)
  have sorted : l.Pairwise (· ≥ ·) := s.pairwise_sort _
  have nd : (l.take k).Nodup := (s.sort_nodup (· ≥ ·)).take
  have len : (l.take k).toFinset.card = min k l.length := by
    rw [List.toFinset_card_of_nodup nd, List.length_take]
  have mem : n ∈ l := (Finset.mem_sort _).mpr hn
  constructor
  · intro h
    have sub : s.filter (n < ·) ⊂ (l.take k).toFinset := by
      refine ⟨?_, fun he ↦ lt_irrefl n (Finset.mem_filter.mp (he (List.mem_toFinset.mpr h))).2⟩
      intro i hi
      obtain ⟨his, hni⟩ := Finset.mem_filter.mp hi
      have hil : i ∈ l := (Finset.mem_sort _).mpr his
      rw [← List.take_append_drop k l, List.mem_append] at hil
      apply List.mem_toFinset.mpr
      exact hil.resolve_right fun hid ↦ hni.not_ge (sorted.rel_of_mem_take_of_mem_drop h hid)
    exact (Finset.card_lt_card sub).trans_le (len.trans_le (min_le_left _ _))
  · intro h
    by_contra hn'
    have hd : n ∈ l.drop k := by
      rw [← List.take_append_drop k l, List.mem_append] at mem
      exact mem.resolve_left hn'
    have kl : k ≤ l.length := by
      by_contra! hkl
      simp [List.drop_eq_nil_of_le hkl.le] at hd
    have sub : (l.take k).toFinset ⊆ s.filter (n < ·) := by
      intro i hi
      have hit := List.mem_toFinset.mp hi
      have hi' : i ∈ l := List.mem_of_mem_take hit
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sort _).mp hi', ?_⟩
      exact lt_of_le_of_ne (sorted.rel_of_mem_take_of_mem_drop hit hd) fun e ↦ hn' (e ▸ hit)
    exact h.not_ge ((len.trans (min_eq_left kl)).symm.trans_le (Finset.card_le_card sub))

inductive Retention where
  | all
  | last (k : Nat)

def Retention.keep (r : Retention) (s : View) : List Nat :=
  match r with
  | .all => s.sort (· ≥ ·)
  | .last k => (s.sort (· ≥ ·)).take k

namespace Network

variable {U : Type} [DecidableEq U] {P : Suite} (N : Network U P)

def personal (x : U) : Nat → Option P.PK
  | 0 => if x = N.creator then some N.initial else none
  | j + 1 =>
    (N.msg j).fresh.bind fun pair ↦ if pair.1 = x then some pair.2 else none

def issued (s : View) (x : U) : View :=
  (insert 0 (s.image Nat.succ)).filter fun j ↦ (N.personal x j).isSome

def archive (s : View) (x : U) (r : Retention) : List P.PK :=
  (r.keep (N.issued s x)).filterMap (N.personal x)

def wallet (K : Keys P) (s : View) (x : U) (r : Retention) : List (P.PK × P.SK) :=
  (N.archive s x r).map fun p ↦ (p, K.sk p)

def recover (s : View) (i : Nat) (x : U) (localKeys : List (P.PK × P.SK)) : Option P.SK :=
  let t := N.historical s i
  (t.key x).bind fun p ↦ (localKeys.lookup p).bind (t.decryptSecret x)

variable {N} {K : Keys P} {s a : View} {i j k n : Nat} {x : U} {p : P.PK}

theorem issued_origin (h : N.Origin a x p n) (sub : a ⊆ s) :
    ∃ b ∈ N.issued s x, n ≤ b ∧ N.personal x b = some p := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, le, fresh⟩
  · exact ⟨0, by simp [issued, personal], le_rfl, by simp [personal]⟩
  · have he : N.personal x (i+1) = some p := by simp [personal, fresh]
    exact ⟨i + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (sub hi)), by simp [he]⟩, le, he⟩

theorem archived_all (h : N.Origin a x p n) (sub : a ⊆ s) : p ∈ N.archive s x .all := by
  obtain ⟨b, hb, _, he⟩ := issued_origin h sub
  exact List.mem_filterMap.mpr ⟨b, (Finset.mem_sort _).mpr hb, he⟩

theorem archived_last (h : N.Origin a x p n) (sub : a ⊆ s)
    (recent : ((N.issued s x).filter (n < ·)).card < k) :
    p ∈ N.archive s x (.last k) := by
  obtain ⟨b, hb, le, he⟩ := issued_origin h sub
  have ss : (N.issued s x).filter (b < ·) ⊆ (N.issued s x).filter (n < ·) :=
    fun _ hi ↦ (Finset.mem_filter.mp hi).elim fun h₁ h₂ ↦
      Finset.mem_filter.mpr ⟨h₁, le.trans_lt h₂⟩
  exact List.mem_filterMap.mpr
    ⟨b, (mem_newest hb).mpr ((Finset.card_le_card ss).trans_lt recent), he⟩

omit [DecidableEq U] in
theorem lookup_keys {ps : List P.PK} (h : p ∈ ps) :
    (ps.map fun q ↦ (q, K.sk q)).lookup p = some (K.sk p) := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    by_cases he : p = q
    · subst q
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, ih (by simpa [he] using h)]

theorem recover_of_mem {r : Retention} (hv : (N.historical s i).Valid K)
    (hp : (N.historical s i).key x = some p) (hm : p ∈ N.archive s x r) :
    N.recover s i x (N.wallet K s x r) = (N.historical s i).secret K := by
  simp [recover, hp, wallet, lookup_keys hm, Tree.decrypt_correct hv hp]

end Network
end Proofs.BeeKEM
