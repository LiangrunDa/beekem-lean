module

public import Proofs.BeeKEM.Security.PhaseWindowCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

section

variable {U : Type} {qs : List (Query U)} {a b : U} {c d i j : Nat}

theorem count_positive (hit : Query.challenge a c i ∈ qs) : 0 < challengeCount qs := by
  induction qs with
  | nil => contradiction
  | cons y _ ih =>
    rw [challengeCount_cons]
    rcases List.mem_cons.mp hit with eq | tail
    · subst y
      rw [Query.isChallenge,ite_eq_left rfl]
      omega
    · exact (ih tail).trans_le (Nat.le_add_left _ _)

theorem unique_challenge (bound : challengeCount qs ≤ 1)
    (x : Query.challenge a c i ∈ qs) (y : Query.challenge b d j ∈ qs) :
    Query.challenge a c i = Query.challenge b d j := by
  induction qs with
  | nil => contradiction
  | cons z zs ih =>
    rw [challengeCount_cons] at bound
    rcases List.mem_cons.mp x with ex | hx <;> rcases List.mem_cons.mp y with ey | hy
    · exact ex.trans ey.symm
    · subst z
      have := count_positive hy
      rw [Query.isChallenge,ite_eq_left rfl] at bound
      omega
    · subst z
      have := count_positive hx
      rw [Query.isChallenge,ite_eq_left rfl] at bound
      omega
    · exact ih (by omega) hx hy

theorem mem_iff_single :
    Query.challenge a c i ∈ qs ↔ ∃ w < challengeCount qs, InWindow w (w+1) qs a c i := by
  constructor
  · intro hit
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hit
    refine ⟨challengeCount xs,?_,xs,ys,rfl,le_rfl,Nat.lt_succ_self _⟩
    have count : challengeCount (xs ++ Query.challenge a c i :: ys) =
        challengeCount xs + challengeCount (Query.challenge a c i :: ys) := by
      simp only [challengeCount,List.countP_append]
    rw [count]
    exact Nat.lt_add_of_pos_right (count_positive List.mem_cons_self)
  · rintro ⟨_,_,hit⟩
    exact hit.mem

end

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}

variable {qs : List (Query (User m))} {i j : Wide.Slot q}

theorem target.unique (short : hi-lo ≤ 1) (x : target lo hi use qs i)
    (y : target lo hi use qs j) : i = j := by
  obtain ⟨⟨_,_,_,hx⟩,_⟩ := (target_iff ..).mp x
  obtain ⟨⟨_,_,_,hy⟩,_⟩ := (target_iff ..).mp y
  have eq := unique_challenge ((window_count _ _ _).trans short) hx hy
  exact Fin.ext (Nat.succ.inj (Query.challenge.inj eq).2.2)

theorem target_single :
    Common.Targets use qs i ↔ ∃ w < challengeCount qs, target w (w+1) use qs i := by
  constructor
  · rintro ⟨⟨a,c,read,hit⟩,up⟩
    obtain ⟨w,le,ok⟩ := mem_iff_single.mp hit
    exact ⟨w,le,⟨a,c,read,ok⟩,up⟩
  · rintro ⟨_,_,hit⟩
    exact hit.original

def usable (k : Nat) (t : Transcript (User m)) (R : Mask m q) : Prop :=
  R.Rostered t.dag t.log ∧ R.OutsideWallet t.log k

def protects (k : Nat) (t : Transcript (User m)) (i : Wide.Slot q) (R : Mask m q) : Prop :=
  R.row i = true ∧ usable k t R

theorem single_cover_iff (short : hi-lo ≤ 1) (hit : target lo hi use t.log i) :
    cover lo hi use k t R ↔ protects k t i R := by
  refine ⟨fun ok ↦ ⟨ok.1 i hit,ok.2⟩, fun ok ↦ ⟨?_,ok.2⟩⟩
  intro j other
  rw [other.unique short hit]
  exact ok.1

theorem empty_cover_iff (empty : ∀ i : Wide.Slot q, ¬target lo hi use t.log i) :
    cover lo hi use k t R ↔ usable k t R :=
  ⟨fun ok ↦ ok.2,fun ok ↦ ⟨fun i hit ↦ (empty i hit).elim,ok⟩⟩

def Separate (C : Common.Menu m q L) (use : Common.Access m)
    (k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets use t.log i → ∃ r, protects k t i (C.mask r)

variable (C : Common.Menu m q L)

theorem single_chosen (short : hi-lo ≤ 1) (base : ∃ r, usable k t (C.mask r))
    (ok : Separate C use k t) : C.chosen k use (clip lo hi t) = true := by
  rw [chosen_iff]
  by_cases existsHit : ∃ i : Wide.Slot q, target lo hi use t.log i
  · obtain ⟨i,hit⟩ := existsHit
    obtain ⟨r,entry⟩ := ok i hit.original
    exact ⟨r,(single_cover_iff short hit).mpr entry⟩
  · obtain ⟨r,entry⟩ := base
    exact ⟨r,(empty_cover_iff (not_exists.mp existsHit)).mpr entry⟩

theorem separate_iff (base : ∃ r, usable k t (C.mask r)) :
    Separate C use k t ↔ ∀ w < challengeCount t.log,
      C.chosen k use (clip w (w+1) t) = true := by
  refine ⟨fun ok _ _ ↦ single_chosen C (by omega) base ok,?_⟩
  intro windows i hit
  obtain ⟨w,le,here⟩ := target_single.mp hit
  obtain ⟨r,ok⟩ := (chosen_iff C).mp (windows w le)
  exact ⟨r,(single_cover_iff (by omega) here).mp ok⟩

end Proofs.BeeKEM.Security.Live.Phase
