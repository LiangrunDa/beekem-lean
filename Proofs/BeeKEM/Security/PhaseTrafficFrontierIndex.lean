module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

def groups (m q r : Nat) : Nat := (q+2)*((m+1)*(q+2))^r

theorem positive (m q r : Nat) : 0 < groups m q r := by
  unfold groups
  positivity

abbrev Table (m q r : Nat) := Fin (q+2) × (Fin r → User m × Fin (q+2))

def encode (c : Table m q r) : Fin (groups m q r) :=
  finProdFinEquiv (c.1,finFunctionFinEquiv (fun l ↦ finProdFinEquiv (c.2 l)))

def decode (idx : Fin (groups m q r)) : Table m q r :=
  let head : Fin (q+2) × Fin (((m+1)*(q+2))^r) := finProdFinEquiv.symm idx
  ⟨head.1,fun l ↦ finProdFinEquiv.symm (finFunctionFinEquiv.symm head.2 l)⟩

theorem decode_encode (c : Table m q r) : decode (encode c) = c := by
  simp only [decode,encode,Equiv.symm_apply_apply]

def PermitAt (c : Table m q r) (x : User m) (j : Nat) : Prop :=
  ∀ l, (c.2 l).1 = x → j ≤ (c.2 l).2.val

def Few (r q : Nat) (t : Transcript (User m)) : Prop :=
  ∃ owners : Fin r → User m, ∀ x s, Query.compromise x s ∈ t.log →
    ∀ j ∈ s, Query.update x j ∈ t.log → j ≤ last q t → ¬ Accounted t x s j →
      x ∈ Set.range owners

def pick (q : Nat) (t : Transcript (User m)) (owners : Fin r → User m) : Table m q r :=
  ⟨⟨last q t, Nat.lt_succ_of_le (last_bound q t)⟩,fun l ↦
    let u := owners l
    (u,⟨limit q t u, Nat.lt_succ_of_le ((limit_le q t u).trans (last_bound q t))⟩)⟩

structure Suitable (t : Transcript (User m)) (c : Table m q r) : Prop where
  top : c.1.val = last q t
  retain : ∀ x j, Query.update x j ∈ t.log → j ∈ region q t → PermitAt c x j
  safe : ∀ x s, Query.compromise x s ∈ t.log → ∀ j ∈ s,
    Query.update x j ∈ t.log → j ≤ c.1.val → PermitAt c x j → Accounted t x s j

theorem Few.select (few : Few r q t) (log : EntryLog t.dag t.log) (ready : Ready q t) :
    ∃ idx : Fin (groups m q r), Suitable t (decode idx) := by
  obtain ⟨owners,all⟩ := few
  refine ⟨encode (pick q t owners),?_⟩
  rw [decode_encode]
  refine ⟨rfl,?_,?_⟩
  · intro u j rot mem l same
    change owners l = u at same
    subst u
    exact at_most mem rot
  intro u v leak j mem rot small allowed
  by_contra none
  obtain ⟨l,rfl⟩ := all u v leak j mem rot small none
  have earlier := in_limit log (log.positive _ _ leak _ mem) rot (allowed l rfl)
  exact none (ready.rows _ _ leak _ earlier mem rot)

theorem Few.members (s : Finset (User m)) (bound : s.card ≤ r)
    (exposed : ∀ x v, Query.compromise x v ∈ t.log → ∀ j ∈ v,
      Query.update x j ∈ t.log → j ≤ last q t → ¬ Accounted t x v j → x ∈ s) :
    Few r q t := by
  let code := s.equivFin
  let owner : Fin r → User m := fun j ↦ if lt : j.val < s.card then (code.symm ⟨j.val,lt⟩).val
    else 0
  refine ⟨owner,?_⟩
  intro u v leak j mem rot small miss
  let z : s := ⟨u,exposed _ _ leak _ mem rot small miss⟩
  let i := code z
  refine ⟨⟨i.val,i.isLt.trans_le bound⟩,?_⟩
  change (if lt : i.val < s.card then (code.symm ⟨i.val,lt⟩).val else 0) = u
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val (code.symm_apply_apply z)

theorem Few.all (q : Nat) (t : Transcript (User m)) : Few (m+1) q t :=
  ⟨id, fun x _ _ _ _ _ _ _ ↦ ⟨x,rfl⟩⟩

def users (qs : List (Query (User m))) : Finset (User m) :=
  ((Scan.leaks qs).map Prod.fst).toFinset

theorem Few.leaks (bound : (users t.log).card ≤ r) (q : Nat) : Few r q t :=
  .members _ bound fun _ _ leak _ _ _ _ _ ↦
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,Scan.mem_leaks.mpr leak,rfl⟩)

theorem Few.none
    (later : ∀ x v, Query.compromise x v ∈ t.log → ∀ j ∈ v,
      Query.update x j ∈ t.log → j ≤ last q t → Through t.log v j) :
    Few 0 q t :=
  ⟨Fin.elim0, fun x v leak j mem rot small miss ↦
    (miss (.inr (later x v leak j mem rot small))).elim⟩

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
