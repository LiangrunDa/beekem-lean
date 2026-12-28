module

public import Proofs.BeeKEM.Security.GeneralHeaderRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog

open Header Select

variable {L : Type} [DecidableEq L] {P : Suite} {m q h op k : Nat}
  {g : DAG} {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}
  {x : Draw P m q h} {hh : 0 < h} {z : Tags L m q h} {read : L → P.PK}
  {M : Mask m q} {p : L}

def replaces (z : Tags L m q h) (M : Mask m q) (g : DAG)
    (qs : List (Query (User m))) : Bool :=
  let ms := replay z g qs (q+1)
  (Scan.updates qs).all fun e ↦ decide (0 < e.2 → M.row (Repeated.slot q e.2) = true →
    (rows (ms e.2)).all (fun ps ↦ ps.all (check M (P := labels L) z e.2)) = true)

theorem replaces_iff : replaces z M g qs = true ↔
    ∀ u op, Query.update u op ∈ qs → 0 < op → M.row (Repeated.slot q op) = true →
      ∀ ps ∈ peerRows z g qs op, ∀ p ∈ ps,
        ∃ a : Address m q h, old (Repeated.slot q op) a ∧ M.mark a = true ∧ z a = p := by
  unfold replaces
  rw [List.all_eq_true, Prod.forall]
  refine forall_congr' fun u ↦ forall_congr' fun i ↦ ?_
  rw [Scan.mem_updates]
  refine forall_congr' fun _ ↦ ?_
  rw [decide_eq_true_eq]
  refine forall_congr' fun _ ↦ forall_congr' fun selected ↦ ?_
  simp only [List.all_eq_true, peerRows, check, eligible_iff, Mask.allow, selected,
    Bool.not_true, Bool.false_or]

def retained (z : Tags L m q h) (M : Mask m q) (p : L) : Bool :=
  (List.ofFn (code m q h).symm).any fun a ↦ decide (M.mark a = false ∧ z a = p)

theorem retained_iff : retained z M p = true ↔
    ∃ a : Address m q h, M.mark a = false ∧ z a = p := by
  rw [retained, List.any_eq_true]
  constructor
  · rintro ⟨a, _, hit⟩
    exact ⟨a, of_decide_eq_true hit⟩
  · rintro ⟨a, hit⟩
    exact ⟨a, List.mem_ofFn.mpr ⟨code m q h a, Equiv.symm_apply_apply _ _⟩,
      decide_eq_true hit⟩

def returns (hh : 0 < h) (z : Tags L m q h) (M : Mask m q)
    (qs : List (Query (User m))) (k : Nat) : Bool :=
  Scan.walletFor (P := labels L) hh z (retained z M) qs k

def rule (hh : 0 < h) (z : Tags L m q h) (k : Nat) : Rule m q :=
  fun _ M g qs ↦ replaces z M g qs && returns hh z M qs k

namespace Matches

variable (matchLog : Matches hh x v g qs z read)
include matchLog

theorem sources : replaces z M g qs = true ↔ M.Sources x v := by
  rw [replaces_iff]
  constructor
  · intro ok op mem u τ sent marked t j lt b hb
    have up : Query.update u op ∈ qs := Roster.update_log.mp
      ((matchLog.log.records op (matchLog.log.positive _ mem) _).mpr
        ⟨mem, by rw [sent]; rfl⟩)
    obtain ⟨ps, found, eq⟩ := matchLog.layer mem sent lt
    rw [← eq] at hb
    obtain ⟨p, used, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, old, active, eq⟩ := ok _ _ up (matchLog.log.positive _ mem) marked ps
      (List.mem_of_getElem? found) p used
    exact ⟨a, old, active, (matchLog.value a).symm.trans (congrArg read eq)⟩
  · intro src u op up pos marked ps used p hp
    obtain ⟨mem, τ, sent⟩ := update_of_log matchLog.log pos up
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp used
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    rw [matchLog.length mem sent] at lt
    obtain ⟨as, idx, eq⟩ := matchLog.layer mem sent lt
    obtain rfl := Option.some.inj (idx.symm.trans found)
    obtain ⟨a, old, active, val⟩ := src _ mem _ _ sent marked j lt (read p)
      (by rw [← eq]; exact List.mem_map_of_mem hp)
    exact ⟨a, old, active, matchLog.inj ((matchLog.value a).trans val)⟩

theorem passed :
    replaces z M g qs = true ↔ Gate.Passed (check M (table x)) v :=
  matchLog.sources.trans (passed_iff_sources matchLog.allocated).symm

theorem recognized : retained z M p = true ↔ known (book M x) (read p) = true := by
  rw [retained_iff, known_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [← matchLog.value, matchLog.inj.eq_iff]

theorem wallet :
    returns hh z M qs k = true ↔ Scan.walletFor hh (table x) (known (book M x)) qs k = true := by
  simp only [returns, Scan.walletFor_iff, matchLog.recognized, matchLog.value]

end Matches
end Proofs.BeeKEM.Security.Live.Wide.HeaderLog
