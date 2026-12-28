module

public import Proofs.BeeKEM.PPT.Frontier.CopyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret

variable {P : Suite} {M N : Nat} {Ω : Type} {D : Data (User M) Ω P N}
    {s : Live.State (User M) Ω P} {k : Nat} {x : User M} {p : P.PK}

private theorem message_iff (D : Data (User M) Ω P N) (s : Live.State (User M) Ω P)
    (k : Nat) (x : User M) (i : Nat) (a : Message (User M) P) :
    (∃ v ∈ (D.snapshot s k x).messages, v.id = i ∧ v.msg = a) ↔
      i ∈ s.inbox x ∧ (D.sample s).net.msg i = a := by
  rcases s with ⟨seed,_ | g⟩
  · simp [Data.snapshot,Live.State.inbox]
  change (∃ v ∈ g.history x, v.id = i ∧ v.msg = a) ↔
    i ∈ g.inbox x ∧ g.whole.net.msg i = a
  constructor
  · rintro ⟨v,hv,id,msg⟩
    obtain ⟨l,mem,rfl⟩ := (g.mem_history x v).mp hv
    change l = i at id
    subst i
    exact ⟨mem,msg⟩
  exact fun h ↦ ⟨g.entry i,(g.mem_history x _).mpr ⟨i,h.1,rfl⟩,rfl,h.2⟩

private theorem update_key (src : D.Sourced s) {v : Live.Entry (User M) P}
    (mem : v ∈ (D.snapshot s k x).messages) (hit : matchesKey x p v = true) :
    p = (D.tape s.seed x v.id).key 0 := by
  obtain ⟨has,eq⟩ := (message_iff D s k x v.id v.msg).mp ⟨v,mem,rfl,rfl⟩
  have seen := (Archive.inbox D s x).1 has
  have sent := ((D.sample s).honest v.id seen).2
  have given := src.action v.id seen
  cases op : (D.sample s).ops v.id with
  | add | remove => simp [matchesKey,← eq,sent,op,Action.send] at hit
  | update u τ =>
    rw [op] at given
    simp only [matchesKey,← eq,sent,op,Action.send,Bool.and_eq_true,decide_eq_true_eq,
      Tree.plan_personal] at hit
    rw [← hit.2,← hit.1,show τ = D.tape s.seed u v.id from given]

private theorem initial_key (src : D.Sourced s)
    (mem : p ∈ (D.snapshot s k x).held.map Prod.fst)
    (miss : (D.snapshot s k x).messages.find? (matchesKey x p) = none) :
    p = D.initial s.seed x := by
  rcases Uncached.personal src mem with init | ⟨i,seen,has,key⟩
  · exact init
  have sent := ((D.sample s).honest i seen).2
  have given := src.action i seen
  cases op : (D.sample s).ops i with
  | add a b pk =>
    rw [sent,op,Action.send,Message.fresh] at key
    rw [op] at given
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj key)
    exact given
  | remove => simp [sent,op,Action.send,Message.fresh] at key
  | update u τ =>
    obtain ⟨v,hv,_,eq⟩ := (message_iff D s k x i _).mpr ⟨has,rfl⟩
    rw [sent,op,Action.send,Message.fresh] at key
    have same := Prod.mk.inj (Option.some.inj key)
    refine (List.find?_eq_none.mp miss v hv ?_).elim
    simp only [matchesKey,eq,sent,op,Action.send,Bool.and_eq_true,decide_eq_true_eq]
    exact same

private theorem held_secret (src : D.Sourced s) {sk : P.SK}
    (mem : (p,sk) ∈ (D.snapshot s k x).held) :
    (D.keys s.seed).sk p = sk := by
  rw [Archive.original src,Archive.heldAt] at mem
  split at mem
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_mem_take mem))
    rfl
  obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
  rw [src.keys] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

theorem reissue_real {P : Suite} {M Q H N : Nat} {hh : 0 < H} {K : Keys P}
    {e : P.SK ↪ Bits N} {s : Live.State (User M) (Draw P M Q H) P}
    (src : (generate M Q H hh K e).Sourced s) (valid : Wide.Valid K s.seed) (k : Nat)
    (x : User M) :
    let v := (generate M Q H hh K e).snapshot s k x
    reissue (bank hh s.seed) x v = v := by
  let D := generate M Q H hh K e
  let v := D.snapshot s k x
  have same : (v.held.map Prod.fst).map (fun p ↦ (p,bank hh s.seed (label Q x v p))) =
      v.held := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    rintro ⟨p,sk⟩ mem
    refine Prod.ext rfl (Eq.trans ?_ (held_secret src mem))
    change bank hh s.seed (label Q x v p) = K.sk p
    rw [label]
    cases found : v.messages.find? (matchesKey x p) with
    | none =>
      have inKeys : p ∈ v.held.map Prod.fst := List.mem_map_of_mem mem
      rw [initial_key src inKeys found]
      exact (valid.1 (Wide.init x)).symm
    | some a =>
      have eq := update_key src (List.mem_of_find?_eq_some found) (List.find?_some found)
      rw [eq]
      simp only [bank,generate,Wide.tape,dite_eq_left hh]
      exact (valid.1 (Wide.focus (Repeated.slot Q a.id) ⟨0,hh⟩)).symm
  exact congrArg (fun l ↦ {v with held := l}) same

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
