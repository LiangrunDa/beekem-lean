module

public import Proofs.BeeKEMVariants.D1.History.LocalShared

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

def enter (a x : U) (c : ℕ) : List (Request U) :=
  [.add a x,.deliver a (c+1) x,.update x,.deliver x 1 a]

def replay (a x y : U) (c : ℕ) : List (Request U) :=
  [.deliver a (c+1) y,.deliver x 1 y]

def previous (o x : U) (c : ℕ) : List (Request U) :=
  enter o x c ++ [.update x,.remove o x]

def partners (o a b : U) (c : ℕ) : List (Request U) :=
  enter o a c ++ enter a b 1 ++ replay a b o 1 ++ [.remove o b,.remove o a]

def past (o : U) (xs : Fin w → U) (c : ℕ) :=
  (List.finRange w).flatMap fun j ↦ previous o (xs j) (c+2*j.val)

def couples (o : U) (a b : Fin r → U) (c : ℕ) :=
  (List.finRange r).flatMap fun i ↦ partners o (a i) (b i) (c+3*i.val)

def beginWith (p : Population U w r) : List (Request U) :=
  [.create p.root [],.update p.root] ++ past p.root p.former 2 ++
    couples p.root p.a p.b (2+2*w)

structure Steps (o : U) (g h : History U) (n : ℕ) (qs : List (Request U)) : Prop where
  trace : Route o g h n qs.length
  run : ∀ s : Ledger.State U, s.owner = some o → s.hist = g →
    Accepted s qs ∧ (Ledger.run s qs).owner = some o ∧ (Ledger.run s qs).hist = h

theorem Steps.nil (g : History U) : Steps o g g 0 [] :=
  ⟨.nil _,fun _ own hist ↦ ⟨.nil _,own,hist⟩⟩

theorem Steps.publish {q : Request U} (ok : Publish o g q e) :
    Steps o g (g.publish e) 1 [q] := by
  refine ⟨.publish ok,?_⟩
  rintro s own rfl
  have hit := post own ok
  exact ⟨.cons (by rw [hit]; nofun) (.nil _),Ledger.owner_mono _ own,Ledger.history_publish hit⟩

theorem Steps.receive (ok : Ready g i x) (idx : g.index o a k = some i) :
    Steps o g (g.receive x i) 0 [.deliver a k x] := by
  refine ⟨.receive ok,?_⟩
  rintro s own rfl
  have hit := accept (s := s) (a := a) (k := k) (by rw [Ledger.State.index,own]; exact idx) ok
  exact ⟨.cons (by rw [hit]; nofun) (.nil _),Ledger.owner_mono _ own,
    (Ledger.receive_origin hit).2.2.2.2.1⟩

theorem Steps.trans (left : Steps o g h n qs) (right : Steps o h f m ps) :
    Steps o g f (n+m) (qs ++ ps) := by
  refine ⟨by rw [List.length_append]; exact left.trace.trans right.trace,?_⟩
  intro s own hist
  obtain ⟨one,next,mid⟩ := left.run s own hist
  obtain ⟨two,stay,last⟩ := right.run _ next mid
  rw [Ledger.run_append]
  exact ⟨one.append two,stay,last⟩

theorem Steps.later (path : Steps o g h n qs) : g.Extends h := path.trace.later

theorem fresh_count (new : Fresh g x) (ne : x ≠ o) : g.count o x = 0 := by
  have none : g.authored x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨mem,who⟩ := (g.mem_authored x i).mp hi
    have mine := g.mine _ mem
    rw [who,new.box] at mine
    contradiction
  simp [History.count_eq,History.length_sent,History.base,none,ne]

theorem same_count (ext : g.Extends h) (eq : h.inbox z = g.inbox z) (o : U) :
    h.count o z = g.count o z := by
  have same : h.authored z = g.authored z := by
    ext i
    rw [History.mem_authored,History.mem_authored]
    constructor
    · rintro ⟨mem,who⟩
      have mine := h.mine _ mem
      rw [who,eq] at mine
      exact ⟨g.sub _ mine,(congrArg Event.author (ext.event i (g.sub _ mine))).symm.trans who⟩
    rintro ⟨mem,who⟩
    exact ⟨ext.seen mem,(congrArg Event.author (ext.event i mem)).trans who⟩
  rw [History.count_eq,History.count_eq,History.length_sent,History.length_sent,same]

end BeeKEMVariants.Dynamic.D1ReadySchedule
