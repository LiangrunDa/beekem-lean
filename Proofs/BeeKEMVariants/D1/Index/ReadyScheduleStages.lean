module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleCouples

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

def address (p : Population U w r) (j : Fin w) : U × ℕ := (p.former j,2)

def ordinal (w : ℕ) : Fin w ↪ ℕ :=
  ⟨fun j ↦ 4+4*j.val,fun _ _ eq ↦ Fin.ext (by dsimp only at eq; omega)⟩

def historySteps (p : Population U w r) :=
  [.update p.root] ++ past p.root p.former 2 ++ couples p.root p.a p.b (2+2*w)

omit [DecidableEq U] in
theorem past_length (o : U) (xs : Fin w → U) (c : ℕ) : (past o xs c).length = 6*w := by
  induction w generalizing c with
  | zero => rfl
  | succ w ih =>
    rw [past_cons,List.length_append,ih,Nat.mul_succ]
    exact Nat.add_comm 6 _

omit [DecidableEq U] in
theorem couples_length (o : U) (a b : Fin r → U) (c : ℕ) : (couples o a b c).length = 12*r := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    rw [couples_cons,List.length_append,ih,Nat.mul_succ]
    exact Nat.add_comm 12 _

omit [DecidableEq U] in
theorem first_length (p : Population U w r) :
    (beginWith p).length = 2+6*w+12*r := by
  rw [beginWith,List.length_append,List.length_append,past_length,couples_length]
  rfl

theorem initialized (p : Population U w r) :
    ∃ g, Steps p.root (History.empty p.root) g (1+4*w+6*r) (historySteps p) ∧
      Prepared p g (ordinal w) ∧ (∀ j, g.index p.root (p.former j) 2 = some (ordinal w j)) ∧
      (∀ i, g.count p.root (p.a i) = 2) ∧
      ∃ Ks : Fin r → View, Monotone Ks ∧
        ∀ i, Couple g p.root (p.a i) (p.b i) (Ks i) ∧ Stock g (Ks i) (ordinal w) := by
  obtain ⟨c,start,baseCount,main,fresh⟩ := root_join p.root
  obtain ⟨g,u,rows,inc,line,_,archive,idx,time,stay⟩ :=
    old_sequence main p.former p.unique (fun j ↦ fresh _ (p.xa j))
  have stock : Stock g (g.inbox p.root) u := ⟨fun j ↦ (archive j).known,
    fun j ↦ ⟨_,(archive j).event⟩,fun j ↦ (archive j).skip,fun j ↦ (archive j).past⟩
  obtain ⟨h,groups,counts,last,ext,⟨Ks,stations,mono⟩,_⟩ :=
    ordered_couples line stock p.a p.b p.sep
      (fun i ↦ (stay _ (p.aa i) (p.ax i)).fresh (fresh _ (p.aa i)))
      (fun i ↦ (stay _ (p.ba i) (p.bx i)).fresh (fresh _ (p.ba i)))
  have eq : u = ordinal w := by
    ext j
    rw [time,start.trace.rank,History.empty_rank]
    rfl
  subst u
  rw [baseCount] at rows inc
  rw [inc] at groups
  exact ⟨h,(start.trans rows).trans groups,
    ⟨last,fun j ↦ (archive j).pure ext,fun i ↦ ⟨Ks i,(stations i).1,(stations i).2.1⟩⟩,
    fun j ↦ ext.le.index_stable (idx j),counts,Ks,mono,fun i ↦ ⟨(stations i).1,(stations i).2.1⟩⟩

end BeeKEMVariants.Dynamic.D1ReadySchedule
