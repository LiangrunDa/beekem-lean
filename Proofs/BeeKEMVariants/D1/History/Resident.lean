module

public import Proofs.BeeKEMVariants.D1.History.ResidentRead
public import Proofs.BeeKEMVariants.D1.History.ResidentProbe

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

open IdealSecret PPT Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q z : ℕ} {A : Type} {P : ℕ → Suite} {bits : ℕ → ℕ}
    {W : Wire P} {S : Setup P bits} {mm tt rr : ℕ → ℕ}
    (d k : ℕ)
    (params : Frontier.Inputs S W mm tt rr)
    (tr : Trace Q (1+2*d+2*columns d k) (P z).PK (P z).SK (Bits (bits z)) A)
    {tape : Embedding.Draws S z (Q*(1+2*d+2*columns d k+1))}

def steps (d k : ℕ) := 3+13*d+(13+k)*columns d k

variable (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k)

noncomputable def run := sessionRun tr (directory d k) (table d k) (choicesOf y) (code f b)

noncomputable def endAt := (preparedInput d k ++ writes d k y ++ [ask d k f b]).length

theorem fits : endAt d k y f b ≤ steps d k := (total_cost d k y f b).2.1

theorem read_row (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k) (room : steps d k ≤ Q) :
    Exact params (run d k tr y f b) (endAt d k y f b) (population d k).root
      (number (w := 2*d) (code f b)) (∀ j, y (f j) = b j) := by
  have limit := (fits d k y f b).trans room
  have done := candidate params tr (directory d k) (table d k) (choicesOf y) (code f b)
    (directory_ok d k) (choice_distinct y) normal honest positive limit
  exact ⟨done.1.trans (by rw [table_at,labels_iff]), done.2⟩

theorem read_label (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k) (room : steps d k ≤ Q)
    (j : Fin d) (v : Bool) :
    Exact params (run d k tr y f b) (endAt d k y f b) (population d k).root
      ((directory d k).old (label j v)) (y j = v) := by
  have limit := (fits d k y f b).trans room
  have done := old_terminal params tr (directory d k) (table d k) (choicesOf y) (code f b)
    (directory_ok d k) (choice_distinct y) normal honest positive limit (label j v)
  exact ⟨done.1.trans (List.mem_toFinset.symm.trans (choice_mem y j v)),done.2⟩

theorem read_increment (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k) (room : steps d k ≤ Q)
    (j : Fin d) :
    let xs := D1LocalShared.segment y (j.val+1)
    Exact params (run d k tr y f b) (receiving (directory d k) (table d k) xs).length
      (population d k).root ((directory d k).old (label j (y j))) True := by
  let xs := D1LocalShared.segment y (j.val+1)
  have pre : xs.IsPrefix (choicesOf y) := List.take_prefix ..
  have done := old_prefix params tr (directory d k) (table d k) (choicesOf y) (code f b)
    (directory_ok d k) (choice_distinct y) normal honest positive
    ((fits d k y f b).trans room) pre (label j (y j))
  have mem : label j (y j) ∈ xs := by rw [show xs = _ from segment_step y j]; simp
  exact ⟨done.1.trans (iff_true_intro mem),done.2⟩

section Prefix

theorem Authorized.earlier (auth : Authorized h i o) (resident : Resident h o)
    (le : g.Extends h) (seen : i ∈ g.seen) : Resident g o ∧ Authorized g i o := by
  have live := (le.active_event seen).mp auth.member
  have once (j) (mem : j ∈ g.seen) (row : (g.event j).row = some o) : j = 1 := by
    apply resident.once j (le.seen mem)
    rwa [le.event _ mem]
  obtain ⟨j,hj⟩ := active_rows live
  obtain ⟨inside,row⟩ := Finset.mem_filter.mp hj
  have old := g.dag.event_subset g.closed seen inside
  have first : 1 ∈ g.seen := once j old row ▸ old
  have prev : Resident g o := by
    refine ⟨first,(le.event _ first).symm.trans resident.joined,?_,once⟩
    intro l mem
    rw [← le.event _ mem]
    exact resident.never l (le.seen mem)
  exact ⟨prev,seen,by rw [← le.event _ seen]; exact auth.session,live,prev.age seen live⟩

theorem published {p : Population U w r} (d : Schedule p) (ok : Certified d)
    (X : Input r w) (ys : List (Fin w)) (once : ys.Nodup) (i : Fin r)
    {qs : List (Request U)} (pre : qs.IsPrefix (requests d X ys i))
    {j : ℕ} (known : j ∈ (execute p qs).hist.seen)
    (named : (∃ l, d.old l = j) ∨ (∃ l : Fin r, number (w := w) l = j)) :
    Resident (execute p qs).hist p.root ∧ Authorized (execute p qs).hist j p.root := by
  have before : Authorized (state d X ys).hist j p.root := by
    rcases named with ⟨l,rfl⟩ | ⟨l,rfl⟩
    · exact old_access d X ys ok once l
    exact access d X ys ok once l
  have still := final_resident d X ys i ok once
  have le : (state d X ys).hist.Extends (final d X ys i).hist := by
    rw [final,requests,execute,Ledger.run_append]
    exact Ledger.run_extends _ _
  apply (before.later le still).earlier still _ known
  obtain ⟨tail,eq⟩ := pre
  rw [final,← eq,execute,execute,Ledger.run_append]
  exact Ledger.run_extends _ _

end Prefix

end BeeKEMVariants.Dynamic.D1Resident
