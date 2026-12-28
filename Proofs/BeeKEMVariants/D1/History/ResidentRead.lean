module

public import Proofs.BeeKEMVariants.D1.History.ResidentOutcome
public import Proofs.BeeKEMVariants.D1.History.LocalSizeReplay
public import Proofs.BeeKEMVariants.D1.History.RecoverJudge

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

variable {Q M z : ℕ} {A : Type} {P : ℕ → Suite} {bits : ℕ → ℕ}
    {W : Wire P} {S : Setup P bits} {mm tt rr : ℕ → ℕ}
    (params : Frontier.Inputs S W mm tt rr)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {tape : Embedding.Draws S z (Q*(M+1))}

def Exact (n : ℕ) (x : Fin M) (j : ℕ) (should : Prop) : Prop :=
  ((Recover.readAt params tr n x j).isSome = true ↔ should) ∧
  (∀ word calls, Recover.readAt params tr n x j = some (word,calls) →
    ∃ q, Birth.lookup (tr.base n).sent j = some q ∧
      word = List.ofFn (tr.lane (Birth.session M q)).1.word ∧
      0 < calls ∧ calls ≤ Nat.clog 2 ((tr.base n).book j).n + 1)

theorem read_exact (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k) (len : n ≤ Q)
    {j : ℕ} {x : Fin M} {should : Prop}
    (ok : Authorized (tr.base n).state.hist j x)
    (got : j ∈ (tr.base n).state.hist.inbox x ↔ should) :
    Exact params tr n x j should := by
  have check := Recover.judge params tr normal honest n len
  constructor
  · apply (Recover.read_iff params tr honest len ok.seen x).trans
    exact ⟨fun h ↦ got.mp h.1,fun yes ↦ ⟨got.mpr yes,ok.session,ok.member,
      ok.age.trans_lt positive⟩⟩
  exact fun word calls h ↦ check.value j ok.seen x word calls h

theorem activated {pop : Population (Fin M) w r} {xs steps : List (Request (Fin M))}
    (pre : xs.IsPrefix steps) (len : steps.length ≤ Q) :
    ((D1LocalSize.replay tr pop.root steps).base xs.length).state = execute pop xs := by
  have enough := pre.length_le.trans len
  rw [← D1Wire.Meta.requests_run _ xs.length enough,D1LocalSize.replay_prefix _ _ _ enough]
  have eq : steps.take xs.length = xs := by
    obtain ⟨tail,rfl⟩ := pre
    simp
  rw [eq]
  rfl

theorem read_execution {pop : Population (Fin M) w r} {xs steps : List (Request (Fin M))}
    (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k)
    (pre : xs.IsPrefix steps) (len : steps.length ≤ Q)
    {j : ℕ} {should : Prop}
    (ok : Authorized (execute pop xs).hist j pop.root)
    (got : j ∈ (execute pop xs).hist.inbox pop.root ↔ should) :
    Exact params (D1LocalSize.replay tr pop.root steps) xs.length pop.root j should := by
  apply read_exact params (D1LocalSize.replay tr pop.root steps) normal honest positive (pre.length_le.trans len)
  · rw [activated tr (pop := pop) pre len]
    exact ok
  rw [activated tr (pop := pop) pre len]
  exact got

variable {pop : Population (Fin M) w r} (d : Schedule pop)
    (X : Input r w) (ys : List (Fin w)) (i : Fin r)

def sessionRun := D1LocalSize.replay tr pop.root (requests d X ys i)

theorem old_prefix (ok : Certified d) (once : ys.Nodup)
    (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k)
    (len : (requests d X ys i).length ≤ Q) {zs : List (Fin w)} (pre : zs.IsPrefix ys)
    (j : Fin w) :
    Exact params (sessionRun tr d X ys i) (receiving d X zs).length pop.root (d.old j)
      (j ∈ zs) := by
  have unique := once.sublist pre.sublist
  exact read_execution params tr (pop := pop) normal honest positive
    (receive_prefix d X ys i pre) len (old_access d X zs ok unique j)
    (old_received d X zs unique j)

theorem old_terminal (ok : Certified d) (once : ys.Nodup)
    (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k)
    (len : (requests d X ys i).length ≤ Q) (j : Fin w) :
    Exact params (sessionRun tr d X ys i) (requests d X ys i).length pop.root (d.old j)
      (j ∈ ys) := by
  obtain ⟨auth,iff⟩ := final_old d X ys i ok once j
  exact read_execution params tr (pop := pop) normal honest positive
    (List.prefix_refl _) len auth iff

theorem before_candidate (ok : Certified d) (once : ys.Nodup)
    (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k)
    (len : (requests d X ys i).length ≤ Q) {zs : List (Fin w)} (pre : zs.IsPrefix ys)
    (j : Fin r) :
    Exact params (sessionRun tr d X ys i) (receiving d X zs).length pop.root
      (number (w := w) j) False := by
  have unique := once.sublist pre.sublist
  exact read_execution params tr (pop := pop) normal honest positive
    (receive_prefix d X ys i pre) len (access d X zs ok unique j)
    (iff_false_intro (omitted d X zs j unique))

theorem candidate (ok : Certified d) (once : ys.Nodup)
    (normal : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z tape) (positive : 0 < tr.k)
    (len : (requests d X ys i).length ≤ Q) :
    Exact params (sessionRun tr d X ys i) (requests d X ys i).length pop.root
      (number (w := w) i) (X i ⊆ ys.toFinset) :=
  read_execution params tr (pop := pop) normal honest positive
    (List.prefix_refl _) len (final_age d X ys i ok once) (final_iff d X ys i ok once)

theorem Exact.success {j : ℕ} {x : Fin M} {should : Prop}
    (ok : Exact params tr n x j should) (yes : should) :
    ∃ q calls, Birth.lookup (tr.base n).sent j = some q ∧
      Recover.readAt params tr n x j =
        some (List.ofFn (tr.lane (Birth.session M q)).1.word,calls) ∧
      0 < calls ∧ calls ≤ Nat.clog 2 ((tr.base n).book j).n + 1 := by
  obtain ⟨⟨word,calls⟩,eq⟩ := Option.isSome_iff_exists.mp (ok.1.mpr yes)
  obtain ⟨q,hit,rfl,cost⟩ := ok.2 _ _ eq
  exact ⟨q,calls,hit,eq,cost⟩

end BeeKEMVariants.Dynamic.D1Resident
