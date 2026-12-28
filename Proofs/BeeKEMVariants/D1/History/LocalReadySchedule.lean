module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Fin r → Finset (Fin w)} {order : List (Fin r)}

abbrev execute (p : Population U w r) (qs : List (Request U)) :=
  Ledger.run (Ledger.init p.root) qs

structure Schedule (p : Population U w r) where
  initial : List (Request U)
  old : Fin w ↪ ℕ
  addr : Fin w → U × ℕ
  common : Fin r → View
  allowed : Accepted (Ledger.init p.root) initial
  owner : (execute p initial).owner = some p.root
  prepared : Prepared p (execute p initial).hist old
  indexed : Indexed (execute p initial) old addr
  waiting : ∀ i, Waiting (execute p initial).hist p old common i
  amount : initial.length = 2+6*w+12*r
  count : (execute p initial).hist.rank = 2+4*w+6*r

theorem schedule (p : Population U w r) : Nonempty (Schedule p) := by
  let first := Ledger.init p.root
  let create := Request.create p.root []
  let start := Ledger.step first create
  have yes : Ledger.plan first create = .create p.root := by
    simp [first,create,Ledger.init,Ledger.plan,Policy.create]
  have owner : start.owner = some p.root := by
    change Ledger.nextOwner first (Ledger.plan first create) = _
    rw [yes]; rfl
  have hist : start.hist = History.empty p.root := by
    change Ledger.nextHist first (Ledger.plan first create) = _
    rw [yes]; rfl
  obtain ⟨g,u,setupPath,prepared⟩ := setup p
  obtain ⟨qs,allowed,size,stay,eq⟩ := setupPath.real start owner hist
  let rest := create :: qs
  have reached : (execute p rest).hist = g := eq
  have fixed : (execute p rest).owner = some p.root := stay
  have built : Prepared p (execute p rest).hist u := reached.symm ▸ prepared
  obtain ⟨book,named⟩ := names fixed (u := u) (fun j ↦ (built.old j).known)
  choose K paired stocked using built.groups
  refine ⟨⟨rest,u,book,K,.cons (by rw [yes]; nofun) allowed,fixed,built,named,
    fun i ↦ ⟨paired i,stocked i,(built.cold i).1,(built.cold i).2⟩,?_,?_⟩⟩
  · change (create :: qs).length = _
    rw [List.length_cons,size]
    omega
  rw [reached,setupPath.rank,History.empty_rank]
  omega

namespace Schedule
variable (d : Schedule p)

def num (i : Fin r) := (execute p d.initial).count (p.a i) + 1

def loading (X Y : Fin r → Finset (Fin w)) :=
  selectRows p d.addr X Y (List.finRange r)

def requests (X Y : Fin r → Finset (Fin w)) :=
  d.initial ++ d.loading X Y ++ tests p d.num (List.finRange r)

def offset (X Y : Fin r → Finset (Fin w)) (i : Fin r) :=
  d.initial ++ d.loading X Y ++ tests p d.num ((List.finRange r).take i.val)

def before (X Y : Fin r → Finset (Fin w)) (i : Fin r) := execute p (d.offset X Y i)

def loaded (X Y : Fin r → Finset (Fin w)) :=
  Ledger.run (execute p d.initial) (d.loading X Y)

theorem loading_ok (X Y : Fin r → Finset (Fin w)) :
    ReadOnly (execute p d.initial) (d.loading X Y) ∧
      ∀ i, Chosen (d.loaded X Y).hist p d.old d.common X Y i := by
  obtain ⟨quiet,all,_⟩ := first_phase d.indexed (List.nodup_finRange r)
    (fun i _ ↦ d.waiting i) X Y
  exact ⟨quiet,fun i ↦ all _ (List.mem_finRange i)⟩

theorem results (X Y : Fin r → Finset (Fin w)) :
    Results (d.loaded X Y) p d.old d.common d.num X Y (List.finRange r) := by
  obtain ⟨quiet,chosen⟩ := d.loading_ok X Y
  exact second_phase ((Ledger.run_progress _ _).owner d.owner) (quiet.small d.prepared.main.small)
    (List.nodup_finRange r) (fun i _ ↦ chosen i) (fun i _ ↦
      congrArg (· + 1) (quiet.count d.owner (p.a i)))

theorem split (i : Fin r) :
    List.finRange r =
      (List.finRange r).take i.val ++ i :: (List.finRange r).drop (i.val+1) := by
  have lt : i.val < (List.finRange r).length := by simp
  have eq := List.take_append_drop i.val (List.finRange r)
  rw [List.drop_eq_getElem_cons lt,List.getElem_finRange] at eq
  exact eq.symm

theorem row (X Y : Fin r → Finset (Fin w)) (i : Fin r) :
    Observation (d.before X Y i) p d.old d.common d.num X Y i := by
  have test := (d.results X Y).atRow _ i _ (split i)
  rw [before,offset,execute,Ledger.run_append,Ledger.run_append]
  exact test

theorem after (X Y : Fin r → Finset (Fin w)) (i : Fin r) :
    d.requests X Y = d.offset X Y i ++ probe (p.a i) (p.b i) (d.num i) ++
      tests p d.num ((List.finRange r).drop (i.val+1)) := by
  have eq := congrArg (tests p d.num) (split i)
  rw [requests,offset,eq]
  simp [tests,List.append_assoc]

theorem actual (X Y : Fin r → Finset (Fin w)) :
    execute p (d.requests X Y) = Ledger.run (d.loaded X Y) (tests p d.num (List.finRange r)) := by
  rw [requests,execute,Ledger.run_append,Ledger.run_append]
  rfl

theorem allowed_iff (X Y : Fin r → Finset (Fin w)) :
    Accepted (Ledger.init p.root) (d.requests X Y) ↔ ∀ i, X i ⊆ Y i := by
  rw [requests,accepted_append,Ledger.run_append]
  have pre := d.allowed.append (d.loading_ok X Y).1.accepted
  rw [and_iff_right pre]
  exact (d.results X Y).all.trans (forall_congr' fun i ↦ forall_prop_of_true (List.mem_finRange i))

theorem size (X Y : Fin r → Finset (Fin w)) :
    (d.requests X Y).length = 2+6*w+14*r +
      ((List.finRange r).map fun i ↦ (X i).card + (Y i).card).sum := by
  rw [requests,List.length_append,List.length_append,d.amount,loading,selectRows_length,
    tests_length,List.length_finRange]
  omega

theorem count_seen (X Y : Fin r → Finset (Fin w)) :
    (execute p (d.requests X Y)).hist.seen.card = 1+4*w+7*r := by
  have eq := (Ledger.valid_run (Ledger.valid_init p.root) (d.requests X Y)).reachable.rank_eq
  change (execute p (d.requests X Y)).hist.rank = (execute p (d.requests X Y)).hist.seen.card + 1 at eq
  have goal : (execute p (d.requests X Y)).hist.rank = 2+4*w+7*r := by
    rw [d.actual,(d.results X Y).rank,List.length_finRange,loaded,(d.loading_ok X Y).1.rank,d.count]
    omega
  omega

theorem all_small (X Y : Fin r → Finset (Fin w)) :
    Small (execute p (d.requests X Y)).hist := by
  rw [d.actual]
  exact (d.results X Y).small

theorem prefix_small (X Y : Fin r → Finset (Fin w)) {qs : List (Request U)}
    (pre : qs.IsPrefix (d.requests X Y)) : Small (execute p qs).hist := by
  obtain ⟨tail,eq⟩ := pre
  have all := d.all_small X Y
  rw [← eq,execute,Ledger.run_append] at all
  exact all.earlier (Ledger.run_extends _ tail)

end Schedule

end BeeKEMVariants.Dynamic.D1LocalReady
