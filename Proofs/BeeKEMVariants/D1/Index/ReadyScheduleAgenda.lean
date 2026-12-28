module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleStages

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

def room (p : Population U w r) (i : Fin r) :=
  (execute p (beginWith p)).hist.inbox (p.a i)

structure Opened (p : Population U w r) : Prop where
  allowed : Accepted (Ledger.init p.root) (beginWith p)
  owner : (execute p (beginWith p)).owner = some p.root
  prepared : Prepared p (execute p (beginWith p)).hist (ordinal w)
  indexed : Indexed (execute p (beginWith p)) (ordinal w) (address p)
  waiting : ∀ i, Waiting (execute p (beginWith p)).hist p (ordinal w) (room p) i
  count : (execute p (beginWith p)).hist.rank = 2+4*w+6*r
  localNo : ∀ i, (execute p (beginWith p)).count (p.a i) = 2
  mono : Monotone (room p)

theorem opened (p : Population U w r) : Opened p := by
  let initial := Ledger.init p.root
  let create := Request.create p.root []
  let start := Ledger.step initial create
  have yes : Ledger.plan initial create = .create p.root := by
    simp [initial,create,Ledger.init,Ledger.plan,Policy.create]
  have own : start.owner = some p.root := by
    change Ledger.nextOwner initial (Ledger.plan initial create) = _
    rw [yes]
    rfl
  have hist : start.hist = History.empty p.root := by
    change Ledger.nextHist initial (Ledger.plan initial create) = _
    rw [yes]
    rfl
  obtain ⟨g,path,ready,names,counts,K,sorted,coupled⟩ := initialized p
  obtain ⟨all,fixed,reached⟩ := path.run start own hist
  change (execute p (beginWith p)).hist = g at reached
  change (execute p (beginWith p)).owner = some p.root at fixed
  have eq : room p = K := by
    funext i
    rw [room,reached]
    exact (coupled i).1.first
  refine ⟨.cons (s := initial) (q := create) (by rw [yes]; nofun) all,fixed,
    reached.symm ▸ ready,?_,?_,?_,?_,eq.symm ▸ sorted⟩
  · intro j
    rw [Ledger.State.index,fixed,reached]
    exact names j
  · rw [reached,eq]
    exact fun i ↦ ⟨(coupled i).1,(coupled i).2,(ready.cold i).1,(ready.cold i).2⟩
  · rw [reached,path.trace.rank,History.empty_rank]
    omega
  intro i
  rw [Ledger.State.count,fixed,reached]
  exact counts i

def calendar (p : Population U w r) : Schedule p :=
  let ok := opened p
  ⟨beginWith p,ordinal w,address p,room p,ok.allowed,ok.owner,ok.prepared,ok.indexed,
    ok.waiting,first_length p,ok.count⟩

theorem calendar_mono (p : Population U w r) : Monotone (calendar p).common := (opened p).mono

theorem third (p : Population U w r) (i : Fin r) : (calendar p).num i = 3 :=
  congrArg (· + 1) ((opened p).localNo i)

end BeeKEMVariants.Dynamic.D1ReadySchedule
