module

public import Proofs.BeeKEM.Security.CommonPackLabelMeter
public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Pack.Meter (Tables Routines Timed Bundle Windows Quick AccessFast)
open Cost (ViewBound)

variable {α : Nat → Nat → Type} {m q B W : Nat → Nat}

structure Family (α : Nat → Nat → Type) (m q B W : Nat → Nat) where
  pos : ∀ z, 0 < B z
  data : ∀ z k, Labeling (α z k) (m z) (q z) (B z)
  causal : ∀ z k, Causal (data z k).cut
  book : ∀ z, Nat → Words (m z) (q z) (B z) (W z)
  listed : ∀ z k, (data z k).Listed (book z k)

namespace Family

variable (F : Family α m q B W)

structure Samples where
  size : Nat → Nat → Nat
  bound : ∀ z k, size z k ≤ countBound (m z) (q z) (B z) (W z)
  take : ∀ z k, Fin (size z k) → α z k
  injective : ∀ z k, Function.Injective (take z k)
  correct : ∀ z k, (F.data z k).Represents (take z k)

theorem samples_exist : Nonempty F.Samples := by
  choose size bound cover using fun z k ↦ (F.listed z k).representatives
  choose f inj ok using cover
  exact ⟨size,bound,f,inj,ok⟩

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B)
    (pw : PolyBound W) : PolyBound (fun z ↦ countBound (m z) (q z) (B z) (W z)) :=
  let one := PolyBound.const 1
  ((pb.mul (pm.add one)).mul (pq.add (PolyBound.const 3))).add
    ((pb.mul ((pq.add one).mul pw)).mul (pq.add (PolyBound.const 2)))

def cuts : Meter.Cuts m q := fun z k ↦ (F.data z k).cut

def use : Compile.Schedule m := fun z k ↦ (F.data z k).use

namespace Samples

variable {F} (R : F.Samples)

def cache (z k : Nat) : Cache (m z) (q z) (B z) :=
  (F.data z k).reduced (R.take z k) (F.book z k)

def schedule : Online.Schedule m q B :=
  ⟨F.pos,fun z k ↦ (R.cache z k).online,F.cuts,F.causal,F.use⟩

theorem width (z k : Nat) : (R.cache z k).Width (W z) :=
  fun s i ↦ Cache.trim_le _ _ s i

theorem minimum (z k : Nat) : R.schedule.table z k = (F.data z k).smallest :=
  (F.listed z k).online (R.correct z k)

def routines : Routines R.schedule.table := fun z k ↦ (R.cache z k).routine

theorem timed (pq : PolyBound q) (pw : PolyBound W) : Timed R.routines :=
  ⟨_,Cache.price_poly pq pw,fun z k _ ↦ (R.cache z k).within (R.width z k)⟩

def bundle (T : Windows F.cuts) (U : Compile.Readers F.use) : Bundle R.schedule :=
  ⟨R.routines,T,U⟩

theorem cheap (pq : PolyBound q) (pw : PolyBound W) {T : Windows F.cuts}
    {U : Compile.Readers F.use} (clip : Quick T) (read : AccessFast U) :
    (R.bundle T U).Cheap := ⟨R.timed pq pw,clip,read⟩

def Checked : Prop :=
  ∀ z k, 1 ≤ k → ((F.data z k).sample (R.take z k)).check k = true

theorem checked_iff : R.Checked ↔ ∀ z k, 1 ≤ k → ∃ D, (F.data z k).Covers D k := by
  exact forall_congr' fun z ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦ (R.correct z k).check

theorem checked_iff_local : R.Checked ↔ ∀ z k, 1 ≤ k → (F.data z k).LocalChecks k := by
  simp only [R.checked_iff,compatible_iff]

theorem qualifies (ok : R.Checked) (z k : Nat) (hk : 1 ≤ k) (a : α z k) :
    R.schedule.Qualifies z k ((F.data z k).trace a) :=
  ⟨(F.data z k).group a,(F.listed z k).covers (R.correct z k) (ok z k hk) a⟩

theorem stored (T : Windows F.cuts) (z k : Nat)
    (logs : ∀ a, ((F.data z k).trace a).log.length ≤ q z + 1 ∧
      ViewBound ((F.data z k).trace a).log (q z+1))
    (s : Slot (q z)) (i : Fin (B z)) (xs : List (Query (User (m z))))
    (mem : xs ∈ (R.cache z k).words[s.val][i.val]) :
    xs.length ≤ q z + 1 ∧ ViewBound xs (q z+1) := by
  have yes := ((R.cache z k).read_iff_mem i s xs).mpr mem
  change (R.schedule.table z k).read i s xs = true at yes
  rw [R.minimum,read_iff,demand_iff] at yes
  obtain ⟨a,_,rfl,_⟩ := yes
  have sub : (F.data z k).view a s <+: ((F.data z k).trace a).log := (T z k).sub s _
  exact ⟨sub.length_le.trans (logs a).1,fun x v h ↦ (logs a).2 x v (sub.subset h)⟩

end Samples
end Family
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
