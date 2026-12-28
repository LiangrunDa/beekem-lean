module

public import Proofs.BeeKEM.Security.SelectLevelsBatches
public import Proofs.BeeKEM.Security.GeneralCurrentPeers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Profile

def only (m h : Nat) (i : Slot q) : Profile m q :=
  ⟨fun _ ↦ false, fun j ↦ if j = i then h else 0⟩

def Alone (i : Slot q) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, Repeated.slot q op = i → ∀ a τ, v.ops op = .update a τ →
    ∀ b, (v.net.materialize (v.net.dag.past op)).Member b → b = a

theorem only_sources {i : Slot q} {hh : 0 < h} {x : Draw P m q h}
    {v : BeeKEM.Sample (User m) P} (ok : Origin.Allocated hh x v) (alone : Alone i v) :
    (only m h i).Sources x v := by
  intro op mem a τ sent tree l lt active p hp
  have eq : Repeated.slot q op = i := by
    by_contra no
    simp [only,no] at active
  have unique := alone op mem eq a τ sent
  obtain ⟨src,origin,recent⟩ := current_peer v.closed v.honest mem hp
  obtain ⟨dst,whereAt,val⟩ := ok.lookup (origin.issued v.closed mem sent lt)
  refine ⟨dst,ok.old_peer mem origin whereAt,?_,val⟩
  cases src with
  | person b idx => exact (origin.1 (unique b ⟨p,origin.2.1⟩)).elim
  | layer j d =>
    obtain ⟨b,ne,member,_⟩ := recent
    exact (ne (unique b member)).elim
  | spare j d =>
    rw [Origin.place] at whereAt
    split at whereAt
    · obtain rfl := Option.some.inj whereAt
      rfl
    · contradiction

theorem only_wallet {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (actual : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (only m h i).leaves.OutsideWallet t.log k := by
  obtain ⟨u,c,ask⟩ := hit.2.1
  apply (Evidence.wallet (z := @id (Address m q h)) (t := t) (M := only m h i)).mpr
  refine ⟨fun _ bad ↦ (Bool.false_ne_true bad).elim,?_⟩
  intro j pos
  have eq : j = i := by
    by_contra no
    simp [only,no] at pos
  subst j
  exact Agreement.Observe.Windows.Chrono.target_permitted (t := t) actual hit.1.1
    ⟨⟨u,c,rfl,ask⟩,hit.2.2⟩

end Profile

namespace Groups

def singleRow (m h : Nat) (i : Slot q) : Groups m q 1 :=
  ⟨fun _ _ ↦ 0,fun _ ↦ Profile.only m h i⟩

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q} {i : Slot q}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}

def Isolated (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q) (S : Sources P Unit) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y, Screen.Accept k i.val (transcript hh K e f k A x y) →
    Profile.Alone i ((generate m q h hh K e).derivedFinal f (A (Derived.tags x)) k
      (fun _ ↦ false) (x,y))

theorem single_of_isolated (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (alone : Isolated hh K e f k A i S) :
    (singleRow m h i).Covers hh K e f k A i S := by
  refine ⟨fun _ ↦ by simp [singleRow,Profile.only], alone.mono fun x all y hit ↦ ?_⟩
  have lim := limit (Derived.tags x)
  refine (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
    (HeaderLog.equalities_faithful (table x))).mpr ?_
  exact ⟨Profile.only_sources (allocated_derived hh K e f k x y _ _ lim room) (all y hit),
    Profile.only_wallet (t := transcript hh K e f k A x y)
      (Timing.actual_derived (generate m q h hh K e) k (x,y) (fun _ ↦ false)
        (A (Derived.tags x)) f) hit⟩

theorem isolated_zero (zero : m = 0) : Isolated hh K e f k A i S := by
  subst m
  apply ae_of_all
  intro x y hit op mem matchSlot a τ sent b member
  exact Fin.ext (by omega)

theorem single_zero (zero : m = 0) (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) :
    (singleRow m h i).Covers hh K e f k A i S :=
  single_of_isolated limit room (isolated_zero zero)

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
