module

public import Proofs.BeeKEM.Security.CommonPackBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h : Nat} {s i : Slot q} {M N : Mask m q}

theorem lookup_source (M : Mask m q) (fill : P.SK) {x : Draw P m q h} {p : P.PK}
    (hit : known (book M x) p = true) :
    ∃ a, (x.1 a).1 = p ∧ (x.1 a).2 = Select.lookup fill (book M x) p := by
  rw [Select.lookup]
  cases eq : (book M x).find? (fun t ↦ decide (t.1 = p)) with
  | none =>
    obtain ⟨r,mem,val⟩ := List.mem_map.mp (of_decide_eq_true hit)
    exact (List.find?_eq_none.mp eq r mem (decide_eq_true val)).elim
  | some r =>
    have key : r.1 = p := by simpa only [decide_eq_true_eq] using List.find?_some eq
    obtain ⟨a,_,src⟩ := (book_mem M x _).mp (List.mem_of_find?_eq_some eq)
    exact ⟨a,(congrArg Prod.fst src).trans key,congrArg Prod.snd src⟩

theorem known_retained (fill : P.SK) (I : Public.Inputs (User m) P) (bk : Book P)
    (st : Option (Public.Group (User m) P)) (k : Nat) (u : User m) :
    Screen.pass (n := n) (known bk) (.compromise u)
      (.inl (.snapshot ((expose fill bk I).snapshot st k u))) = true ↔
        ∀ p ∈ I.retained st k u, known bk p = true := by
  simp [Screen.pass,Archive.snapshotReply,Public.Inputs.snapshot,expose,List.all_eq_true,
    Public.Inputs.retained]

namespace Before

variable (same : Before s M N)
include same

theorem known (x : Draw P m q h) {p : P.PK} (hit : Select.known (book M x) p = true) :
    Select.known (book (partialMask s N) x) p = true := by
  obtain ⟨a,keep,val⟩ := (known_iff M x).mp hit
  exact (known_iff _ _).mpr ⟨a,same.kept keep,val⟩

theorem pass (x : Draw P m q h) {r : Request (User m)} {y : Archive.Response (User m) P n}
    (ok : Screen.pass (Select.known (book M x)) r y = true) :
    Screen.pass (Select.known (book (partialMask s N) x)) r y = true := by
  rw [Screen.pass_iff] at ok ⊢
  exact fun u z hz p hp ↦ same.known x (ok u z hz p hp)

variable (fill : P.SK) {x : Draw P m q h} (agree : Agrees x)
    {I J : Public.Inputs (User m) P} {k : Nat} {st : Public.State (User m) P}
    {u : User m}

include agree

theorem lookup_eq {p : P.PK} (hit : Select.known (book M x) p = true) :
    Select.lookup fill (book M x) p = Select.lookup fill (book (partialMask s N) x) p := by
  obtain ⟨a,pa,la⟩ := lookup_source _ fill hit
  obtain ⟨b,pb,lb⟩ := lookup_source _ fill (same.known x hit)
  exact la.symm.trans ((agree a b (pa.trans pb.symm)).trans lb)

theorem compromise (initial : I.initial = J.initial)
    (ok : Screen.pass (n := n) (Select.known (book M x)) (.compromise u)
      (.inl (.snapshot ((expose fill (book M x) I).snapshot st.1 k u))) = true) :
    (expose fill (book M x) I).plain k st (.compromise u) =
      (expose fill (book (partialMask s N) x) J).plain k st (.compromise u) ∧
    Screen.pass (n := n) (Select.known (book (partialMask s N) x)) (.compromise u)
      (.inl (.snapshot ((expose fill (book (partialMask s N) x) J).snapshot st.1 k u))) = true := by
  have retained : I.retained st.1 k u = J.retained st.1 k u := by
    simp only [Public.Inputs.retained,initial]
  have held := (known_retained fill I _ st.1 k u).mp ok
  constructor
  · apply Public.Inputs.plain_eq
    change (I.retained st.1 k u).map (fun p ↦ (p,Select.lookup fill (book M x) p)) =
      (J.retained st.1 k u).map (fun p ↦ (p,Select.lookup fill (book (partialMask s N) x) p))
    rw [← retained]
    exact List.map_congr_left fun p hp ↦ congrArg (Prod.mk p) (same.lookup_eq fill agree (held p hp))
  · rw [known_retained,← retained]
    exact fun p hp ↦ same.known x (held p hp)

end Before

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
