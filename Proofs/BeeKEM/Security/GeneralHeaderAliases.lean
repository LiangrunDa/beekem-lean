module

public import Proofs.BeeKEM.Security.GeneralHeaderActual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog

open IdealSecret SingleChallenge Select

variable {P : Suite} {m q h N n : Nat}

abbrev Equality (m q h : Nat) := Address m q h → Address m q h → Bool

def fiber (same : Equality m q h) (a : Address m q h) : Finset (Address m q h) :=
  Finset.univ.filter fun b ↦ same a b

abbrev Classes (same : Equality m q h) :=
  {s : Finset (Address m q h) // ∃ a, fiber same a = s}

instance (same : Equality m q h) : DecidableEq (Classes same) := Subtype.instDecidableEq

def label (same : Equality m q h) (a : Address m q h) : Classes same :=
  ⟨fiber same a, a, rfl⟩

def Faithful (same : Equality m q h) (tab : Table P m q h) : Prop :=
  ∀ a b, same a b = true ↔ tab a = tab b

def equalities (tab : Table P m q h) : Equality m q h :=
  fun a b ↦ decide (tab a = tab b)

theorem equalities_faithful (tab : Table P m q h) : Faithful (equalities tab) tab :=
  fun _ _ ↦ by simp only [equalities, decide_eq_true_eq]

variable {same : Equality m q h} {tab : Table P m q h}

theorem Faithful.label_iff (ok : Faithful same tab) (a b : Address m q h) :
    label same a = label same b ↔ tab a = tab b := by
  have hit (a b : Address m q h) : b ∈ fiber same a ↔ tab a = tab b := by
    simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using ok a b
  constructor
  · intro eq
    have h : fiber same a = fiber same b := congrArg Subtype.val eq
    rw [← hit, h]
    exact (hit b b).mpr rfl
  · intro eq
    apply Subtype.ext
    change fiber same a = fiber same b
    ext d
    rw [hit, hit, eq]

theorem Faithful.read (ok : Faithful same tab) :
    ∃ read : Classes same → P.PK, Function.Injective read ∧
      ∀ a, read (label same a) = tab a := by
  have all (c : Classes same) : ∃ a, label same a = c := by
    obtain ⟨a, ha⟩ := c.property
    exact ⟨a, Subtype.ext ha⟩
  choose a ha using all
  refine ⟨fun c ↦ tab (a c), ?_, ?_⟩
  · intro c d eq
    exact (ha c).symm.trans (((ok.label_iff _ _).mpr eq).trans (ha d))
  · exact fun b ↦ (ok.label_iff _ b).mp (ha _)

def classes (same : Equality m q h) (g : DAG) (qs : List (Query (User m))) (op : Nat) :=
  (peerRows (label same) g qs op).map (List.map Subtype.val)

def addresses (tab : Table P m q h) (p : P.PK) : Finset (Address m q h) :=
  Finset.univ.filter fun a ↦ tab a = p

def audit (hh : 0 < h) (same : Equality m q h) (k : Nat) : Rule m q :=
  rule hh (label same) k

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
  (k : Nat) (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "snaps" => Archive.snapshots (D) k (x,y) w (A)
local notation "real" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem classes_eq (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Faithful same (table x)) {op : Nat} (mem : op ∈ (Y).seen) :
    classes same (run).dag (run).log op =
      (rows ((Y).net.msg op)).map (List.map (addresses (table x))) := by
  obtain ⟨read, inj, eq⟩ := ok.read
  have sim := actual hh K e f k x y w B limit room inj eq
  have values (c : Classes same) : addresses (table x) (read c) = c.val := by
    obtain ⟨a, ha⟩ := c.property
    have own : label same a = c := Subtype.ext ha
    rw [← own, eq]
    ext b
    change b ∈ addresses (table x) (table x a) ↔ b ∈ fiber same a
    simp only [addresses, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm.trans (ok a b).symm
  rw [classes, ← sim.peerRows_eq mem]
  simp only [List.map_map, Function.comp_def, values]

theorem audit_iff_both (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Faithful same (table x)) (i : Slot q) (M : Mask m q) :
    audit hh same k i M (run).dag (run).log = true ↔
      Gate.Passed (check M (table x)) (Y) ∧ Screen.Listed (known (book M x)) (snaps) := by
  obtain ⟨_, inj, eq⟩ := ok.read
  exact rule_iff_both hh K e f k x y w B limit room inj eq i

theorem ready_iff_audit (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Faithful same (table x)) (F : Select.Plan m q N) :
    Ready F hh K e f B k x ↔
      ∀ i r y, Select.accept F.part k i r (Public.visible (real (x,y))) →
        audit hh same k i (F.mask i r) (real (x,y)).dag (real (x,y)).log = true := by
  obtain ⟨_, inj, eq⟩ := ok.read
  exact ready_iff hh K e f k x B limit room inj eq F

theorem ready_by_audit (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Faithful same (table x)) (C : Menu m q N)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (real (x,y))) →
      ∃ r, audit hh same k i (C.mask i r) (real (x,y)).dag (real (x,y)).log = true) :
    Ready (C.plan (audit hh same k)) hh K e f B k x := by
  obtain ⟨_, inj, eq⟩ := ok.read
  exact ready_menu hh K e f k x B limit room inj eq C cover

end Proofs.BeeKEM.Security.Live.Wide.HeaderLog
