module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceDevice

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}
open Head.LocalName

def front (n : ℕ) (x : Fin M) :=
  Head.Trace.endpoint (D1Wire.Meta.token M) x tr.anchor (D1Wire.Meta.requests tr n)

def conflict (n : ℕ) (x : Fin M) :=
  Head.Trace.charges (Ledger.init tr.anchor) x (D1Wire.Meta.requests tr n)

theorem frontier (le : n ≤ Q) (x : Fin M) :
    let g := (tr.base n).state.hist
    let a := front tr n x
    a.view g = g.inbox x ∧
    a.top.count ≤ (arrived tr n x).card + 2 ∧
    3*a.files.length ≤ Head.digits a.files ∧
    2*a.files.length ≤ conflict tr n x ∧
    Head.digits a.files + a.top.count ≤ conflict tr n x + a.files.length+1 := by
  have ok := Head.Trace.tracked (D1Wire.Meta.token M) x tr.anchor (D1Wire.Meta.requests tr n)
  rw [D1Wire.Meta.requests_run tr n le] at ok
  have vol := ok.account.volume
  have lower := ok.valid.papers.triples
  refine ⟨ok.valid.exactView,?_,lower,?_,ok.account.spare⟩
  · have upper := ok.valid.budget
    rw [Head.Frame.length_wire,Roster.card_members] at upper
    rw [arrived_card tr le]
    exact upper.trans (Nat.add_le_add_right (Finset.card_le_card (Roster.roster_sub _ _)) _)
  · unfold conflict front
    omega

def posts (n : ℕ) := ((List.finRange Q).take n).filterMap (Maintained.upload tr)

def available (n : ℕ) := ((posts tr n).map Packet.id).toFinset

theorem posts_step (b : Fin Q) :
    posts tr (b.val+1) = posts tr b.val ++ (Maintained.upload tr b).toList := by
  simp only [posts,Home.segment,List.filterMap_append]
  cases h : Maintained.upload tr b <;> simp [h]

theorem posts_iff (le : n ≤ Q) (p : Maintained.PacketAt M) :
    p ∈ posts tr n ↔ D1Wire.Meta.pool tr n p := by
  induction n with
  | zero =>
    rw [Maintained.archive_iff tr _ le]
    simp [posts]
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    rw [show n+1 = b.val+1 from rfl,posts_step,List.mem_append,Option.mem_toList,
      Maintained.archive_step,ih b.isLt.le]

theorem available_iff (le : n ≤ Q) (a : Ptr (Fin M)) :
    a ∈ available tr n ↔ (Maintained.directory tr n a).isSome := by
  have ok := Maintained.directory_ok tr n le
  rw [available,List.mem_toFinset,List.mem_map,Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,mem,rfl⟩
    exact ok.serves ((posts_iff tr le p).mp mem)
  rintro ⟨p,hit⟩
  obtain ⟨id,made⟩ := ok.issued hit
  exact ⟨p,(posts_iff tr le p).mpr made,id⟩

theorem available_bound (n : ℕ) : (available tr n).card ≤ n := by
  rw [available]
  apply (List.toFinset_card_le _).trans
  rw [List.length_map]
  exact (List.length_filterMap_le (Maintained.upload tr) ((List.finRange Q).take n)).trans (List.length_take_le ..)

theorem attachments (n : ℕ) :
    let ps := D1Wire.Meta.allPapers tr n
    let c := D1Wire.Meta.overlaps tr n
    3*ps.length ≤ Head.digits ps ∧ 2*ps.length ≤ c ∧ Head.digits ps ≤ c+ps.length :=
  D1Wire.Meta.total_refs tr n

end BeeKEMVariants.Dynamic.Space
