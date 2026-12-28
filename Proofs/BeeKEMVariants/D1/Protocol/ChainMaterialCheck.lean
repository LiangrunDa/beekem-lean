module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialStep

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem paid (full : Home.Ordinary tr q x i) :
    D1Paid.checks (tr.idx q).state x i = ⟨true,true⟩ := by
  have debt : HotWire.credit tr q x i = true := by
    apply decide_eq_true
    exact fun _ old _ ↦ full old
  exact congrArg₂ D1Paid.Flags.mk (decide_eq_true full) debt

theorem registered {a : Book M} {d : Depot M} (v : a.Valid)
    (agree : Directory.Depot.Layout a d) (p : Meta.Item M) :
    (d.register p).saved.ready = true ↔ Known a.cache p.id := by
  have spec := Directory.Archive.register_spec v p
  rw [(Directory.Depot.register_eq agree v p).saved,← spec.cache,Known]
  simp only [Directory.Archive.cache,Directory.Archive.read,spec.here,Option.bind_some,spec.saved,
    Directory.Archive.present]
  cases (a.register p).saved.ready <;> simp

theorem released_iff {a : Book M} {d : Depot M} (v : a.Valid)
    (agree : Directory.Depot.Layout a d)
    (source : Directory.Archive.Origin (Meta.pool tr n) a) (last : n ≤ Q)
    {p : Meta.Item M} (pub : Meta.pool tr n p) :
    (d.dispatch p).success = true ↔ Ready a.cache p := by
  rw [(Directory.Depot.dispatch_eq agree v p).1.success]
  exact (Directory.Archive.dispatch_spec v source (Material.consistent tr last) pub).ready
theorem bare_ready (all : Direct tr n) (last : n ≤ Q) {h : Header (Fin M)} (clear : Bare h)
    (x : Fin M) (flag : Bool) :
    Ready (held tr n x).cache (.real (Sig := Unit) h) ↔
      HotWire.scan (D1Paid.done (D1Paid.received (tr.base n).state x)) flag h.refs = true := by
  have only (j : ℕ) (mem : Sum.inr j ∈ h.refs) : False := by
    have hit : j ∈ h.refs.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    unfold Bare at clear
    simp [clear] at hit
  simp only [Ready,Packet.refs,List.forall_mem_map,HotWire.scan,List.all_eq_true]
  exact forall_congr' fun r ↦ forall_congr' fun mem ↦ by
    cases r with
    | inl name => exact bit tr all last x name
    | inr j => exact (only j mem).elim

def inspect (d : Depot M) (h : Header (Fin M)) : Option D1Paid.Flags :=
  if (d.dispatch (.real h)).success then some ⟨true,true⟩ else none

theorem matched (all : Direct tr q.val) (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    ((storeAt tr q.val x).dispatch (.real (Meta.causal tr b e))).success = true ↔
      Home.Ordinary tr q x i := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have old := resident tr all q.isLt.le x
  have sent : Meta.pool tr q.val (.real (Meta.causal tr b e)) := by
    rw [← Meta.causal_stable tr pub src.before q.isLt.le]
    exact .main (D1Paid.issued_archive tr pub src.before q.isLt.le)
  have got := released_iff tr old.valid (layout tr _ x) old.origin q.isLt.le sent
  have result := got.trans ((bare_ready tr all q.isLt.le (all b src.before e pub) x _).trans
    (HotWire.named_scan tr pub src.before q.isLt.le x))
  rw [Home.Ordinary,tr.old,src.rank]
  exact result

theorem check_exact (all : Direct tr q.val) (src : Home.Origin tr q.val i b r e) (x : Fin M) :
    let h := Meta.causal tr b e
    let d := storeAt tr q.val x
    (d.register (.real h)).saved.ready = Stamp.mark tr q x (Stamp.fields tr b e).name ∧
    (inspect d h = none ↔ ¬ Home.Ordinary tr q x i) ∧
    (Home.Ordinary tr q x i →
      inspect d h = some (D1Paid.checks (tr.idx q).state x i)) := by
  have pub := Stage.Index.event_iff.mpr src.actual
  have old := resident tr all q.isLt.le x
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Bool.eq_iff_iff,registered old.valid (layout tr _ x)]
    change Known (held tr q.val x).cache (.inl (Meta.causal tr b e).name) ↔ _
    rw [Meta.author_count tr pub]
    exact bit tr all q.isLt.le x _
  · rw [inspect]
    by_cases full : Home.Ordinary tr q x i
    · rw [ite_eq_left ((matched tr all src x).mpr full)]
      simp [full]
    rw [ite_eq_right (mt (matched tr all src x).mp full)]
    exact iff_of_true rfl full
  intro full
  rw [inspect,ite_eq_left ((matched tr all src x).mpr full),paid tr full]
end Proofs.BeeKEM.Variants.C1.ChainMaterial
