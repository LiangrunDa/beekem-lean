module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitRun

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

variable {c out : U → Home U} {rs : List (Request U)} {p : Packet U}

def Source (s : Ledger.State U) (before : U → Home U) (rs : List (Request U))
    (i : Nat) (p : Packet U) : Prop :=
  ∃ pre r post localCache e, rs = pre ++ r :: post ∧
    Follows s before pre localCache ∧
    Ledger.plan (Ledger.run s pre) r = .publish e ∧
    i = (Ledger.run s pre).hist.rank ∧
    p = issue (localCache e.author).tally e

theorem Follows.source (f : Follows st c rs out) (ok : Valid st c)
    (known : i ∈ (Ledger.run st rs).hist.seen) :
    (i ∈ st.hist.seen ∧ packet (Ledger.run st rs).hist i = packet st.hist i) ∨
      Source st c rs i (packet (Ledger.run st rs).hist i) := by
  induction f with
  | nil => exact .inl ⟨known,rfl⟩
  | @cons s before after u rest incoming supplied tail ih =>
    rcases ih (ok.step u supplied) known with ⟨mem,stable⟩ | posted
    · by_cases old : i ∈ s.hist.seen
      · exact .inl ⟨old,stable.trans (packet_stable (Ledger.step_extends s u) old)⟩
      change i ∈ (Ledger.nextHist s (Ledger.plan s u)).seen at mem
      cases hit : Ledger.plan s u with
      | publish ev =>
        rw [hit] at mem
        have eq := (Finset.mem_insert.mp mem).resolve_right old
        subst i
        exact .inr ⟨[],u,rest,before,ev,rfl,.nil s before,hit,rfl,
          stable.trans (ok.packet_at hit).symm⟩
      | _ => rw [hit] at mem; exact (old mem).elim
    obtain ⟨pre,req,post,c',ev,eq,run,emit,num,value⟩ := posted
    exact .inr ⟨u::pre,req,post,c',ev,congrArg (u :: ·) eq,
      .cons supplied run,emit,num,value⟩

theorem Follows.origin {anchor : U}
    (f : Follows (Ledger.init anchor) (fun _ ↦ blank U) rs out)
    (known : i ∈ (Ledger.run (Ledger.init anchor) rs).hist.seen) :
    Source (Ledger.init anchor) (fun _ ↦ blank U) rs i
      (packet (Ledger.run (Ledger.init anchor) rs).hist i) :=
  (f.source (started anchor) known).resolve_left (fun h ↦ Finset.notMem_empty i h.1)

theorem Source.packet_eq (src : Source st c rs i p) (ok : Valid st c) :
    p = packet (Ledger.run st rs).hist i := by
  obtain ⟨pre,req,post,mem,ev,rfl,f,hit,rfl,rfl⟩ := src
  rw [(f.valid ok).packet_at hit]
  have ext : (Ledger.step (Ledger.run st pre) req).hist.Extends
      (Ledger.run st (pre ++ req :: post)).hist := by
    simp only [Ledger.run, List.foldl_append, List.foldl_cons]
    exact Ledger.run_extends _ _
  refine (packet_stable ext ?_).symm
  change (Ledger.run st pre).hist.rank ∈
    (Ledger.nextHist (Ledger.run st pre) (Ledger.plan (Ledger.run st pre) req)).seen
  rw [hit]
  exact Finset.mem_insert_self ..

theorem Follows.deliver {anchor : U} {db : U → Row} {done : Bool} {n : Nat}
    (f : Follows (Ledger.init anchor) (fun _ ↦ blank U) rs out)
    (src : Source (Ledger.init anchor) (fun _ ↦ blank U) rs i p)
    (idx : (Ledger.run (Ledger.init anchor) rs).index a n = some i)
    (full : (Ledger.run (Ledger.init anchor) rs).hist.dag.past i ⊆
      (Ledger.run (Ledger.init anchor) rs).hist.inbox x)
    (tracked : done = decide (i ∈ (Ledger.run (Ledger.init anchor) rs).hist.inbox x))
    (read : ∀ y ∈ calls x p, db y =
      expected (Ledger.run (Ledger.init anchor) rs).hist out x y) :
    Ledger.plan (Ledger.run (Ledger.init anchor) rs) (.deliver a n x) =
      if accepts x p done db then .receive x i else .deny :=
  (f.valid (started anchor)).plan_deliver idx full (src.packet_eq (started anchor)) tracked read

end Proofs.BeeKEM.Variants.C1.Permit
