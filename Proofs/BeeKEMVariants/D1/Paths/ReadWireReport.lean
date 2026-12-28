module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireRun

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {a : Variants.C1.Event (Fin M)} {order : Fin Q → List ℕ} {u : Fin Q}
  {code : Code Word}
open ScalarTransfer.KeyLaw UniformEntry

theorem word_report {r' : Meter} (rep : Report p tr x order u q i k r') :
    process (state tr W x order u.val u.pos k) x (expected tr W (u.val+1) i u)
        p.program z (message S z) k =
      some (state tr W x order (u.val+1) u.pos k,some r') := by
  rw [state,expected,process_eq]
  have op := rep.performed
  rw [execute] at op
  rw [op]
  rfl

def invoice (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (W : Wire P)
    (x : Fin M) (order : Fin Q → List ℕ) (u : Fin Q) (i k : ℕ) (r : Meter) :=
  expense (state tr W x order u.val u.pos k) (state tr W x order (u.val+1) u.pos k)
    x (expected tr W (u.val+1) i u) r

def Complete (x : Fin M) (order : Fin Q → List ℕ) (u q : Fin Q) (i k : ℕ)
    (f : Codec.Field code) (v : Meta.Frame (Fin M)) (w : Word) (auth : Meta.Auth M) :=
  let before := state tr W x order u.val u.pos k
  let updated := state tr W x order (u.val+1) u.pos k
  let ans := serve before x f (bits z) auth v.group w p.program z (message S z) k
  let pass := valid x v auth
  ∃ r, Report p tr x order u q i k r ∧ Runs ans pass w.length before updated r ∧
    invoice tr W x order u i k r = firstPrice tr x order u i k r ∧
    Cost (due ans.ticks pass (invoice tr W x order u i k r)) w.length
      ((tr.base (u.val+1)).book i).n (forked tr q ((tr.base (u.val+1)).state.hist.event i))

theorem complete
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (born : Origin tr (u.val+1) i q)
    {f : Codec.Field code} {v : Meta.Frame (Fin M)} {w : Word}
    (decoded : Parsed f (bits z) v w (expected tr W (u.val+1) i u))
    (k : ℕ) (auth : Meta.Auth M) :
    Complete p tr x order u q i k f v w auth := by
  obtain ⟨r',rep⟩ := run_report p tr ordinary honest hit past sched born k
  have took := connect decoded x auth p.program z (message S z) k (word_report p tr rep)
  have price : invoice tr W x order u i k r' = firstPrice tr x order u i k r' :=
    word_price tr W hit past sched k r'
  refine ⟨r',rep,took,price,?_⟩
  rw [price]
  exact total took rep.first

end BeeKEMVariants.Dynamic.D1ReadWire
