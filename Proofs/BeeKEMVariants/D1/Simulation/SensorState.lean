module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorInput
public import Proofs.BeeKEMVariants.D1.Protocol.LogicRoll
public import Proofs.BeeKEMVariants.D1.Tables.FlatTrace
public import Proofs.BeeKEMVariants.D1.Machine.PortRun
public import Proofs.BeeKEMVariants.D1.Machine.BatchBound

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller
open Proofs.BeeKEM.Variants.C1
open Fields (pairBudget pairBudget_le)

abbrev State := D1Logic.Roll.State × Word × Word × Edges × Roll.State × Bool

def encoding : State ↪ Word :=
  encProd D1Logic.Roll.encoding (encProd encBits (encProd encBits
    (encProd edgesEncoding (encProd Roll.encoding encBool))))

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def code {Q m : ℕ} (W : Wire P) (z : ℕ)
    (tr : D1Port.World P bits z Q (m+1) Fields.Machine.Cell) (j : Fin Q) (n : ℕ) : State :=
  (D1Logic.Roll.code W z tr n, Flat.book Q (tr.base n).book, D1PortRun.code tr n,
    D1Batch.priorEdges tr n, Roll.report tr j n,
    Vault.flag (tr.step n).value.cells (Birth.session (m+1) j) true)

variable (p : Inputs S W m q r) (a : Fields.Machine.Program)

def init (x : Fold.Input) : State :=
  (D1Logic.Roll.init (M p x) (Q p x), Flat.initial (M p x) (Q p x),
    D1PortRun.init a (z x) (player x), [], Roll.initial (B p x), false)

def cap (x : Fold.Input) : ℕ :=
  pairBudget (D1Logic.Roll.cap (M p x) (Q p x) (budget p x))
    (pairBudget (Flat.bookBound (M p x) (Q p x) (Q p x))
      (pairBudget (D1Port.room a (Q p x) (M p x) (n p x) (z x) (player x).length (lane x).length)
        (pairBudget (D1Batch.edgesBound (B p x) (B p x)) (pairBudget (Roll.size (B p x)) 1))))

theorem init_time : ComputableInPolyTime (init p a) Fold.encoding encoding := by
  have x := ComputableInPolyTime.id' (encIn := Fold.encoding)
  have hm := M_time p x
  have hq := Q_time p x
  have edge : ComputableInPolyTime (fun _ : Fold.Input ↦ ([] : Edges)) Fold.encoding
      edgesEncoding := .const []
  exact (D1Logic.Roll.init_time hm hq).prod ((Flat.initial_time hm hq).prod
    ((D1PortRun.init_time a (z_time x) (player_time x)).prod
      (edge.prod ((Roll.initial_time (B_time p x)).prod (.const false)))))

private theorem pair_time {u v : Fold.Input → ℕ}
    (hu : ComputableInPolyTime u Fold.encoding encUnary)
    (hv : ComputableInPolyTime v Fold.encoding encUnary) :
    ComputableInPolyTime (fun x ↦ pairBudget (u x) (v x)) Fold.encoding encUnary :=
  unary_add' (unary_add' (unary_mul' (.const 2) hu) (.const 1)) hv

theorem cap_time : ComputableInPolyTime (cap p a) Fold.encoding encUnary := by
  have x := ComputableInPolyTime.id' (encIn := Fold.encoding)
  have hm := M_time p x
  have hq := Q_time p x
  have hb := B_time p x
  have mem := D1Port.room_time a hq hm (n_time p x) (z_time x)
    ((encoding_length encBits).comp (player_time x)) ((encoding_length encBits).comp (lane_time x))
  exact pair_time (D1Logic.Roll.cap_time hm hq (budget_time p x))
    (pair_time (Flat.bookBound_time hm hq hq)
      (pair_time mem (pair_time (D1Batch.edgesBound_time hb hb)
        (pair_time (Roll.size_time hb) (.const 1)))))

private theorem encoding_bound (d : D1Logic.Roll.State) (book mem : Word)
    (es : Edges) (st : Roll.State) (marked : Bool) {d₀ b₀ m₀ e₀ s₀ : ℕ}
    (hd : (D1Logic.Roll.encoding d).length ≤ d₀) (hb : book.length ≤ b₀) (hm : mem.length ≤ m₀)
    (he : (edgesEncoding es).length ≤ e₀) (hs : (Roll.encoding st).length ≤ s₀) :
    (encoding (d,book,mem,es,st,marked)).length ≤
      pairBudget d₀ (pairBudget b₀ (pairBudget m₀ (pairBudget e₀ (pairBudget s₀ 1)))) :=
  pairBudget_le hd (pairBudget_le hb (pairBudget_le hm
    (pairBudget_le he (pairBudget_le hs (show (encBool marked).length ≤ 1 from le_rfl)))))

private theorem start_eq {Q m : ℕ} {z : ℕ}
    (tr : D1Port.World P bits z Q (m+1) Fields.Machine.Cell)
    (j : Fin Q) (w : Word) (h₀ : tr.anchor.val = 0)
    (hc : tr.client = D1Port.client S W a z m w) :
    (D1Logic.Roll.init (m+1) Q, Flat.initial (m+1) Q, D1PortRun.init a z w,
      [], Roll.initial (Q*(m+1+1)), false) = code W z tr j 0 := by
  have blank : Flat.initial (m+1) Q = Flat.book Q (tr.base 0).book := by
    rw [Stage.Trace.base,tr.start]
    exact Flat.initial_value Q Q tr.anchor
  rw [code,D1Logic.Roll.init_eq W z tr h₀,blank,D1PortRun.init_eq hc,D1Batch.prior_zero,
    Roll.initial_eq tr j,tr.start]
  rfl

section Prefix
variable (z₀ k₀ : ℕ) (j₀ : Fin (D1Bounds.Q q z₀))
    (s : Bool) (w u : Word) (d : Env (D1Bounds.B q m z₀) (MaterialAt P bits z₀))

local notation "raw" => input p z₀ k₀ j₀ s w u d
local notation "tr" => trace p a z₀ k₀ j₀ s w u d

theorem init_eq : init p a raw = code W z₀ tr j₀ 0 :=
  start_eq (S := S) (W := W) a tr j₀ w rfl rfl

theorem code_length (i : ℕ) (le : i ≤ D1Bounds.Q q z₀) :
    (encoding (code W z₀ tr j₀ i)).length ≤ cap p a raw := by
  have ledger := D1Logic.Roll.code_length (budget_input p a z₀ k₀ j₀ s w u d) i le
  have book := (Flat.sized_base tr i le).bound
  have mem := D1PortRun.code_length
    (show (tr).client = D1Port.client S W a z₀ (m z₀) w from rfl) le_rfl i le
  exact encoding_bound _ _ _ _ _ _ ledger book mem (D1Batch.prior_length tr i)
    (Roll.report_length tr j₀ i).le

end Prefix

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
