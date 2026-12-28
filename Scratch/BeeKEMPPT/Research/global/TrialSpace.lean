import Scratch.BeeKEMPPT.Research.global.TrialTurn
import Proofs.BeeKEM.PPT.Frontier.TreeReached

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

def backups (z : ℕ) (ω pairs : Word) :=
  tab (q z+1) fun i ↦ keyAt p z ω pairs i (Varying.height q z)

def limit (z : ℕ) (ω pairs table msg : Word) :=
  pairs.length + table.length + msg.length + (backups p z ω pairs).length

def craft (z i j : ℕ) (ω pairs table peers : Word) :=
  let lo := keyAt p z ω pairs i j
  let hi := keyAt p z ω pairs i (j+1)
  let cells := (Fields.list peers).map (cell p z i j ω table lo hi)
  Fields.pair (left hi) (Fields.pair (left lo) (encList encBits cells))

abbrev Feed := ℕ × ℕ × ℕ × Word × Word × Word × Word
def feedCode : Feed ↪ Word := encProd encUnary (encProd encUnary
  (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))))
def make (x : Feed) := craft p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

theorem make_time : ComputableInPolyTime (make p) feedCode encBits := by
  have x := ComputableInPolyTime.id' (encIn:=feedCode)
  have z := x.fst'
  have i := x.snd'.fst'
  have j := x.snd'.snd'.fst'
  have rest := x.snd'.snd'.snd'
  have lo := keyAt_time p z rest.fst' rest.snd'.fst' i j
  have hi := keyAt_time p z rest.fst' rest.snd'.fst' i (unary_add' j (.const 1))
  have b := ComputableInPolyTime.fst feedCode encBits
  have each := cell_time p (z.comp b) (i.comp b) (j.comp b) (rest.fst'.comp b)
    (rest.snd'.snd'.fst'.comp b) (lo.comp b) (hi.comp b) (ComputableInPolyTime.snd feedCode encBits)
  have cells := mapWith each id' ((Decoder.list Decoder.bits).computableInPolyTime.comp rest.snd'.snd'.snd')
  exact pair_time (left_time hi) (pair_time (left_time lo) (cells.of_enc_eq fun _ ↦ rfl))

theorem fits : ∃ f : ℕ → ℕ, ComputableInPolyTime f encUnary encUnary ∧
    ∀ n x, (feedCode x).length ≤ n → (make p x).length ≤ f n := by
  obtain ⟨c,d,bound⟩ := (make_time p).polyBounded_length.exists_le
  refine ⟨fun n ↦ c * (n+1)^d, unary_mul' (.const c)
    ((unary_pow d).comp (unary_add' id' (.const 1))), ?_⟩
  intro n x le
  exact (bound x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ le) d))

def room (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  let g := listBudget (q z+2) n
  let size := pairBudget z (pairBudget (q z+1) (pairBudget (Varying.height q z)
    (pairBudget ω.length (pairBudget pairs.length (pairBudget table.length g)))))
  (fits p).choose size

def padSize (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  msg.length + pairBudget n (listBudget (Varying.height q z) (room p z ω pairs table msg))

def space (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  let h := padSize p z ω pairs table msg
  let history := ledgerBound (m z) (q z) (messageBudget (m z) (q z) h n) + 3
  let flags := listBudget (m z+1) (listBudget (q z+4) 1)
  pairBudget history flags

def Stable (z : ℕ) (ω pairs table msg : Word) (s : Public.State (User (m z)) (P z)) :=
  Bounded W z (q z) (padSize p z ω pairs table msg) (limit p z ω pairs table msg) s.1

theorem stable_start (z : ℕ) (ω pairs table msg : Word) :
    Stable p z ω pairs table msg (none,∅) := Bounded.empty

theorem stable_size (z : ℕ) (ω pairs table msg : Word)
    (s : Public.State (User (m z)) (P z)) (ok : Stable p z ω pairs table msg s)
    (le : Public.boundary s.1 ≤ q z+2) :
    (stateCode W z (q z) s).length ≤ space p z ω pairs table msg :=
  pairBudget_le (Bounded.length ok le) (usedCode_length (Q:=q z) s.2)

section
variable {A : Type} {enc : A ↪ Word} {z : A → ℕ} {ω pairs table msg : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (ht : ComputableInPolyTime table enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)

include hz hw hr

theorem backups_time :
    ComputableInPolyTime (fun a ↦ backups p (z a) (ω a) (pairs a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  exact keyAt_time p (hz.comp b) (hw.comp b) (hr.comp b) (ComputableInPolyTime.snd enc encUnary)
    ((p.size.height.comp hz).comp b)

include ht hm

theorem limit_time :
    ComputableInPolyTime (fun a ↦ limit p (z a) (ω a) (pairs a) (table a) (msg a)) enc encUnary :=
  unary_add' (unary_add' (unary_add' (length_bits.comp hr) (length_bits.comp ht)) (length_bits.comp hm))
    (length_bits.comp (backups_time p hz hw hr))

theorem space_time :
    ComputableInPolyTime (fun a ↦ space p (z a) (ω a) (pairs a) (table a) (msg a)) enc encUnary := by
  have m := p.size.members.comp hz
  have q := p.size.queries.comp hz
  have h := p.size.height.comp hz
  have n := limit_time p hz hw hr ht hm
  have pair {u v : A → ℕ} (a : ComputableInPolyTime u enc encUnary)
      (b : ComputableInPolyTime v enc encUnary) :
      ComputableInPolyTime (fun x ↦ pairBudget (u x) (v x)) enc encUnary :=
    unary_add' (unary_add' (unary_mul' (.const 2) a) (.const 1)) b
  have seq {u v : A → ℕ} (a : ComputableInPolyTime u enc encUnary)
      (b : ComputableInPolyTime v enc encUnary) :
      ComputableInPolyTime (fun x ↦ listBudget (u x) (v x)) enc encUnary :=
    unary_mul' a (unary_add' (unary_mul' (.const 2) b) (.const 1))
  have g := seq (unary_add' q (.const 2)) n
  have size := pair hz (pair (unary_add' q (.const 1)) (pair h
    (pair (length_bits.comp hw) (pair (length_bits.comp hr) (pair (length_bits.comp ht) g)))))
  have b := (fits p).choose_spec.1.comp size
  have large := unary_add' (length_bits.comp hm) (pair n (seq h b))
  have history := unary_add' (ledgerBound_time m q (messageBudget_time m q large n)) (.const 3)
  exact pair history (seq (unary_add' m (.const 1)) (seq (unary_add' q (.const 4)) (.const 1)))

end

#print axioms stable_size
#print axioms space_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
