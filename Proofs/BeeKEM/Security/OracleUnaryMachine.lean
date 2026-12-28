module

public import Proofs.BeeKEM.Security.OracleUnaryIntegral
public import Proofs.BeeKEM.Security.OracleUnaryPadding

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

structure Machine (A X : Type) where
  price : A → Nat → Prop
  fee : Nat
  reply : Bool → A → X → Tick Bool
  idle : A
  invert : A → A
  false_bit : ∀ b x, (reply b idle x).value = false
  neg_bit : ∀ b a x, (reply b (invert a) x).value = !(reply b a x).value
  mono : ∀ {a r s}, price a r → r ≤ s → price a s
  idle_cost : price idle fee
  inv_cost : ∀ {a r}, price a r → price (invert a) (r+fee)
  sim_cost : ∀ {a r}, price a r → ∀ b x, (reply b a x).steps ≤ r+fee

namespace Machine

variable {A X : Type} (M : Machine A X) {n w : Nat}

def bit (b : Bool) (a : A) (x : X) : Bool := (M.reply b a x).value

def choose (t f : Bool) (a : A) : A :=
  if t == f then M.idle else if t then a else M.invert a

theorem choose_value (t f : Bool) (a : A) (x : X) :
    point (M.bit true (M.choose t f a) x) (M.bit false (M.choose t f a) x) =
      point t f * point (M.bit true a x) (M.bit false a x) := by
  cases t <;> cases f <;> simp [choose,bit,M.false_bit,M.neg_bit,point]
  all_goals
    rcases Bool.eq_false_or_eq_true (M.reply true a x).value with h | h <;>
      rcases Bool.eq_false_or_eq_true (M.reply false a x).value with j | j <;> norm_num [h,j]

def read (p : Program A) (t : Bits w) : Tick A :=
  let v := pull p t
  ⟨v.value.getD M.idle,v.steps + 2⟩

theorem read_value (p : Program A) (t : Bits w) (x : X) (b : Bool) :
    M.bit b (M.read p t).value x = p.run (M.bit b) (take p.width t,x) := by
  simp only [read,pull_value,Program.run]
  cases (p.read (take p.width t)).value <;> simp [bit,M.false_bit]

def combine (p : Program A) (s : (Bits w × X) × Bits w) : Tick A :=
  let a := M.read p s.1.1
  let c := M.read p s.2
  let left := M.reply true a.value s.1.2
  let right := M.reply false a.value s.1.2
  ⟨M.choose left.value right.value c.value,a.steps+c.steps+left.steps+right.steps+10⟩

theorem combine_value (p : Program A) (s t : Bits w × X) :
    point (M.bit true (M.combine p (s,t.1)).value t.2)
      (M.bit false (M.combine p (s,t.1)).value t.2) =
      point (p.run (M.bit true) (take p.width s.1,s.2))
        (p.run (M.bit false) (take p.width s.1,s.2)) *
      point (p.run (M.bit true) (take p.width t.1,t.2))
        (p.run (M.bit false) (take p.width t.1,t.2)) := by
  change point (M.bit true (M.choose (M.bit true _ _) (M.bit false _ _) _) t.2)
    (M.bit false (M.choose (M.bit true _ _) (M.bit false _ _) _) t.2) = _
  rw [choose_value,read_value,read_value,read_value,read_value]

def samples (pos : 0 < n) (w : Nat) (G : Generator X) :
    Generator (Fin n × (Bits w × X) × Bits w) :=
  let idx : Generator (Fin n) := ⟨n,pos,fun i ↦ ⟨i,1⟩⟩
  idx.both (((bitsOf w).both G).both (bitsOf w))

def prepare (v : Fin n → Program A) (s : Fin n × (Bits w × X) × Bits w) : Tick A :=
  let r := M.combine (v s.1) s.2
  ⟨r.value,(n+1)*(w+1)+r.steps+4⟩

def paid {Y : Type} (G : Generator Y) (f : Y → Tick A) : Generator Y where
  width := G.width
  pos := G.pos
  read i := ⟨G.get i,(G.read i).steps+(f (G.get i)).steps+2⟩

def single (v : Fin n → Program A) (pos : 0 < n) (G : Generator X) : Program A :=
  compile (paid (samples pos (budget v) G) (M.prepare v)) (fun s ↦ (M.prepare v s).value)

end Machine

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
