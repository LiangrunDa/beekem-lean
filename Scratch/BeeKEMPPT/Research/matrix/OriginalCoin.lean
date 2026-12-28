import Scratch.BeeKEMPPT.Research.matrix.OriginalAlign

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

variable {P : Suite} {State : Type} {m q h c b : ℕ} (i : Wide.Slot q)
    (r : Pairs P (Wide.count m q h))

def oldTable (r : Pairs P (Wide.count m q h)) : Wide.Table P m q h :=
  fun a ↦ pubs r (Wide.code m q h a)

def pay (j : Index m q h) : Index m q h :=
  if pubs r j ∈ List.ofFn (Wide.prior i (oldTable r)) then
    recipient i (oldTable r) (pubs r j)
  else first (pubs r) j

theorem pay_at (j : Index m q h) : pubs r (pay i r j) = pubs r j := by
  unfold pay
  split
  · rename_i mem
    have hx := recipient_eq i (oldTable r) mem
    simpa only [allKeys, oldTable, Equiv.apply_symm_apply] using hx
  · exact at_first _ _

theorem pay_iff (j k : Index m q h) : pay i r j = pay i r k ↔ pubs r j = pubs r k := by
  constructor
  · exact fun e ↦ (pay_at i r j).symm.trans ((congrArg (pubs r) e).trans (pay_at i r k))
  · intro e
    simp only [pay, e, (first_iff _ _ _).mpr e]

theorem pay_old (j : Index m q h) (valid : old i ((Wide.code m q h).symm j)) :
    pay i r j = recipient i (oldTable r) (pubs r j) := by
  have mem := Wide.prior_mem (tab := oldTable r) valid
  rw [show oldTable r ((Wide.code m q h).symm j) = pubs r j from
    congrArg (pubs r) ((Wide.code m q h).apply_symm_apply j)] at mem
  exact ite_eq_left mem

def channel (v : Index m q h → Fin h) (j : Index m q h) := (v j, pay i r j)

theorem channel_law (v : Index m q h → Fin h) (g : Tail (Wide.count m q h) c → ℝ) :
    (𝔼 t : Coins h (Wide.count m q h) c, g (t ∘ channel i r v)) =
    𝔼 u, g (u ∘ thin (pubs r) v) := by
  refine reindex _ _ ?_ g
  intro j k
  simp only [thin, channel, first_iff, Prod.mk.injEq, pay_iff]

def dispatch (coin : Bits c → P.Coins) (Z : Player P h (Wide.count m q h) b State)
    (tag : P.PK) (p : P.PK × P.SK) (f : Pairs P h)
    (t : Coins h (Wide.count m q h) c) : Bits b → ℝ :=
  let a := Z.plan tag r
  Z.run a.1 (pubs f) p.1 (deliver coin r f p.2 a.2 (t ∘ channel i r a.2))

theorem dispatch_law (coin : Bits c → P.Coins) (Z : Player P h (Wide.count m q h) b State)
    (tag : P.PK) (p : P.PK × P.SK) (f : Pairs P h) (g : (Bits b → ℝ) → ℝ) :
    (𝔼 t, g (dispatch i r coin Z tag p f t)) =
    𝔼 u, g (chosen coin Z tag p.1 r f p.2 u) := by
  let a := Z.plan tag r
  exact channel_law i r a.2 (fun t ↦ g (Z.run a.1 (pubs f) p.1 (deliver coin r f p.2 a.2 t)))

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
