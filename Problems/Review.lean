import Proofs
import Scratch.BeeKEMPPT.RootScope

-- Read the statement, the hypotheses and the axiom list together.
open Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.ByRequest
open Proofs.BeeKEM.Security.PPT.Frontier.Fields

#check Game.main_refuted
#check Game.score_identity
#check Static.flex_security
#check Static.raw_security
#check Machine.raw_height
#check Machine.flex_height
#check RootScope.root_iff
#print axioms Game.main_refuted
#print axioms Game.score_identity
#print axioms Static.flex_security
#print axioms Static.raw_security
#print axioms Machine.raw_height
#print axioms Machine.flex_height
#print axioms RootScope.root_iff
