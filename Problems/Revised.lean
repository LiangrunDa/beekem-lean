import Proofs

-- Inspect all 45 public entry points and the definitions behind the result.
open BeeKEMVariants BeeKEMVariants.Dynamic

#print D1.Conclusion
#print Stream.Standard
#print Stream.Augmented.Routed
#print Stream.Charge.Rates
#print Stream.Charge.Within
#print Requirements.WordHKR

#check D1.verified
#print axioms D1.verified
#check D1.verified_words
#print axioms D1.verified_words
#check D1.verified_source
#print axioms D1.verified_source
#check D1.verified_ranked
#print axioms D1.verified_ranked
#check D1.security
#print axioms D1.security
#check D1.correctness
#print axioms D1.correctness
#check D1.ki_eq
#print axioms D1.ki_eq
#check D1.score_le
#print axioms D1.score_le
#check Requirements.word_iff
#print axioms Requirements.word_iff
#check Requirements.Source.game
#print axioms Requirements.Source.game
#check Requirements.Instantiation.Ranked.hkr
#print axioms Requirements.Instantiation.Ranked.hkr
#check Stream.standard
#print axioms Stream.standard
#check Stream.guarantee
#print axioms Stream.guarantee
#check Stream.probability_eq
#print axioms Stream.probability_eq
#check Stream.witness
#print axioms Stream.witness
#check Stream.measured
#print axioms Stream.measured
#check Stream.Augmented.from_hkr
#print axioms Stream.Augmented.from_hkr
#check Stream.Augmented.routed
#print axioms Stream.Augmented.routed
#check Stream.Augmented.law_eq
#print axioms Stream.Augmented.law_eq
#check Stream.Charge.Handling.report
#print axioms Stream.Charge.Handling.report
#check Stream.Charge.handling
#print axioms Stream.Charge.handling
#check Stream.Charge.Outgoing.rates
#print axioms Stream.Charge.Outgoing.rates
#check Stream.Charge.outgoing
#print axioms Stream.Charge.outgoing
#check Stream.Charge.every_pair
#print axioms Stream.Charge.every_pair
#check D1Wire.Meta.update_bill
#print axioms D1Wire.Meta.update_bill
#check Stream.Account.exact
#print axioms Stream.Account.exact
#check D1Wire.Paged.uniform
#print axioms D1Wire.Paged.uniform
#check D1Wire.Paged.space
#print axioms D1Wire.Paged.space
#check D1ReadWire.uniform
#print axioms D1ReadWire.uniform
#check D1ReadWire.Delivery.live
#print axioms D1ReadWire.Delivery.live
#check D1ReadWire.Delivery.history
#print axioms D1ReadWire.Delivery.history
#check PriceWidth.uniform
#print axioms PriceWidth.uniform
#check PriceWidth.field_bigO
#print axioms PriceWidth.field_bigO
#check Space.ledger
#print axioms Space.ledger
#check Space.all_stations
#print axioms Space.all_stations
#check D1Transit.Bill.all_prefixes
#print axioms D1Transit.Bill.all_prefixes
#check D1Transit.Fee.requested
#print axioms D1Transit.Fee.requested
#check D1Transit.Fee.response_total
#print axioms D1Transit.Fee.response_total
#check D1LocalReady.exchange_family
#print axioms D1LocalReady.exchange_family
#check Probe.on_ledger
#print axioms Probe.on_ledger
#check Probe.resident_fraction
#print axioms Probe.resident_fraction
#check D1ReadySchedule.certificate
#print axioms D1ReadySchedule.certificate
#check D1ResidentMatrix.family
#print axioms D1ResidentMatrix.family
#check D1ResidentMatrix.evaluate_eq
#print axioms D1ResidentMatrix.evaluate_eq
#check Proofs.BeeKEM.Variants.C1.Ledger.ask_once
#print axioms Proofs.BeeKEM.Variants.C1.Ledger.ask_once
