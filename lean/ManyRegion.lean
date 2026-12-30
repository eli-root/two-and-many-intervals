import ManyRegion.A
import ManyRegion.B
import ManyRegion.Parity
import ManyRegion.C
import ManyRegion.D
import ManyRegion.Cumulants
import ManyRegion.G

/- Run with lake env lean ManyRegion.lean after building for a concise audit. -/
#print axioms ManyRegion.rigid_determines
#print axioms ManyRegion.Invariant.match_of_closed
#print axioms ManyRegion.Invariant.tensor_lemma
#print axioms ManyRegion.Invariant.fft_empty
#print axioms ManyRegion.Invariant.odd_average
#print axioms ManyRegion.Sheets.character
#print axioms ManyRegion.Sheets.delta_unit
#print axioms ManyRegion.Sheets.chi_target
#print axioms ManyRegion.Sheets.subdirect
#print axioms ManyRegion.Charges.gaussian
#print axioms ManyRegion.Charges.recurrence
#print axioms ManyRegion.Charges.periods
#print axioms ManyRegion.Charges.tilt_zero
#print axioms ManyRegion.Charges.lattice_endgame
#print axioms ManyRegion.Charges.continuation
#print axioms ManyRegion.Charges.from_cumulants
#print axioms ManyRegion.Charges.lattice_result
#print axioms ManyRegion.Network.network_sum
#print axioms ManyRegion.Network.count
#print axioms ManyRegion.Network.rigid_graph
#print axioms ManyRegion.Network.partition_recovery
