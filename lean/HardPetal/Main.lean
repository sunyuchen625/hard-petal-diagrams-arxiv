import HardPetal.Basic
import HardPetal.Moves
import HardPetal.Obstruction
import HardPetal.LinearFamily
import HardPetal.GammaSuperRigid
import HardPetal.UnknotSpectrum
import HardPetal.OmegaSpectrum
import HardPetal.FigureEightCounts
import HardPetal.InsertionCounts
import HardPetal.Mirror
import HardPetal.Lemma21

#print axioms HardPetal.closed_set_unreachable
#print axioms HardPetal.rigid_orbit_locks
#print axioms HardPetal.super_rigid_locks
#print axioms HardPetal.super_rigid_locks_auto
#print axioms HardPetal.rigid_orbit_locks_canon
#print axioms HardPetal.StepM.preserves_isPetalWord
#print axioms HardPetal.linearWord_isPetalWord
#print axioms HardPetal.linearWord_hard_all
#print axioms HardPetal.trefoil_L7_excess_two
#print axioms HardPetal.L11_excess_two
#print axioms HardPetal.L15_excess_two
#print axioms HardPetal.L9_reduces
#print axioms HardPetal.L9_super_rigid_locks
#print axioms HardPetal.L9_excess_four
#print axioms HardPetal.L13_reduces
#print axioms HardPetal.L13_super_rigid_locks
#print axioms HardPetal.L13_excess_four
#print axioms HardPetal.omega9_one_insertion
#print axioms HardPetal.omega9_excess_two
#print axioms HardPetal.omega11_one_insertion
#print axioms HardPetal.omega11_excess_two
#print axioms HardPetal.adams11_excess_two
#print axioms HardPetal.omega13_excess_two
#print axioms HardPetal.omega15_one_insertion
#print axioms HardPetal.omega15_excess_two
#print axioms HardPetal.Omega.plusWord_valid
#print axioms HardPetal.Omega.minusWord_valid
#print axioms HardPetal.Omega.plus_table_one
#print axioms HardPetal.Omega.minus_table_one
#print axioms HardPetal.Omega.plus_blocker
#print axioms HardPetal.Omega.minus_blocker
#print axioms HardPetal.Omega.plus_rigid
#print axioms HardPetal.Omega.minus_rigid
#print axioms HardPetal.Omega.Rigid.component
#print axioms HardPetal.Omega.plus_reduces
#print axioms HardPetal.Omega.minus_reduces
#print axioms HardPetal.Omega.peak_to_zero
#print axioms HardPetal.Omega.excess_two
#print axioms HardPetal.Omega.plus_one_insertion
#print axioms HardPetal.Omega.minus_one_insertion
#print axioms HardPetal.Omega.requires_insertion
#print axioms HardPetal.Omega.min_insertions
#print axioms HardPetal.gamma_excess_four
#print axioms HardPetal.gamma13_nonincreasing
#print axioms HardPetal.gamma13_zero_insertions
#print axioms HardPetal.gamma_insertion_excess_chain
#print axioms HardPetal.gamma_min_insertions_chain
#print axioms HardPetal.gamma_insertion_peaks_to_zero

#print axioms HardPetal.FigureEight.bounded_reduction
#print axioms HardPetal.FigureEight.tableS1
#print axioms HardPetal.FigureEight.tableS1_sizes
#print axioms HardPetal.FigureEight.row_unique
#print axioms HardPetal.FigureEight.nonincreasing_length
#print axioms HardPetal.FigureEight.no_seven
#print axioms HardPetal.ReachableBounded.exists_insertion_count
#print axioms HardPetal.FigureEight.seven_requires_insertion
#print axioms HardPetal.FigureEight.one_insertion_reduction
#print axioms HardPetal.FigureEight.f_locks
#print axioms HardPetal.FigureEight.f_reduces
#print axioms HardPetal.FigureEight.f_excess_four
#print axioms HardPetal.Insertions.leastPeak
#print axioms HardPetal.Insertions.excess
#print axioms HardPetal.FigureEight.insertion_excess_chain
#print axioms HardPetal.FigureEight.layer_exact
#print axioms HardPetal.FigureEight.representative_exact
#print axioms HardPetal.FigureEight.Layers.census_counts
#print axioms HardPetal.FigureEight.census_other_lengths
#print axioms HardPetal.FigureEight.Layers.third_checked
#print axioms HardPetal.FigureEight.Layers.endpoint_orbit
#print axioms HardPetal.FigureEight.third_other_lengths
#print axioms HardPetal.FigureEight.third_layer_exact
#print axioms HardPetal.FigureEight.third_seven_exact
#print axioms HardPetal.FigureEight.third_seven_orbit
#print axioms HardPetal.FigureEight.Layers.fourth_checked
#print axioms HardPetal.FigureEight.Layers.fourth_orbit_sizes
#print axioms HardPetal.FigureEight.Layers.replay
#print axioms HardPetal.FigureEight.Layers.record_count
#print axioms HardPetal.FigureEight.fourth_other_lengths
#print axioms HardPetal.FigureEight.fourth_layer_exact
#print axioms HardPetal.FigureEight.fourth_seven_orbits
#print axioms HardPetal.FigureEight.fourth_reaches_new_rep
#print axioms HardPetal.FigureEight.target_to_new_rep
#print axioms HardPetal.FigureEight.f_requires_three
#print axioms HardPetal.FigureEight.min_insertions_chain
#print axioms HardPetal.FigureEight.v_reduces
#print axioms HardPetal.FigureEight.v_excess_zero
#print axioms HardPetal.FigureEight.L5_cyclic_cut_deletion
#print axioms HardPetal.InsertionCounts.f_counts
#print axioms HardPetal.InsertionCounts.gamma_counts
#print axioms HardPetal.compWord_reachableBounded_iff
#print axioms HardPetal.compWord_hasLeastPeak
#print axioms HardPetal.compWord_hasExcess
#print axioms HardPetal.mirror_linearWord_hard_all
#print axioms HardPetal.Omega.orbit_admits_deletion_iff
#print axioms HardPetal.Omega.onFullEvenArc_of_onEvenArc
#print axioms HardPetal.Omega.paired_of_fullEvenArc
#print axioms HardPetal.Omega.basepoint_not_on_fullEvenArc
#print axioms HardPetal.Omega.lemma21_evenArc
#print axioms HardPetal.FigureEight.tableS1_exact_reachable
#print axioms HardPetal.FigureEight.tableS1_reps_lex_min
#print axioms HardPetal.FigureEight.sevenEndpoints_named_list
