/-
The axioms behind every theorem of the package.

Expected: the soundness theorems use only `propext`, `Classical.choice` and `Quot.sound`
(the three axioms of Lean's standard logic); the theorems that evaluate the data also use
`Lean.ofReduceBool`, the axiom of `native_decide` (trust in the Lean compiler).
No theorem uses `sorryAx`.
-/
import Controls

#print axioms Payne.schur_pos
#print axioms Payne.pdA_sound
#print axioms Payne.marginB_sound
#print axioms Payne.ctrlLoop_sound
#print axioms Payne.netB_sound
#print axioms Payne.leafB_sound
#print axioms Payne.wallB_sound
#print axioms Payne.treeB_sound
#print axioms Payne.chain_find
#print axioms Payne.gridB_sound
#print axioms Payne.Slab.check_sound
#print axioms Payne.farB_sound
#print axioms Payne.Data.slab00_tested
#print axioms Payne.Data.slab01_tested
#print axioms Payne.Data.slab02_tested
#print axioms Payne.Data.slab03_tested
#print axioms Payne.Data.slab04_tested
#print axioms Payne.Data.slab05_tested
#print axioms Payne.Data.slab06_tested
#print axioms Payne.Data.slab07_tested
#print axioms Payne.Data.slab08_tested
#print axioms Payne.Data.slab09_tested
#print axioms Payne.Data.slab10_tested
#print axioms Payne.Data.slab11_tested
#print axioms Payne.Data.slab00_certified
#print axioms Payne.Data.slab01_certified
#print axioms Payne.Data.slab02_certified
#print axioms Payne.Data.slab03_certified
#print axioms Payne.Data.slab04_certified
#print axioms Payne.Data.slab05_certified
#print axioms Payne.Data.slab06_certified
#print axioms Payne.Data.slab07_certified
#print axioms Payne.Data.slab08_certified
#print axioms Payne.Data.slab09_certified
#print axioms Payne.Data.slab10_certified
#print axioms Payne.Data.slab11_certified
#print axioms Payne.Data.far_tested
#print axioms Payne.Data.data_tested
#print axioms Payne.Data.finite_statements_of_theorem5
#print axioms Payne.Data.control_no_multipliers
#print axioms Payne.Data.control_margin
#print axioms Payne.Data.control_coefficient
#print axioms Payne.Data.control_parity
#print axioms Payne.Data.control_interval
#print axioms Payne.Data.control_wall
#print axioms Payne.Data.control_far
#print axioms Payne.Data.control_chain
#print axioms Payne.Data.control_zero_box
#print axioms Payne.Data.control_zero_denominator
