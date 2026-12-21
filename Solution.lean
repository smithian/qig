module

public import QIG

/-!
# QIG Solution Proof Bridge (`v0.2.0`)

Re-exports the standalone `QIG` library discharging all three flagship quantum-entropy
declarations in `Challenge.lean` (`QIG.data_processing_inequality_quantumRelativeEntropy`,
`QIG.joint_convexity_quantumRelativeEntropy`, and `QIG.strong_subadditivity_vonNeumannEntropy`)
with zero placeholder proofs and standard Lean/Mathlib axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section
