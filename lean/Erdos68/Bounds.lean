/- The concrete determinant witnesses. This module imports no real analysis. -/
module
public import Erdos68.Enclosed
import Erdos68.Find
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 30000000
set_option Elab.async false
namespace E68

private noncomputable def w : Nat × Nat × Nat × Nat :=
  witness% 3000000 1 headTotal val1 val2 val3 val4 val6 val9 val13 val18 val24 val32 val41 val51 val62 val74 val87 val101 val116 val132 val148
public theorem numerical : Witness scale lower 353 1 (10^3000000) :=
  .intro w.1 w.2.1 w.2.2.1 w.2.2.2 (by decide +kernel)

private noncomputable def z : Nat × Nat × Nat × Nat :=
  witness% 220000 1000000 headTotal val1 val2 val3 val4 val6 val9 val13 val18 val24 val32 val41 val51 val62 val74 val87 val101 val116 val132 val148
public theorem numericalScaled : Witness scale lower 353 bigFact (10^220000) :=
  .intro z.1 z.2.1 z.2.2.1 z.2.2.2 (by decide +kernel)

public theorem decimalCheck :
    lower * 10^60 / scale = 1253498755699953471643360937905798940369232208332013417063834 ∧
    (lower+353) * 10^60 / scale = 1253498755699953471643360937905798940369232208332013417063834 ∧
    lower % 10^20 = 29121363913480027799 := by decide +kernel

#print axioms numerical
#print axioms numericalScaled
#print axioms decimalCheck
end E68
