module
public import Erdos68.Settings
import Erdos68.Compute
set_option maxHeartbeats 0
namespace E68
@[expose] public noncomputable def fact : Nat := factor% 10500
end E68
