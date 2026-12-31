import SafeSerialFour.ActiveFourCertBase

namespace SafeSerialFour.ActiveFourCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_0_0 : chunk 0 0=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_0_1 : chunk 0 1=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_0_2 : chunk 0 2=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_0_3 : chunk 0 3=true := by decide

end SafeSerialFour.ActiveFourCert
