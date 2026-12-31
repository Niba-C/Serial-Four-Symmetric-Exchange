import SafeSerialFour.ActiveFourCertBase

namespace SafeSerialFour.ActiveFourCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_0 : chunk 1 0=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_1 : chunk 1 1=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_2 : chunk 1 2=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_3 : chunk 1 3=true := by decide

end SafeSerialFour.ActiveFourCert
