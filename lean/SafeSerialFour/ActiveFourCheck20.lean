import SafeSerialFour.ActiveFourCertBase

namespace SafeSerialFour.ActiveFourCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_0 : chunk 2 0=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_1 : chunk 2 1=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_2 : chunk 2 2=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_3 : chunk 2 3=true := by decide

end SafeSerialFour.ActiveFourCert
