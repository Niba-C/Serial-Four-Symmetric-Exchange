import SafeSerialFour.ActiveFourCertBase

namespace SafeSerialFour.ActiveFourCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_4 : chunk 1 4=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_5 : chunk 1 5=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_6 : chunk 1 6=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_1_7 : chunk 1 7=true := by decide

end SafeSerialFour.ActiveFourCert
