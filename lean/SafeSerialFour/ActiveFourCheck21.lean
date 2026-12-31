import SafeSerialFour.ActiveFourCertBase

namespace SafeSerialFour.ActiveFourCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_4 : chunk 2 4=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_5 : chunk 2 5=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_6 : chunk 2 6=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk_2_7 : chunk 2 7=true := by decide

end SafeSerialFour.ActiveFourCert
