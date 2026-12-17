import MAATSO10.Coordinates
namespace MAAT
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem phiN : nZ cayleyCoeff = 336 := by decide +kernel
theorem phiC : cZ cayleyCoeff = 1344 := by decide +kernel
theorem phiT : tZ cayleyCoeff = 9408 := by decide +kernel
theorem unitN : nZ simpleCoeff = 24 := by decide +kernel
theorem unitC : cZ simpleCoeff = 0 := by decide +kernel
theorem unitT : tZ simpleCoeff = 96 := by decide +kernel
end MAAT
