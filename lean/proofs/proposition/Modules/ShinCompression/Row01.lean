import ShinCompression.Base

namespace ShinCompression

theorem checkRow01 (block : Fin 10) : checkBlock 1 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
