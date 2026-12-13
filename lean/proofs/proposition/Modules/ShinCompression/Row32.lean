import ShinCompression.Row31

namespace ShinCompression

theorem checkRow32 (block : Fin 2) : checkBlock 32 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
