import ShinCompression.Row35

namespace ShinCompression

theorem checkRow36 (block : Fin 1) : checkBlock 36 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
