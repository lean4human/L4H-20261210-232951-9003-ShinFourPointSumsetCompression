import ShinCompression.Row05

namespace ShinCompression

theorem checkRow06 (block : Fin 9) : checkBlock 6 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
