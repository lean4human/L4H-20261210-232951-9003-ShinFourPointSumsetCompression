import ShinCompression.Row06

namespace ShinCompression

theorem checkRow07 (block : Fin 9) : checkBlock 7 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
