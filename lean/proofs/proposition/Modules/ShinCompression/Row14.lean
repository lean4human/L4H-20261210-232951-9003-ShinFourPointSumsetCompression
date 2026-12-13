import ShinCompression.Row13

namespace ShinCompression

theorem checkRow14 (block : Fin 7) : checkBlock 14 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
