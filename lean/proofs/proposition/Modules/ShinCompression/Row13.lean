import ShinCompression.Row12

namespace ShinCompression

theorem checkRow13 (block : Fin 7) : checkBlock 13 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
