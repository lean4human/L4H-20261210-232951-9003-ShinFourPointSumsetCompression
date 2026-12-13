import ShinCompression.Row18

namespace ShinCompression

theorem checkRow19 (block : Fin 6) : checkBlock 19 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
