import ShinCompression.Row24

namespace ShinCompression

theorem checkRow25 (block : Fin 4) : checkBlock 25 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
