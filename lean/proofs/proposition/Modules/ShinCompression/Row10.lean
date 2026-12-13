import ShinCompression.Row09

namespace ShinCompression

theorem checkRow10 (block : Fin 8) : checkBlock 10 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
