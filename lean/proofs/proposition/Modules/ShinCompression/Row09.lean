import ShinCompression.Row08

namespace ShinCompression

theorem checkRow09 (block : Fin 8) : checkBlock 9 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
