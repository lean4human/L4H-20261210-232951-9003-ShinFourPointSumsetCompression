import ShinCompression.Row15

namespace ShinCompression

theorem checkRow16 (block : Fin 6) : checkBlock 16 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
