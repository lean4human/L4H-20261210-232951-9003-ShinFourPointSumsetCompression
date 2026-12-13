import ShinCompression.Row17

namespace ShinCompression

theorem checkRow18 (block : Fin 6) : checkBlock 18 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
