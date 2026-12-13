import ShinCompression.Row29

namespace ShinCompression

theorem checkRow30 (block : Fin 3) : checkBlock 30 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
