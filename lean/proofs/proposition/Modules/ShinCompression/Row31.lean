import ShinCompression.Row30

namespace ShinCompression

theorem checkRow31 (block : Fin 3) : checkBlock 31 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
