import ShinCompression.Row07

namespace ShinCompression

theorem checkRow08 (block : Fin 8) : checkBlock 8 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
