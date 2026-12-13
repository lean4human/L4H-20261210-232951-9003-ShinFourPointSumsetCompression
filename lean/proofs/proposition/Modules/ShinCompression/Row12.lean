import ShinCompression.Row11

namespace ShinCompression

theorem checkRow12 (block : Fin 7) : checkBlock 12 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
