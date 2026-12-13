import ShinCompression.Row16

namespace ShinCompression

theorem checkRow17 (block : Fin 6) : checkBlock 17 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
