import ShinCompression.Row10

namespace ShinCompression

theorem checkRow11 (block : Fin 8) : checkBlock 11 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
