import ShinCompression.Row19

namespace ShinCompression

theorem checkRow20 (block : Fin 5) : checkBlock 20 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
