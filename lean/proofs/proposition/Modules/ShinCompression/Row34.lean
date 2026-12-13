import ShinCompression.Row33

namespace ShinCompression

theorem checkRow34 (block : Fin 2) : checkBlock 34 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
