import ShinCompression.Row02

namespace ShinCompression

theorem checkRow03 (block : Fin 10) : checkBlock 3 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
