import ShinCompression.Row34

namespace ShinCompression

theorem checkRow35 (block : Fin 2) : checkBlock 35 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
