import ShinCompression.Row21

namespace ShinCompression

theorem checkRow22 (block : Fin 5) : checkBlock 22 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
