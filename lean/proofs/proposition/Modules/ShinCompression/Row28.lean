import ShinCompression.Row27

namespace ShinCompression

theorem checkRow28 (block : Fin 3) : checkBlock 28 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
