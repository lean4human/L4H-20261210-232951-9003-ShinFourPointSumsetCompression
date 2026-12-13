import ShinCompression.Row32

namespace ShinCompression

theorem checkRow33 (block : Fin 2) : checkBlock 33 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
