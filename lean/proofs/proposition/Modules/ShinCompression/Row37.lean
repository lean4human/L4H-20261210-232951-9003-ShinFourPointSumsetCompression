import ShinCompression.Row36

namespace ShinCompression

theorem checkRow37 (block : Fin 1) : checkBlock 37 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
