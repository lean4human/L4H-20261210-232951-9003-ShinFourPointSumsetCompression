import ShinCompression.Row28

namespace ShinCompression

theorem checkRow29 (block : Fin 3) : checkBlock 29 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
