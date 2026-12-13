import ShinCompression.Row03

namespace ShinCompression

theorem checkRow04 (block : Fin 9) : checkBlock 4 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
