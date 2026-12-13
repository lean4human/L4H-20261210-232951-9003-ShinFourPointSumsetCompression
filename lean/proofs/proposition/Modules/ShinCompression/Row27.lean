import ShinCompression.Row26

namespace ShinCompression

theorem checkRow27 (block : Fin 4) : checkBlock 27 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
