import ShinCompression.Row04

namespace ShinCompression

theorem checkRow05 (block : Fin 9) : checkBlock 5 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
