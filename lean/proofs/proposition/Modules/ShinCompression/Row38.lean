import ShinCompression.Row37

namespace ShinCompression

theorem checkRow38 (block : Fin 1) : checkBlock 38 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
