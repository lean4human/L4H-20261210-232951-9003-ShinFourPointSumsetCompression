import ShinCompression.Row20

namespace ShinCompression

theorem checkRow21 (block : Fin 5) : checkBlock 21 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
