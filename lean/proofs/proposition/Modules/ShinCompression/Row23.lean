import ShinCompression.Row22

namespace ShinCompression

theorem checkRow23 (block : Fin 5) : checkBlock 23 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
