import ShinCompression.Row01

namespace ShinCompression

theorem checkRow02 (block : Fin 10) : checkBlock 2 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
