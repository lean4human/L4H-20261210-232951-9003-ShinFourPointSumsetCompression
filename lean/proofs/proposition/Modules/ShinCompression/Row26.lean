import ShinCompression.Row25

namespace ShinCompression

theorem checkRow26 (block : Fin 4) : checkBlock 26 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
