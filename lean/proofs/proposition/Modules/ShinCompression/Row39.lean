import ShinCompression.Row38

namespace ShinCompression

theorem checkRow39 (block : Fin 1) : checkBlock 39 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
