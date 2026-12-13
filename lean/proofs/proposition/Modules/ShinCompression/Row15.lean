import ShinCompression.Row14

namespace ShinCompression

theorem checkRow15 (block : Fin 7) : checkBlock 15 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
