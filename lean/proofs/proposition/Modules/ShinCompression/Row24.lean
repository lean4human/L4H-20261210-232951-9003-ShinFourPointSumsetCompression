import ShinCompression.Row23

namespace ShinCompression

theorem checkRow24 (block : Fin 4) : checkBlock 24 block.val = true := by
  fin_cases block <;> decide +kernel

end ShinCompression
