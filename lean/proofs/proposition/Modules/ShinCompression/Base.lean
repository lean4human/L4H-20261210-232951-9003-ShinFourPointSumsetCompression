import Mathlib

/- Adapted from TrureTuring's ShinFourPointCompression certificate (Apache-2.0)
and loning's Lean4Human proof PR 2 (CC BY 4.0). See the PR for source revisions. -/

namespace ShinCompression

open scoped Pointwise

def sumBits (a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => let x := sumBits a b c h; x ||| (x <<< a) ||| (x <<< b) ||| (x <<< c)

def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => n % 2 + countBits w (n / 2)

def byteCount (n : ℕ) : ℕ := (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4 * (n % 256))) % 16

def countBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => byteCount n + countBytes w (n / 256)

def decode (n : ℕ) : Finset ℤ := n.bitIndices.toFinset.image Int.ofNat

def sumCount (a b c : ℕ) : ℕ :=
  countBytes (11 * c / 8 + 1) (sumBits a b c 11)

/-- Test a block of eight second coordinates for a given first coordinate. -/
def checkBlock (a block : ℕ) : Bool :=
  (List.range 8).all fun i =>
    let b := a + 1 + (8 * block + i)
    (List.range (80 - (a + b))).all fun offset =>
      sumCount a b (a + b + offset) != 347

end ShinCompression
