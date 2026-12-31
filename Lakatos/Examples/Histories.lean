/- Every ordered record of n two-way comparisons. The examples share it. -/
namespace Lakatos.Examples

def histories : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (histories n).flatMap fun h => [true :: h, false :: h]

end Lakatos.Examples
