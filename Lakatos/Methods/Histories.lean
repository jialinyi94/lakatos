/- Every ordered record of n two-way comparisons. -/
namespace Lakatos.Methods

def histories : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (histories n).flatMap fun h => [true :: h, false :: h]

end Lakatos.Methods
