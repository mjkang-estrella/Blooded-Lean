-- Must be rejected. A user Bool with its constructors in the other order. True value: 10.
namespace My
inductive Bool where | true | false
def Bool.num : My.Bool → Nat | .true => 10 | .false => 20
end My
example : My.Bool.true.num = 20 := by decide +kernel
