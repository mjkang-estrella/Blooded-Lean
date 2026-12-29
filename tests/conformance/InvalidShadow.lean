-- Must be rejected. A closure must keep the y that was in scope when it was created. True value: 105.
example : (let y := 5; let f := fun x => x + y; let y := 100; f y) = 200 := by decide +kernel
