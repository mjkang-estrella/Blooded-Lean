-- Must be rejected. Arguments must bind in order through nested lambdas. True value: 21.
example : (fun a b => (fun b a => a * 10 + b) a b) 1 2 = 12 := by decide +kernel
