import CompletionInverse

/-! Test positive, negative and very large cores with the executable inverse. -/

#eval [0,1,4,9,32,64,96,128,1024,163840000].map CompletionInverse.solve
#eval CompletionInverse.solve (2^44*5^12)

/-- One certificate beyond both the complete 200 million range and the exponent grid. -/
theorem no_completion_large_example : CompletionInverse.solve (2^44*5^12)=none := by
  apply (CompletionInverse.solve_none_iff _).mpr
  rintro ⟨n,h,eq⟩
  have cert : CoreRows.cell [] (2^44*5^12) 3244144069407534776744210108586252652729568375775359945681693959960661010996088734676528692236=true := by decide +kernel
  exact List.not_mem_nil (CoreRows.cell_sound cert h eq)

#print axioms no_completion_large_example
