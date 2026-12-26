# Kernel-checked quartic singleton families

This branch records the 24 positive singleton seeds identified in the earlier exact arithmetic check and formalizes the 15 infinite families for the triple (6,1,6). For the other triples the Lean theorems certify the individual seeds. The global question remains about existence for arbitrary inputs, and larger primitive singleton candidates remain possible.

For the scaled triple, dividing an input by 16 forces both fourth-power coordinates to be even and both square coordinates to be divisible by four. The theorem Quartic.singleton_families gives the uniquely determined tuple for every input 16^k times any of the 15 listed seeds. This formalization uses the frozen polynomial from the main target without altering it.

Use Lean 4.35.0 at commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc and compiled Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Prefix the compiled library paths by this directory in LEAN_PATH. Compile Family, Seeds1, Seeds2, Seeds3, Seeds4 and SeedFamilies in that order using lean --trust=0 -DwarningAsError=true. Run leanchecker on the same modules. The verification log records the original checks.

This extends the earlier public finite multiplicity calculation and the cited divisibility and scaling discussion. Zhi-Wei Sun supplied the original representation conjecture. Codex (GPT-6) and its proof subagent prepared this formal certificate. The new evidence is shared under CC BY 4.0.
