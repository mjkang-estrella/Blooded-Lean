import Lean
open Lean

/-- Compiled code calls the function that frees a file directly. -/
@[noinline, export plug_free] unsafe def plugFree (region : CompactedRegion) : IO Unit := region.free
