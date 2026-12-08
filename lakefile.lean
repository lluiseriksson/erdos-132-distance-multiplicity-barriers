import Lake
open Lake DSL

package erdos132 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Erdos132DistanceBarriers where
  srcDir := "lean"

@[default_target]
lean_lib Erdos132Certs where
  srcDir := "lean"
