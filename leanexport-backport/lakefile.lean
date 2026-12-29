import Lake
open Lake DSL
package leanexportBackport
lean_lib LeanExport where
  globs := #[.submodules `LeanExport]
@[default_target]
lean_exe leanexport where
  root := `Main
