/-
Import shim (Z-in-Q kernel, 2026-12-03). Upstream module `P2M.Util` of anthropics/fermats-last-theorem,
commit 6e837e75355538c7f80bab5b956861e86c4eacc2, is already vendored in this repository as
`ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.P2M.Util`.
This module only re-exports that copy, so that the relocated imports of the files vendored here resolve to it;
it declares nothing.
-/
import ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.P2M.Util
