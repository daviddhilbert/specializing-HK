import SpecializingHK.PaperI.Section2.Logic.PointedRV
import SpecializingHK.PaperI.Section2.Local.Pair
import SpecializingHK.PaperI.Section2.Local.Ord
import SpecializingHK.PaperI.Section2.Local.Haar
import SpecializingHK.PaperI.Section2.Local.RVCount
import SpecializingHK.PaperI.Section2.Local.IntegrationTest
import SpecializingHK.PaperI.Section2.Setting
import SpecializingHK.PaperI.Section2.Inputs
import SpecializingHK.PaperI.Section2.Zariski
import SpecializingHK.PaperI.Section2.GammaStructure
import SpecializingHK.PaperI.Section2.NormalFormModels
import SpecializingHK.PaperI.Section2.DivisibleHull
import SpecializingHK.PaperI.Section2.Presentations
import SpecializingHK.PaperI.Section2.Tensor
import SpecializingHK.PaperI.Section2.Decompositions
import SpecializingHK.PaperI.Section2.Resolutions
import SpecializingHK.PaperI.Section2.Isp
import SpecializingHK.PaperI.Section2.BaseExtension
import SpecializingHK.PaperI.Section2.Bridge
import SpecializingHK.PaperI.Section2.ResolutionIntegral
import SpecializingHK.PaperI.Section2.Remark87
import SpecializingHK.PaperI.Section2.LaurentBase
import SpecializingHK.PaperI.Section2.Remark87Laurent
import SpecializingHK.PaperI.Section2.VFIsoClasses
import SpecializingHK.PaperI.Section2.Paper

/-!
# Paper I, Section 2 · Preliminaries

Lean formalization of Section 2 of *Specialization of the Hrushovski-Kazhdan integral to local
fields* (paper I of specializing-HK, `paper/specializing-hk.tex`). Internal declarations are in
the namespace `SpecializingHK.PaperI.Section2`; the statements in the paper's numbering are
`SpecializingHK.PaperI.<kind>_2_<n>`, as planned in the blueprint, in the module
`SpecializingHK.PaperI.Section2.Paper`.

* `Logic.PointedRV`: the language `L_RV(ϖ)`, the `L_RV`-structure of a valued field, mixed
  variables, and the formulas of the integration test.
* `Local.*`: pointed nonarchimedean local fields, the normalized order, the normalized Haar
  measure and its products, and equation (4.1) (§4.1 of the paper; used by Section 4).
* `Setting`: the ambient model and the bases of §2.1, and Notation 2.1.
* `Inputs`, `Zariski`, `GammaStructure`, `DivisibleHull`, `Presentations`, `Tensor`: the
  statements of §2 that need adapters from the pinned packages.
-/
