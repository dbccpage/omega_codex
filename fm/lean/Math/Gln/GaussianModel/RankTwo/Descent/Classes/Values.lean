import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (x : Point Ω Ω') {X : Sys Ω} {N A : Ω.Sub Unit}

@[simp] theorem kernel_le_source_iff : (sys N A).kernel ≤ (sys N A).source ↔ A ≤ N := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A
  simp [n, a]

theorem map_toPPoint_sys (N A : Ω.Sub Unit) : (sys N A).map (x.toPPoint ⊤) = sys (x N) (x A) := Sys.map_sys _ trivial trivial

def sysAt : Sys Ω →* Sys Ω' where
  toFun := .map (x.toPPoint ⊤)
  map_one' := Sys.map_one _
  map_mul' X Y := by
    obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    simp only [sys_mul n a n' a', map_toPPoint_sys]
    rw [sys_mul (x.on n) (x.on a) (x.on n') (x.on a'), x.map_inf_of_indep (On.indep_compl n n'), x.map_sup_of_indep (On.indep_compl a a')]

@[simp] theorem sysAt_sys (N A : Ω.Sub Unit) : sysAt x (sys N A) = sys (x N) (x A) := map_toPPoint_sys ..

theorem rank_sysAt (l : X.kernel ≤ X.source) : (sysAt x X).rank = X.rank := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [kernel_le_source_iff] at l
  simp [exc, l, x.mono l]

@[simp] theorem size_sysAt (X : Sys Ω) : (sysAt x X).size = X.size := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp

theorem funSys_eq (X) : Fun.sys x X = sysAt (Fun.point x) X := rfl

theorem funSys_mul (X Y) : Fun.sys x (X * Y) = Fun.sys x X * Fun.sys x Y := (sysAt _).map_mul X Y

variable {E : Lin} [Tensor E] {f : SitedFieldEmbedding E Ω} {f' : SitedFieldEmbedding E Ω'} {ι : Type} [Finite ι] {x}

theorem funPoint_toPoint (f : SitedFieldEmbedding E Ω) (Y : (Fun E).Sub ι) : Fun.point f.toPoint Y = Fun.map f Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  simp

theorem funPoint_map (e : x.comp f.toPoint = f'.toPoint) (Y : (Fun E).Sub ι) : Fun.point x (Fun.map f Y) = Fun.map f' Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  have (X : E.Sub ι) : x (f X) = f' X := congr($e X)
  simp [this]

theorem funPoint_const (x : Point Ω Ω') (X : Ω.Sub ι) : Fun.point x (Fun.const Ω X) = Fun.const Ω' (x X) := Point.uprod_udiag ..

theorem funSys_funSys (e : x.comp f.toPoint = f'.toPoint) (Y) : Fun.sys x (Fun.sys f.toPoint Y) = Fun.sys f'.toPoint Y := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  simp only [map_toPPoint_sys, funPoint_toPoint, funPoint_map e]

theorem _root_.RankTwoForms.Surf.IsChange.exists_funSys [Complete E] [Complete Ω] {S : Surf E} {T : Surf Ω} (h : S.IsChange T f) :
    ∃ e : Change S.V T.V, ∀ X, e.sys X = Fun.sys f.toPoint X := h.imp fun e q X => by
  rw [Change.sys, q]
  exact (congrArg₂ sys (funPoint_toPoint f _) (funPoint_toPoint f _)).symm

end RankTwoForms.Descent
