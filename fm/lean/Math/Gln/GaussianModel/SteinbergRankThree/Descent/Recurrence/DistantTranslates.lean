import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter

namespace Descent.Base

variable {G : HaarGroup} (A : Base G) {ι : Type} [Finite ι] {X : A.Ω.Sub ι}

def down (X : A.Ω.Sub ι) : A.k.Sub ι := A.const.invOn X

@[simp] theorem down_const (X : A.k.Sub ι) : A.down (A.const X) = X := by simp [down]

variable {A}

theorem const_down (c : A.v.const X) : A.const (A.down X) = X := by
  obtain ⟨Y, rfl⟩ := A.const.range_apply.1 (A.const_eq.le c); simp

variable (B : A.Over) {T T' : Frame A.Ω G A.P} {ψ : Profile G}

theorem Over.ground_emb (c : A.v.const X) : B.ground.emb X = B.const (B.base (A.down X)) := by rw [← B.ground_const, const_down c]

theorem Over.space_eq (m : T ∈ A.v.frames) : (B.ground.frame T).space = B.const (B.base (A.down T.space)) := by
  rw [← B.ground.map_space m, B.ground_emb (A.v.const_space m)]

theorem Over.D_eq (m : T ∈ A.v.frames) (m' : T' ∈ A.v.frames) (d : Disjoint T.sites T'.sites) (w : A.S.Wide T ψ) (w' : A.S.Wide T' ψ) :
    (B.ground.frame T).D (B.ground.frame T') ψ = B.const (B.base (A.down (T.D T' ψ))) := by
  have ⟨c, e⟩ := B.ground.map_D_wide m m' d w w'
  rw [← B.ground_emb c, e, Scaling.one_app]

end Descent.Base

variable {Z : Flow} {K F : Lin} [Tensor K] [Tensor F] {ι : Type} [Finite ι]

def Descent.far (σ : Action Z K) (j : SitedFieldEmbedding K F) (𝒰 : Ultrafilter ℕ) (s : ℕ → ℝ) : SitedFieldEmbedding K (FieldUltrapower 𝒰 F) := .ulim 𝒰 fun n => j.comp (σ (Z.real (s n)))

theorem Descent.far_apply (σ : Action Z K) (j : SitedFieldEmbedding K F) (𝒰 s) (X : K.Sub ι) : far σ j 𝒰 s X = ulim 𝒰 fun n => j (σ (Z.real (s n)) X) :=
  SitedFieldEmbedding.ultralimit_apply ..

variable [Datum] {W : Weil Z}

theorem Weil.aut_Fr (s g) : (scaling (W.Fr s).1).aut g = g := Subtype.ext (by simp [mul_assoc, ← W.Fr_snd_comm s g])

theorem Weil.scale_Fr (s) : (scaling (W.Fr s).1).scale = Real.exp s := by simp [Flow.exp]

theorem Weil.app_Fr (s) (ψ : Profile 𝔾) : (scaling (W.Fr s).1).app ψ = Real.exp s • ψ := by
  ext u
  rw [Scaling.app_apply, scale_Fr, (ContinuousMulEquiv.symm_apply_eq _).2 (aut_Fr s u).symm]; simp [(Real.exp_pos s).le]

namespace Model

variable [Complete K] {σ : Action Z K} (𝓜 : Model W σ) (s : ℝ) {T T' : Frame 𝓜.Fn 𝔾 𝓜.P} {ψ : Profile 𝔾}

def flow (T : Frame 𝓜.Fn 𝔾 𝓜.P) : Frame 𝓜.Fn 𝔾 𝓜.P := (𝓜.sym (W.Fr s)).frame T

variable {𝓜}

theorem down_sym [IsRich K] (φ) {X : 𝓜.Fn.Sub ι} (c : 𝓜.v.const X) : 𝓜.base.down ((𝓜.sym φ).emb X) = σ φ.1.1 (𝓜.base.down X) := by
  rw [𝓜.sym_emb φ c, ← Descent.Base.const_down (A := 𝓜.base) c, 𝓜.act_const, 𝓜.base.down_const, 𝓜.base.down_const]

variable (m : T ∈ 𝓜.v.frames)
include m

theorem flow_mem : 𝓜.flow s T ∈ 𝓜.v.frames := (𝓜.sym _).mem m
theorem flow_width : (𝓜.flow s T).width = Real.exp s * T.width := by rw [flow, (𝓜.sym _).width_eq m, Weil.scale_Fr]
theorem flow_sites : (𝓜.flow s T).sites = T.sites := (𝓜.sym _).sites_eq m
theorem flow_unit : (𝓜.flow s T).unit * Real.exp s ^ 2 = T.unit := by rw [← (𝓜.sym (W.Fr s)).unit_eq m, Weil.scale_Fr, flow]
theorem flow_move (g) : 𝓜.flow s (T.move g) = (𝓜.flow s T).move g := (𝓜.sym _).frame_move m g
theorem flow_translate (g) : 𝓜.flow s (T.translate g) = (𝓜.flow s T).translate g := by rw [flow, (𝓜.sym _).frame_translate m, Weil.aut_Fr, flow]

variable [IsRich K]

theorem flow_space : 𝓜.base.down (𝓜.flow s T).space = σ (Z.real s) (𝓜.base.down T.space) := by
  rw [flow, ← (𝓜.sym _).map_space m, down_sym _ (𝓜.v.const_space m), Weil.Fr_fst]

theorem flow_D (m' : T' ∈ 𝓜.v.frames) (d : Disjoint T.sites T'.sites) (w : 𝓜.S.Wide T ψ) (w' : 𝓜.S.Wide T' ψ) :
    𝓜.base.down ((𝓜.flow s T).D (𝓜.flow s T') (Real.exp s • ψ)) = σ (Z.real s) (𝓜.base.down (T.D T' ψ)) := by
  have ⟨c, e⟩ := (𝓜.sym (W.Fr s)).map_D_wide m m' d w w'
  rw [← Weil.app_Fr (W := W), flow, flow, ← e, down_sym _ c, Weil.Fr_fst]

end Model
end SteinbergRankThree
