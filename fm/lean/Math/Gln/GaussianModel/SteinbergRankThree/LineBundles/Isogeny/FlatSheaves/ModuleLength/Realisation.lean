import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Ultralimit
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Main
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Layers
variable {K : Lin} [Ranked K] {R M : Type} [Ring R] [HasDim R] [AddCommGroup M] [Module R M]

theorem tendsto_realDim_comap [FinMod R M] {A : ℕ → Submodule R M} (h : Tendsto (fun n => realDim (A n)) atTop (𝓝 (realDim (⊤ : Submodule R M))))
    {ι : Type} [Finite ι] (X : Submodule R (ι → M)) : Tendsto (fun n => realDim (X.comap ((A n).subtype.compLeft ι))) atTop (𝓝 (realDim X)) := by
  have i n : Function.Injective ((A n).subtype.compLeft ι) := (A n).injective_subtype.comp_left
  have t := ((h.const_mul (Nat.card ι : ℝ)).sub_const (realDim (⊤ : Submodule R (ι → M)))).add_const (realDim X)
  rw [← realDim_top_fun, sub_self, zero_add] at t
  simp only [realDim_comap_of_injective (i _)]
  refine t.squeeze tendsto_const_nhds (fun n => ?_) fun n => realDim_mono inf_le_right
  have e := realDim_map_of_injective (i n) ⊤
  rw [Submodule.map_top, realDim_top_fun, realDim_top] at e
  linarith [realDim_sup_add_realDim_inf (LinearMap.range ((A n).subtype.compLeft ι)) X, realDim_mono (le_top (a := LinearMap.range ((A n).subtype.compLeft ι) ⊔ X))]

variable [Algebra ℂ R]

variable (K R) in
def RealisesAll : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [FinMod R M], 0 < realDim (⊤ : Submodule R M) → Nonempty (Realisation K R M)

namespace Realisation
variable [Module ℂ M] [IsScalarTower ℂ R M] [FinMod R M]

theorem of_comap {L : Lin} [Ranked L] [Complete L] [Scalars L] (c : HasCompl L) (d : Derived K L) (F : ∀ {ι : Type} [Finite ι], Submodule R (ι → M) → L.Sub ι)
    (rank : ∀ {ι : Type} [Finite ι] (X : Submodule R (ι → M)), rk (F X) = realDim X / realDim (⊤ : Submodule R M))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : Submodule R (ι → M)), F (X ⊓ Y) = F X ⊓ F Y)
    (comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ) (X : Submodule R (κ → M)), F (X.comap (matLin R B)) = comapC B (F X)) :
    Nonempty (Realisation K R M) := by
  have map {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ) (X : Submodule R (ι → M)) : F (X.map (matLin R B)) = mapC B (F X) := by
    refine (eq_of_le_of_rk_le ?_ ?_).symm
    · rw [mapC_le_iff, ← comap, ← inf_eq_left, ← inf, inf_of_le_left (Submodule.le_comap_map ..)]
    · have e := rk_inf_comapC_add_rk_mapC B (F X)
      rw [← show F (ι := κ) ⊥ = ⊥ from rk_eq_zero.1 (by rw [rank, realDim_bot, zero_div]), ← comap, ← inf, rank, rank, Submodule.comap_bot,
        ← realDim_map_add_realDim_inf_ker (matLin R B) X, add_div] at e
      linarith [rank (X.map (matLin R B))]
  have int {ι κ : Type} [Fintype ι] (f : Mat ι κ) : matLin R (M := M) f.toC = f.linearMap R := LinearMap.ext (by simp)
  refine ⟨⟨L, d, .mk' (fun X => F (ofModule.symm X)) (fun _ _ => by rw [← inf]; rfl) ?_ ?_, rank, map, comap⟩⟩
  all_goals intro ι κ _ _ f X; have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  · rw [← mapC_toC (F _) f, ← map, int]; rfl
  · rw [← comapC_toC (F _) f, ← comap, int]; rfl

theorem of_tendsto {A : ℕ → Submodule R M} (ρ : ∀ n, Realisation K R (A n)) (h : Tendsto (fun n => realDim (A n)) atTop (𝓝 (realDim (⊤ : Submodule R M))))
    (p : 0 < realDim (⊤ : Submodule R M)) : Nonempty (Realisation K R M) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists (hyperfilter ℕ) fun n => (ρ n).L
  obtain ⟨_, s⟩ := exists_keepsScalars Λ
  have := Λ.complete
  refine of_comap (hasCompl_lim Λ fun n => (ρ n).hasCompl) (.ultra (fun n => (ρ n).derived) Λ)
    (fun {ι} _ X => Λ.lim fun n => (ρ n).sub (X.comap ((A n).subtype.compLeft ι))) (fun X => ?_) (by simp) fun B X => ?_
  · refine tendsto_nhds_unique (Λ.tendsto_rk _) ?_
    simp only [rk_sub, realDim_top]
    exact ((tendsto_realDim_comap h X).div h p.ne').mono_left Nat.hyperfilter_le_atTop
  · simp only [← s.lim_comapC, ← sub_comapC, ← Submodule.comap_comp]
    exact congrArg Λ.lim (funext fun n => congrArg (fun f => (ρ n).sub (X.comap f)) (LinearMap.ext fun _ => funext (by simp)))

end Realisation

variable [Complete K] [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)]

theorem exists_subfree [Module (Op K)ᵐᵒᵖ M] {r : ℝ} (h : r < realDim (⊤ : Submodule (Op K)ᵐᵒᵖ M)) :
    ∃ A : Submodule (Op K)ᵐᵒᵖ M, EmbedsInFiniteFree (Op K)ᵐᵒᵖ A ∧ r < realDim A := by
  obtain ⟨B, -, g, h⟩ := exists_fg_lt_realDim h
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  rw [← OpDim.map_combine, Submodule.map_top] at h
  generalize OpDim.combine (Op K) x = f at h
  obtain ⟨Y, c⟩ := exists_isCompl (colSpan (LinearMap.ker f))
  have i : Function.Injective (f.domRestrict (columnsOf Y)) := (injective_iff_map_eq_zero _).2 fun v z => by
    rw [← Submodule.coe_eq_zero, ← Submodule.mem_bot (Op K)ᵐᵒᵖ, ← columnsOf_bot, ← c.inf_eq_bot, columnsOf_inf]
    exact ⟨gc_colSpan.le_u_l (LinearMap.ker f) z, v.2⟩
  let e := LinearEquiv.ofInjective _ i
  refine ⟨_, .of_injective e.symm.toLinearMap e.symm.injective, ?_⟩
  have k := rk_sup_le (colSpan (LinearMap.ker f)) Y
  rw [c.sup_eq_top, ← colSpan_top, rk_colSpan, rk_colSpan] at k
  rw [← realDim_top, ← realDim_congr e, realDim_top, realDim_columnsOf]; linarith [realDim_range_add_ker f]

theorem realisesAll [Scalars K] : RealisesAll K (Op K)ᵐᵒᵖ := fun M _ _ _ _ _ p => by
  obtain ⟨r, -, m, t⟩ := exists_seq_strictMono_tendsto' p
  choose A _ l using fun n => exists_subfree (m n).2
  exact Realisation.of_tendsto (fun n => (realises (A n) (by simpa using (m n).1.trans (l n))).some)
    (t.squeeze tendsto_const_nhds (fun n => (l n).le) fun n => realDim_mono le_top) p
