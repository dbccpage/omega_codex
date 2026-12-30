import Gln.GaussianModel.Foundations.CompactLieGroups.TangentSpace

noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function
open scoped RealInnerProductSpace
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

theorem exists_faithful : ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ Injective ρ :=
  have ⟨_, n, h⟩ := IsLie.out (G := G)
  have ⟨n, ρ, c, u, k⟩ := Galois.exists_rep n
  ⟨n, ρ, c, u, ρ.ker_eq_bot_iff.1 (h _ k)⟩

structure Embedded where
  A : Type
  [alg : CStarAlgebra A]
  [fin : FiniteDimensional ℂ A]
  τ : A →L[ℝ] ℝ
  trace : Galois.IsTrace τ
  ρ : G →* A
  cont : Continuous ρ
  unit (g) : star (ρ g) = ρ g⁻¹
  inj : Injective ρ
attribute [instance] Embedded.alg Embedded.fin

open scoped Matrix.Norms.L2Operator in
@[irreducible] def embedded : Embedded G := Classical.choice <|
  have ⟨n, ρ, c, u, i⟩ := exists_faithful G
  have ⟨τ, t⟩ := Galois.exists_isTrace n
  ⟨Matrix (Fin n) (Fin n) ℂ, τ, t, ρ, c, u, i⟩

attribute [local instance] ratAlgebra

def Alg : Type := tangent (embedded G).cont

variable {G} {X Y : Alg G}
namespace Alg

abbrev core : InnerProductSpace.Core ℝ (tangent (embedded G).cont) :=
  have z (X : tangent (embedded G).cont) (h : -(embedded G).τ (X * X) ≤ 0) : X = 0 :=
    Subtype.ext ((embedded G).trace.eq_zero _ (by simpa [star_of_mem_tangent _ (embedded G).unit X.2] using h))
  { inner X Y := -(embedded G).τ (X * Y)
    conj_inner_symm X Y := by simp [(embedded G).trace.comm X]
    re_inner_nonneg X := (le_total _ _).elim id fun h => by simp [z X h]
    add_left := by simp [add_mul, add_comm]
    smul_left := by simp
    definite X h := z X h.le }

instance : NormedAddCommGroup (Alg G) := (core (G := G)).toNormedAddCommGroup
instance : InnerProductSpace ℝ (Alg G) := InnerProductSpace.ofCore (core (G := G)).toCore
instance instAddCommGroup : AddCommGroup (Alg G) := NormedAddCommGroup.toAddCommGroup
instance : Module ℝ (Alg G) := NormedSpace.toModule
instance : FiniteDimensional ℝ (Alg G) := inferInstanceAs (FiniteDimensional ℝ (tangent (embedded G).cont))

def mat : Alg G →ₗ[ℝ] (embedded G).A := (tangent (embedded G).cont).subtype
theorem mat_mem (X : Alg G) : mat X ∈ tangent (embedded G).cont := X.2
theorem mat_injective : Injective (mat (G := G)) := Subtype.val_injective
theorem inner_def (X Y : Alg G) : ⟪X, Y⟫ = -(embedded G).τ (mat X * mat Y) := rfl

instance : Bracket (Alg G) (Alg G) := ⟨fun X Y => ⟨_, lie_mem_tangent _ X.mat_mem Y.mat_mem⟩⟩
theorem mat_lie (X Y : Alg G) : mat ⁅X, Y⁆ = mat X * mat Y - mat Y * mat X := rfl

instance : LieRing (Alg G) where
  add_lie _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring)
  lie_add _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring)
  lie_self _ := mat_injective (by simp [mat_lie])
  leibniz_lie _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring)

instance : LieAlgebra ℝ (Alg G) where
  lie_smul _ _ _ := mat_injective (by simp [mat_lie, smul_sub])

theorem isEmbedding_rep : IsEmbedding (embedded G).ρ := ((embedded G).cont.isClosedEmbedding (embedded G).inj).isEmbedding
theorem isEmbedding_mat : IsEmbedding (mat (G := G)) :=
  ((mat (G := G)).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 mat_injective)).isEmbedding

end Alg
open Alg

@[irreducible] def Exp (X : Alg G) : G := (X.mat_mem 1).choose

theorem Alg.rep_Exp (X : Alg G) : (embedded G).ρ (Exp X) = exp (mat X) := by rw [Exp, (X.mat_mem 1).choose_spec, one_smul]

@[fun_prop] theorem continuous_Exp : Continuous (Exp (G := G)) :=
  isEmbedding_rep.continuous_iff.2 <| (exp_continuous.comp isEmbedding_mat.continuous).congr fun X => (rep_Exp X).symm

@[simp] theorem Exp_zero : Exp (0 : Alg G) = 1 := (embedded G).inj (by simp [rep_Exp])
theorem Exp_zsmul (k : ℤ) (X : Alg G) : Exp (k • X) = Exp X ^ k := (embedded G).inj (by rw [exp_zsmul_eq (rep_Exp X), rep_Exp, map_zsmul])
theorem Exp_nsmul (k : ℕ) (X : Alg G) : Exp (k • X) = Exp X ^ k := by simpa using Exp_zsmul k X
@[simp] theorem Exp_neg (X : Alg G) : Exp (-X) = (Exp X)⁻¹ := by simpa using Exp_zsmul (-1) X

theorem Exp_add (h : ⁅X, Y⁆ = 0) : Exp (X + Y) = Exp X * Exp Y := (embedded G).inj <| by
  simpa [rep_Exp] using exp_add_of_commute (x := mat X) (y := mat Y) (sub_eq_zero.1 (by rw [← mat_lie, h, map_zero]))

theorem Exp_add_smul (s t : ℝ) (X : Alg G) : Exp ((s + t) • X) = Exp (s • X) * Exp (t • X) := by rw [add_smul, Exp_add (by simp)]

theorem eq_of_Exp_eq (h : ∀ t : ℝ, Exp (t • X) = Exp (t • Y)) : X = Y :=
  mat_injective (eq_of_exp_eq fun t => by simpa [rep_Exp] using congr((embedded G).ρ $(h t)))

theorem tendsto_Exp : Tendsto Exp (𝓝 0) (𝓝 (1 : G)) := continuous_Exp.tendsto' 0 1 Exp_zero

theorem map_Exp_nhds : map Exp (𝓝 0) = 𝓝 (1 : G) := tendsto_Exp.antisymm fun V v => by
  have o := (embedded G).cont.tendsto' 1 1 (map_one _)
  rw [mem_map, isEmbedding_mat.nhds_eq_comap, map_zero] at v
  obtain ⟨U, u, h⟩ := v
  filter_upwards [o.eventually (eventually_matrixLog_mem_tangent (embedded G).cont), o.eventually eventually_exp_matrixLog₂, tendsto_matrixLog.comp o u] with g m e u
  obtain ⟨X, x⟩ : ∃ X : Alg G, mat X = matrixLog ((embedded G).ρ g) := ⟨⟨_, m ⟨g, rfl⟩⟩, rfl⟩
  have : Exp X = g := (embedded G).inj (by rw [rep_Exp, x, e])
  exact this ▸ h (show mat X ∈ U from x ▸ u)

theorem exists_log : ∃ L : C(G, Alg G), ∀ᶠ X in 𝓝 0, L (Exp X) = X := by
  obtain ⟨K, n, h, k⟩ := local_compact_nhds ((isEmbedding_mat (G := G)).continuous.tendsto' 0 0 (map_zero _) eventually_matrixLog_exp)
  have := isCompact_iff_compactSpace.1 k
  have := RCLike.instTietzeExtensionTVS.{0} (𝕜 := ℝ) (E := Alg G)
  have e : IsClosedEmbedding fun X : K => Exp X.1 := Continuous.isClosedEmbedding (by fun_prop) fun X Y e => Subtype.ext <| mat_injective <|
    (h X.2).symm.trans (.trans (by simp only [← rep_Exp, e]) (h Y.2))
  obtain ⟨L, l⟩ := ContinuousMap.exists_extension' e ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨L, mem_of_superset n fun X x => congr_fun l ⟨X, x⟩⟩

def Log : G → Alg G := exists_log.choose

@[fun_prop] theorem continuous_Log : Continuous (Log (G := G)) := map_continuous _
theorem Log_Exp : ∀ᶠ X : Alg G in 𝓝 0, Log (Exp X) = X := exists_log.choose_spec
@[simp] theorem Log_one : Log (1 : G) = 0 := by simpa using (Log_Exp (G := G)).self_of_nhds
theorem tendsto_Log : Tendsto Log (𝓝 (1 : G)) (𝓝 0) := continuous_Log.tendsto' 1 0 Log_one

theorem Exp_Log : ∀ᶠ g : G in 𝓝 1, Exp (Log g) = g := by
  rw [← map_Exp_nhds, eventually_map]; exact Log_Exp.mono fun _ => congrArg Exp

theorem exists_Ad : ∃ Ad : G →* Alg G →L[ℝ] Alg G, ∀ g X, mat (Ad g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := by
  have (g : G) (X : Alg G) : ∃ Y : Alg G, mat Y = _ := ⟨⟨_, conj_mem_tangent _ g X.mat_mem⟩, Eq.refl ((embedded G).ρ g * mat X * (embedded G).ρ g⁻¹)⟩
  choose f h using this
  replace h (g X) : mat (f g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := h g X
  refine ⟨⟨⟨fun g => LinearMap.toContinuousLinearMap ⟨⟨f g, fun _ _ => mat_injective ?_⟩, fun _ _ => mat_injective ?_⟩,
    ContinuousLinearMap.ext fun _ => mat_injective ?_⟩, fun _ _ => ContinuousLinearMap.ext fun _ => mat_injective ?_⟩, h⟩ <;>
    simp [h, mul_add, add_mul, mul_assoc]

def Ad : G →* Alg G →L[ℝ] Alg G := exists_Ad.choose

theorem Alg.mat_Ad : ∀ g X, mat (Ad g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := exists_Ad.choose_spec

@[fun_prop] theorem continuous_Ad : Continuous (Ad (G := G)) := continuous_clm_apply.2 fun X => isEmbedding_mat.continuous_iff.2 <| by
  have := (embedded G).cont
  simp only [comp_def, mat_Ad]; fun_prop

theorem Exp_Ad (g : G) (X : Alg G) : Exp (Ad g X) = g * Exp X * g⁻¹ := (embedded G).inj (by simp only [rep_Exp, mat_Ad, exp_conj_eq, map_mul])

theorem Ad_mul (g h : G) (X : Alg G) : Ad (g * h) X = Ad g (Ad h X) := by rw [map_mul]; rfl
@[simp] theorem Ad_inv_Ad (g : G) (X : Alg G) : Ad g⁻¹ (Ad g X) = X := by rw [← Ad_mul, inv_mul_cancel, map_one]; rfl
@[simp] theorem Ad_Ad_inv (g : G) (X : Alg G) : Ad g (Ad g⁻¹ X) = X := by simpa using Ad_inv_Ad g⁻¹ X

theorem Alg.mat_Ad_mul (g : G) (X Y : Alg G) : mat (Ad g X) * mat (Ad g Y) = (embedded G).ρ g * (mat X * mat Y) * (embedded G).ρ g⁻¹ := by
  simp only [mat_Ad, mul_assoc]
  rw [← mul_assoc ((embedded G).ρ g⁻¹), ← map_mul]; simp

theorem Ad_lie (g : G) (X Y : Alg G) : Ad g ⁅X, Y⁆ = ⁅Ad g X, Ad g Y⁆ := mat_injective <| by
  rw [mat_lie, mat_Ad_mul, mat_Ad_mul, mat_Ad, mat_lie, mul_sub, sub_mul]

@[simp] theorem inner_Ad (g : G) (X Y : Alg G) : ⟪Ad g X, Ad g Y⟫ = ⟪X, Y⟫ := by
  rw [inner_def, inner_def, mat_Ad_mul, (embedded G).trace.comm, ← mul_assoc, ← map_mul]; simp

@[simp] theorem norm_Ad (g : G) (X : Alg G) : ‖Ad g X‖ = ‖X‖ := by simp only [norm_eq_sqrt_real_inner, inner_Ad]

theorem inner_lie (X Y Z : Alg G) : ⟪⁅X, Y⁆, Z⟫ = ⟪X, ⁅Y, Z⁆⟫ := by
  simp only [inner_def, mat_lie, mul_sub, sub_mul, map_sub, mul_assoc, (embedded G).trace.comm (mat Y)]

theorem Ad_eq_iff {g : G} : Ad g X = X ↔ ∀ t : ℝ, Commute g (Exp (t • X)) := by
  simp only [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← Exp_Ad, map_smul]
  exact ⟨fun h t => by rw [h], eq_of_Exp_eq⟩

end GaussianFoundations.Lie
