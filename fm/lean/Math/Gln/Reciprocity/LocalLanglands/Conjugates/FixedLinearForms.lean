import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Statement

set_option autoImplicit false

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicComparison (Rp)
open LocalHarmonicAnalysis.Jac

theorem isLine_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {ρ : Rp H} {K : Subgroup H} (s : SymplecticTransfer.Smooth ρ.π) (c : IsCompact (K : Set H))
    {y : ρ.Y} (ne : y ≠ 0) (fix : ∀ k ∈ K, ρ.π k y = y) (line : ∀ z, (∀ k ∈ K, ρ.π k z = z) → ∃ a : ℂ, z = a • y) : ∃ Φ, IsLine ρ K Φ := by
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  refine ⟨_, y, l ∘ₗ ej s c, (congrArg l (ej_eq_self_of_mem_fx s c fix)).trans one, fun z => ⟨line z, ?_⟩, fun l' => ⟨fun h => ⟨l' y, LinearMap.ext fun z => ?_⟩, ?_⟩, fun _ => rfl⟩
  · rintro ⟨a, rfl⟩ k m
    rw [map_smul, fix k m]
  · obtain ⟨a, e⟩ := line _ (ej_mem_fx s c z)
    have : l' (ej s c z - z) = 0 := SymplecticTransfer.LB.coinvariantsKer_le₂ (S := LinearMap.ker l') (fun k m z => (map_sub l' ..).trans (sub_eq_zero.2 (h k m z))) (ej_sub_mem_cv s c z)
    rw [map_sub, sub_eq_zero] at this
    simp [← this, e, one, mul_comm]
  · rintro ⟨a, rfl⟩ k m z
    exact congrArg (fun w => a • l w) (ej_apply_translate s c m z)

theorem isLine_closure {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {ρ : Rp H} {K : Subgroup H} (s : SymplecticTransfer.Smooth ρ.π) (c : IsCompact (K : Set H))
    {C : Set H} (le : C ⊆ K) (near : C ∈ nhds 1) (dim : Set.finrank ℂ {z | ∀ g ∈ C, ρ.π g z = z} = 1) : ∃ J ≤ K, IsOpen (J : Set H) ∧ ∃ Φ, IsLine ρ J Φ := by
  have o := (Subgroup.closure C).isOpen_of_mem_nhds (Filter.mem_of_superset near Subgroup.subset_closure)
  have le := (Subgroup.closure_le K).2 le
  obtain ⟨y, ne, line⟩ := finrank_eq_one_iff'.1 dim
  refine ⟨_, le, o, isLine_of s (c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) le) (y := y) (by simpa using ne) (fun k m => ?_) fun z h =>
    (line ⟨z, Submodule.subset_span fun g m => h g (Subgroup.subset_closure m)⟩).imp fun a e => (congrArg Subtype.val e).symm⟩
  induction m using Subgroup.closure_induction with
  | mem g m => exact LinearMap.eqOn_span' (g := 1) (fun z h => by exact h g m) y.2
  | one => simp
  | mul g h _ _ a b => simp [a, b]
  | inv g _ a => rw [← a, ρ.π.inv_self_apply, a]

namespace FixedLinearForms
open AutomorphicComparison (GLv)
open GeneralLinearForms.LocalBijection (MirahoricSubgroup Fixed)
variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {m c : ℕ} {ρ : Rp (GLv (Fin (m + 1)) v)}

theorem spherical (s : SymplecticTransfer.Smooth ρ.π) {y : ρ.Y} (ne : y ≠ 0) (fix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, ρ.π k y = y) (line : ∀ z, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, ρ.π k z = z) → ∃ a : ℂ, z = a • y) :
    ∃ Φ, IsLine ρ (SymplecticTransfer.IntegralGLSubgroup v _) Φ := isLine_of s SymplecticTransfer.integralGLSubgroup_compact ne fix line

theorem new (s : SymplecticTransfer.Smooth ρ.π) (dim : Set.finrank ℂ {z | Fixed ρ.π (MirahoricSubgroup v m c) z} = 1) : ∃ K ≤ SymplecticTransfer.IntegralGLSubgroup v _, IsOpen (K : Set (GLv (Fin (m + 1)) v)) ∧ ∃ Φ, IsLine ρ K Φ := by
  refine isLine_closure s SymplecticTransfer.integralGLSubgroup_compact (fun _ k => RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le k.1) ?_ dim
  refine Filter.inter_mem (Filter.mem_of_superset (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)) RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge) (Filter.eventually_all.2 fun b => ?_)
  refine (((Units.continuous_val.matrix_elem _ b).sub continuous_const).norm.tendsto' 1 0 ?_).eventually_le_const (inv_pos.2 (pow_pos (SymplecticTransfer.residueCard_pos₃ v) c))
  simp [Matrix.one_apply, eq_comm]

end FixedLinearForms

end LocalLanglandsTheory.ConjugatesUnderAutComplex
