import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PartialPointExtension
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Main

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Fibre
open Gauss.Count (Kernel)
open scoped Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} (R : 𝓜.S.Laws) {N : ℕ}

theorem nearLevel_mem {V : Set ArchimedeanGroup₂} (v : V ∈ 𝓝 1) (n : N ≠ 0) : nearLevel V N ∈ 𝓝ˢ (levelSet N) :=
  mem_nhdsSet_iff_forall.2 <| Set.forall_mem_image.2 fun u m => by
    rw [← G.isOpenEmbedding_toGt.map_nhds_eq, ← map_mul_right_nhds_one u, Filter.map_map, Filter.mem_map]
    filter_upwards [G.eventually_level n, (show Continuous G.realPart by fun_prop).tendsto' 1 1 (_root_.map_one _) v] with g l r
    exact ⟨_, r, _, mul_mem l m, by simp [mul_assoc]⟩

theorem exists_kernel (U : Level 𝔾) {O : Set 𝔾} (o : O ∈ 𝓝ˢ (U.toSubgroup : Set 𝔾)) (l : O ⊆ R.V) (w : Profile 𝔾 → ℝ) :
    ∃ k : Kernel R, U.Fixes k.ψ ∧ tsupport k.ψ ⊆ O ∧ k.O ⊆ O ∧ w k.ψ ≤ k.T.width := by
  have : ∀ᶠ g : 𝔾 × 𝔾 in 𝓝ˢ ((U.toSubgroup : Set 𝔾) ×ˢ (U.toSubgroup : Set 𝔾)), g.1⁻¹ * g.2 ∈ O :=
    (continuous_fst.inv.mul continuous_snd).tendsto_nhdsSet (fun _ m => U.toSubgroup.mul_mem (inv_mem m.1) m.2) o
  rw [IsCompact.nhdsSet_prod_eq (s := (U.toSubgroup : Set 𝔾)) (t := (U.toSubgroup : Set 𝔾)) U.compact U.compact] at this
  obtain ⟨V, v, h⟩ := mem_prod_self_iff.1 this
  obtain ⟨ψ, s, n, f⟩ := (Eventually.and (f := U.thin) (p := fun ψ : Profile 𝔾 => tsupport ψ ⊆ V ∩ O)
    (mem_inf_of_left (mem_inf_of_left (preimage_mem_comap (eventually_smallSets_subset.2 (inter_mem v o))))) (mem_inf_of_right (mem_principal_self _))).exists
  obtain ⟨T, m, e⟩ := 𝓜.v.exists_frame (w := max 1 (max (9 * R.C * ψ.peak) (w ψ))) (by positivity)
  have k : (tsupport ψ)⁻¹ * tsupport ψ ⊆ O := Set.mul_subset_iff.2 fun a p b q => by simpa using h (a := (a⁻¹, b)) ⟨(s p).1, (s q).1⟩
  exact ⟨⟨T, ψ, m, ⟨fun _ m => l (s m).2, by simp [e]⟩, n, k.trans l⟩, f, fun _ m => (s m).2, k, by simp [e]⟩

variable (ideals : 𝓜.S.Ideals) (sep : 𝓜.Separated) (tested : Frame.HasUniformTests 𝓜.S.frames (Set.range G.toGt) (Set.range 𝓜.cm))
  (mult : ∀ x (𝓢 : Setting 𝓜 x), Nonempty (Multiplicity 𝓢.V))
include ideals sep tested mult

theorem hasLinks : Frobenius.Radius.HasLinks 𝓜 := fun N n => by
  obtain ⟨R⟩ := ideals.nonempty_laws
  obtain ⟨V, v, con⟩ := ideals.hasContacts 𝓜.v
  choose! w con using con
  obtain ⟨P, p, moves⟩ := exists_nhds_moves
  obtain ⟨N', n', small⟩ := G.exists_toLevel (inter_mem (interior_mem_nhds.2 v) (R.isOpen.mem_nhds R.one_mem))
  obtain ⟨s, M, m, e, d⟩ := 𝓜.exists_stage (mul_ne_zero n n')
  replace small : interior V ∩ R.V ∈ 𝓝ˢ (levelSet M) :=
    nhdsSet_mono (SetLike.coe_subset_coe.2 (G.toLevel_anti (m := m) ((dvd_mul_left N' N).trans d))) small
  obtain ⟨O, ⟨o, compact⟩, l⟩ := isCompact_levelSet.nhdsSet_basis_isCompact.mem_iff.1 (inter_mem small (nearLevel_mem p m))
  obtain ⟨k, f, a, b, wide⟩ := exists_kernel R (G.toLevel M m) (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 o))
    (fun _ h => (l (interior_subset h)).1.2) w
  have field := 𝓜.v.fieldAt_K k.mem f
  have level u (h : u ∈ G.level M) : 𝓜.v.act (G.toGt u) k.B = k.B := 𝓜.v.act_of_mem (G.mem_toLevel.2 ⟨u, h, rfl⟩) field
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt (half_pos k.pos) 2
  obtain ⟨δ₀, i, unique⟩ := eventually_isUnique (con k.ψ k.ne_zero (fun _ h => interior_subset (l (interior_subset (a h))).1.1) k.T k.mem wide) k.mem level
    (moves M k.ψ k.ne_zero fun _ h => (l (interior_subset (b h))).2) compact (fun _ h => Set.image2_subset_right (Set.subset_univ P) (l h).2)
    (subset_interior_iff_mem_nhdsSet.1 fun _ h => (l h).1.1) pos (lt_of_lt_of_le (by linarith) k.le_excess_top)
  refine ⟨s, M, m, e, (dvd_mul_right N N').trans d, k.B, by rwa [s.field_eq, e], δ, pos, ?_⟩
  filter_upwards [k.eventually_single sep (subset_interior_iff_mem_nhdsSet.1 b) lt, unique, eventually_sharp (ideals.hasContacts _) k.B i.1,
    Parabolic.eventually_limit (δ := δ) k sep m level (by linarith)] with x single unique sharp limit
  obtain ⟨𝓢⟩ := nonempty_setting 𝓜 x
  obtain ⟨μ⟩ := mult x 𝓢
  obtain ⟨𝒰, steady, single⟩ := single 𝓢 μ
  obtain ⟨ζ, unique⟩ := unique 𝓢 μ 𝒰 steady single (sharp 𝓢 μ 𝒰 (steady.mono le_rfl (by linarith [i.2])))
  obtain ⟨ℓ, -, gauss, steady, g, A, moved⟩ := limit 𝓢 μ ζ unique
  have dense := 𝓢.denseOrbits tested
  exact ⟨𝓢, ℓ.ζ, _, ℓ.link dense moved, μ, ⟨_, inferInstance, steady, ℓ.tendsto⟩, by rwa [e],
    fun g h _ _ => ℓ.excess_parabolic_act dense (ℓ.shift_mem (by simp [h]))⟩

theorem hasReductions : Frobenius.HasReductions 𝓜.classes ((sound W σ).map Place.toPrime) :=
  Frobenius.Radius.hasReductions (ideals.hasContacts _) (hasLinks ideals sep tested mult)

end SteinbergRankThree.Gauss
