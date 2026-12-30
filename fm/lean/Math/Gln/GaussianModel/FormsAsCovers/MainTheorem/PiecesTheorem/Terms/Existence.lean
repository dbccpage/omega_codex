import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LegSymmetry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.HallVariants

noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over Yoneda CategoryTheory
open Grand.Limit (Divisors)
open Closed (IsCover)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h : Deg H}

theorem exists_floor {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull} (f : A.model.Lower X pull) {F : CoverField L} [IsCover F] {𝓣 : F.Two}
    {S} {B : Diagonal.Base 𝓣 S} (H₀ : W.Holds 𝓣) {i} (M : ClosureSquareData i) (e : (UltraPower.diag late).comp ((UltraPower.diag late).comp (baseConstsEmbedding Y.flat (marked H₀) f)) = i) {ρ}
    (first : IsBase (marked H₀) B A) (base : IsBase ((marked H₀).flow ρ) B A) (dom : ∀ v, pull (poles ((marked H₀).flow ρ) v) ∈ Deg H) {K : (convex P₀).Convex} (big : A.model.IsBig K)
    (low : ∀ v, poles (marked H₀) v ∈ Deg K) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G)
    {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite) (s t) :
    ∃ Φ : Floor (Y := Y.flat) H f M F, (Φ.guest.s = s ∧ Φ.guest.t = t) ∧ ∃ U Λ E line, Φ = ⟨B, H₀, _, base, U, Λ, dom, E, rfl, line⟩ := by
  obtain ⟨U⟩ : Nonempty (ConstantCompositum (toFn ((marked H₀).flow ρ) f Y.flat)) := inferInstance
  obtain ⟨Λ⟩ : Nonempty (Yoneda.thin U.change B).Layout := inferInstance
  obtain ⟨E, k⟩ := M.exists_guest U.change U.generates (fun a => U.ι.injective ((U.same _).trans (by subst e; exact (toFn_const a).trans (U.const _).symm))) s t
  exact ⟨⟨B, H₀, _, base, U, Λ, dom, E, rfl, (base.nonempty_line dom U Λ rfl big first rfl low (base.sites U Λ dom E z count apart inf).order).some⟩, k, _, _, _, _, rfl⟩

theorem nonempty_scalars [NeZero d] (ample : Transport.IsAmple (Y.all.rich H) h) : Nonempty (Ends.Scalars Y h) := by
  let 𝔸 := ample.axes
  exact ⟨⟨𝔸, fun j => ⟨_, Transport.Frame.value_central (𝔸.central j)⟩, rfl, fun j => Tests.Filtration.value_mem (𝔸.mem j), funext fun j => Subtype.ext (Tests.Filtration.of_value (𝔸.mem j)).symm⟩⟩

theorem exists_units (K : Type) [OpField K] {S : Set Site} (inf : S.Infinite) (n : ℕ) : ∃ e : Fin (n + 2) → Fin (n + 2) → K, AreUnits 0 e ∧ ∀ i j, Lies S (e i j) := by
  obtain ⟨e, -, mul, sum, -⟩ := FormsAsCovers.Hall.Glue.exists_fresh_units (R := K) Set.countable_empty (Fin (n + 2)) Empty.elim
  obtain ⟨U, -, count, on⟩ := (Nominal.lies e).exists_countable
  have := count.to_subtype
  obtain ⟨f⟩ := nonempty_embedding_nat U
  obtain ⟨g, k⟩ := Cardinal.extend_function_of_lt (s := U) (f.trans ((inf.natEmbedding _).trans (.subtype _))) (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  let γ : 𝔖 := g
  refine ⟨(γ • e · ·), ⟨fun _ _ _ _ => by rw [← smul_mul', mul, smul_ite, smul_zero], by rw [← Finset.smul_sum, sum, smul_one], fun _ _ => .zero_left _⟩,
    fun i j => (((on.apply i).apply j).image γ).mono ?_⟩
  rintro _ ⟨s, m, rfl⟩; exact Set.mem_of_eq_of_mem (k ⟨s, m⟩) (Subtype.prop _)

variable {R : Type} [OpField R] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter}

theorem dim_quot {M : Y.Mod H} (Z : Products.GradedSubmodules M) (a) : dim (Products.GradedSubmodules.quot Z) a = (Rk ⊤ (Z.1 a)).toReal :=
  congrArg ENNReal.toReal ((Rk.comap_eq (Z.1 a).mkQ_surjective ⊤ ⊥).symm.trans (congrArg _ (Z.1 a).ker_mkQ))

open Topology in
theorem sum_limit_pos {ρ : Type} [Fintype ρ] (N : Sites T A) {M : Y.Mod H} (pencils : T.HasPencils) (big : X.IsBig H) (taut : IsTaut M) (liftingCondition : IsFed M) (high : Limit.IsConvex (o - T.deg 1).1) {deg : ρ → Deg H}
    (cv : ∀ i, Limit.IsConvex (deg i).1) (r side) (α β : ℕ) {c : ℝ} (pos : 0 < c) (h : ∀ᶠ i in atTop, c * 4 ^ i ≤ dim M (deg r + (o + T.legs side (α, 0) + 2 ^ i • T.legs side (α + 1, β + 1)))) :
    0 < ∑ i, T.limit M (deg i + o) := by
  have low (i) : Limit.IsConvex (deg i + o - T.deg 1).1 := by rw [add_sub_assoc]; exact (cv i).add high
  have gen (i) := pencils.of_taut (v := 1) big taut liftingCondition (taut.flat big) one_pos one_pos (low i)
  have lim (i) := ((gen i).limit_eq ((gen i).nonempty_limit N.order).some).symm ▸ (gen i).tendsto_dim ((gen i).nonempty_limit N.order).some
  refine Finset.sum_pos' (fun i _ => ge_of_tendsto' (lim i) fun _ => div_nonneg dim_nonneg (sq_nonneg _)) ⟨r, Finset.mem_univ _, ?_⟩
  have e (v) : T.total (taut.flat big) (fun _ : Unit => deg r + o) v - mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows (taut.flat big) (fun _ : Unit => deg r + o) v)) = dim M (deg r + o + T.deg v) := by
    rw [mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, sub_zero, NearSectionPair.total, mass, Rk_power, Fintype.card_unit, Nat.cast_one, one_mul]
    exact tendsto_nhds_unique ((taut.flat big).tendsto_dim (deg r + o + T.deg v)) tendsto_const_nhds
  have k := (pencils.spans (a := fun _ : Unit => deg r + o) liftingCondition (taut.flat big) fun _ => by simpa using! (low r).add (T.isConvex zero_le_one)).grows (N := fun _ => ⊥)
    (fun _ _ _ _ => (Submodule.map_bot _).le) ((lim r).congr fun _ => by rw [e])
  refine lt_of_lt_of_le (b := c / ((2 * α + 1) * (β + 1))) (by positivity) (ge_of_tendsto (Tendsto.comp (f := fun i : ℕ => flipped side (α + 2 ^ i * (α + 1), 2 ^ i * (β + 1))) k
    (tendsto_atTop_mono (fun i => have := i.lt_two_pow_self; le_flipped side <| Prod.mk_le_mk.2 ⟨by nlinarith, by nlinarith⟩) tendsto_atTop_diagonal)) (h.mono fun i l => ?_))
  dsimp only [Function.comp]
  rw [e, add_assoc, T.deg_flipped, show o + T.legs side (whole _) = o + T.legs side (α, 0) + 2 ^ i • T.legs side (α + 1, β + 1) by rw [add_assoc, ← map_nsmul, ← map_add]; simp [whole_apply, mul_add]]
  grw [← l]; rw [area_flipped, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; push_cast; field_simp
  nlinarith [one_le_pow₀ (M₀ := ℝ) (n := i) one_le_two, α.cast_nonneg (α := ℝ)]

theorem nonempty_piece [NeZero d] (N : Sites T A) {M : Y.Mod H} {Z : Products.GradedSubmodules M} (ω : Windows) (n) (pencils : T.HasPencils) (big : X.IsBig H) (taut : IsTaut M) (reg : IsRegular M)
    (calm : Ends.HasSmallDefect Z) (fg : ∀ a, (Z.1 a).FG) (inf : B.shared.Infinite) (ample : Transport.IsAmple (Y.all.rich H) (ω.step • h)) (cv : Limit.IsConvex h.1) (high : Limit.IsConvex (o - T.deg 1).1)
    (pos : 0 < ∑ i, T.limit (Products.GradedSubmodules.quot Z) (ω.deg d h i + o)) : Nonempty (Piece N Z ω o h n) := by
  obtain ⟨W, Q, g, odd, a, b, k⟩ := Interior.exists_isRegular_surjective_of_isTaut taut reg (calm.quot taut fg) (Products.GradedSubmodules.proj Z) (fun _ => Submodule.mkQ_surjective _) (inv_pos.2 pos)
  obtain ⟨σ, rfl, e⟩ := exists_scaled (N := N) pencils big (calm.quot taut fg) ((isFed reg).quot Z) high
    (fun i => by rw [ω.deg_eq]; exact nsmul_mem (S := (convex P).Convex) cv _) pos a b
  obtain ⟨u, i, j⟩ := exists_units (Up Y.C) inf n
  exact ⟨σ, (nonempty_scalars ample).some, W, g, odd, e ▸ k, u, i, j⟩

end FormsAsCovers.Summit.Prime.Term
