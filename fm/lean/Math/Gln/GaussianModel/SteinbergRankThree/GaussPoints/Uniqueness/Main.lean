import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.RealGroupInvariance
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.FibreCellsPackings
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic
import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.RealGroupScalars
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal
open Fibre
open scoped Pointwise

theorem exists_trivial_res (M : Lin) [Tensor M] [ValuedField M] : ∃ (L : Lin) (_ : Tensor L) (_ : ValuedField L) (j : SitedFieldEmbedding M.Res L),
    ∀ {ι : Type} [Finite ι] (X Y : M.Res.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y) := by
  obtain ⟨V, -⟩ := exists_valuedProd (hyperfilter ℕ) (fun _ => M) (θ := fun n => 1 / (n + 1)) (.of_forall fun _ => by positivity)
  have t : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) (hyperfilter ℕ) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop, .of_forall fun _ => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨z, e⟩ := exists_point_factor red V.diagPoint red_surjective fun _ _ _ _ f X =>
    le_of_tendsto (tendsto_test_atTop f _) ((eventually_gt_atTop 0).mono fun _ p => (V.test_of_zero f X t p).le)
  have le {ι : Type} [Finite ι] (X Y : M.Res.Sub ι) : rk (X ⊔ Y) ≤ rk (red (z X) ⊔ red (z Y)) := by
    obtain ⟨P, h⟩ := red_surjective (X.prod Y)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← Lax.map_prod, ← h, e]
    exact ge_of_tendsto (tendsto_test_zero _ _) (eventually_mem_nhdsWithin.mono fun _ p => (V.test_of_zero _ P t p).ge)
  refine ⟨V.K, inferInstance, inferInstance, z.toSitedFieldEmbedding fun _ _ X Y => (le X Y).trans ((rk_mono (red.sup_le ..)).trans (red.rk_eq _).le), fun X Y => ?_⟩
  change ValuedField.red (z (X ⊔ Y)) = red (z X) ⊔ red (z Y)
  exact (eq_of_le_of_rk_le (sup_le (red.mono (z.mono le_sup_left)) (red.mono (z.mono le_sup_right))) (by simpa using le X Y)).symm

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {V O : Set 𝔾} {T : Frame 𝓜.Fn 𝔾 𝓜.P}
  {ψ : Profile 𝔾} {N : ℕ} {δ : ℝ}

theorem exists_nhds_moves : ∃ R ∈ 𝓝 (1 : ArchimedeanGroup₂), ∀ (N) (ψ : Profile 𝔾), ψ ≠ 0 → (tsupport ψ)⁻¹ * tsupport ψ ⊆ nearLevel R N →
    ∀ g : G, (· * (G.toGt g)⁻¹) ⁻¹' tsupport ψ ⊆ tsupport ψ → G.realPart g = 1 := by
  obtain ⟨R, m, small⟩ := Separation.Tubes.noSmallSubgroups
  refine ⟨R, m, fun N ψ n supp r s => ?_⟩
  obtain ⟨g, e⟩ := DFunLike.ne_iff.1 n
  have orbit (i : ℕ) : g * G.toGt (r ^ i) ∈ tsupport ψ := by
    induction i with
    | zero => simpa using subset_tsupport ψ e
    | succ i ih => exact s (by simpa [pow_succ, mul_assoc] using ih)
  refine Subgroup.zpowers_eq_bot.1 (small _ (Subgroup.forall_mem_zpowers.2 fun i => ?_))
  obtain ⟨u, o, k, m, e⟩ := supp (Set.mul_mem_mul (Set.inv_mem_inv.2 (orbit (-i).toNat)) (orbit i.toNat))
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul] at e
  have e := congrArg G.realPart (G.isOpenEmbedding_toGt.injective e)
  simp only [map_mul, map_inv, _root_.map_pow, G.realPart_real, G.realPart_of_level m, mul_one] at e
  rwa [e, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub, Int.toNat_sub_toNat_neg] at o

theorem eventually_isUnique (con : 𝓜.v.Contacts V T ψ) (mem : T ∈ 𝓜.v.frames) (level : ∀ k ∈ G.level N, 𝓜.v.act (G.toGt k) (T.K 𝓜.v.pt ψ) = T.K 𝓜.v.pt ψ)
    (moves : ∀ g : G, (· * (G.toGt g)⁻¹) ⁻¹' tsupport ψ ⊆ tsupport ψ → G.realPart g = 1)
    (compact : IsCompact O) (inside : O ⊆ nearLevel .univ N) (room : V ∈ 𝓝ˢ O) (p : 0 < δ) (rank : δ < exc ⊤ (T.K 𝓜.v.pt ψ)) :
    ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (M : Multiplicity 𝓢.V) (𝒰 : Ultrafilter 𝓢.B.Rat),
      let A := 𝓢.old (T.K 𝓜.v.pt ψ)
      Steady (𝒰 : Filter 𝓢.B.Rat) A (2 * δ) → Single 𝓢.ρ (𝒰 : Filter 𝓢.B.Rat) A (2 * δ) O → M.Sharp (𝒰 : Filter 𝓢.B.Rat) A δ₀ →
        ∃ ζ : 𝓢.B.Pt, IsUnique N 𝓢.ρ A δ ζ := by
  classical
  set A := T.K 𝓜.v.pt ψ
  obtain ⟨C, c, sub, le⟩ := exists_compact_between compact isOpen_interior (subset_interior_iff_mem_nhdsSet.2 room)
  obtain ⟨D, d, mul⟩ := compact_open_separated_mul_right compact isOpen_interior sub
  have real : Tendsto (fun h : ArchimedeanGroup₂ => G.toGt (G.real h)) (𝓝 1) (𝓝 1) := (G.isOpenEmbedding_toGt.continuous.comp G.continuous_real).tendsto' 1 1 (by simp)
  have a : 𝓜.v.field A := 𝓜.field_eq ▸ trivial
  have near : ∀ᶠ h in 𝓝 (1 : ArchimedeanGroup₂), exc A (𝓜.v.act (G.toGt (G.real h)) A) ≤ δ ∧ (G.toGt (G.real h))⁻¹ ∈ D := .and
    ((((continuous_excess₃ (continuous_const (y := A)) (𝓜.v.act.continuous a)).tendsto' 1 0 (by simp [𝓜.v.act.one_apply a])).comp real).eventually_le_const p)
    (real.inv (by simpa using d))
  obtain ⟨R, r, unique⟩ := exists_isUnique near
  obtain ⟨ε, e, free⟩ := con.free (O := C ∩ G.toGt '' {g | G.realPart g ∉ interior R})
    (c.inter_right (IsClosedEmbedding.isClosedMap ⟨G.isOpenEmbedding_toGt.isEmbedding, G.toGt.range.isClosed_of_isOpen G.isOpenEmbedding_toGt.isOpen_range⟩ _
      (isOpen_interior.isClosed_compl.preimage G.continuous_realPart))) (fun _ m => interior_subset (le m.1))
    (by rintro _ ⟨-, g, n, rfl⟩ s; exact n (moves g ((Divisor.tsupport_about_eq _ ψ).superset.trans s) ▸ mem_interior_iff_mem_nhds.2 r))
  obtain ⟨t, free⟩ := free.exists
  obtain ⟨δ₀, p₀, lt⟩ := exists_between (lt_min p (half_pos e))
  rw [lt_min_iff] at lt
  refine ⟨δ₀, ⟨p₀, lt.1⟩, (eventually_sound 𝓜 t).mono fun x sound 𝓢 M 𝒰 => unique (𝓢.hasCells M) 𝓢.hasPackings p₀ lt.1 ?_ compact inside ?_ ?_ ?_⟩
  · simpa [excess_of_ge₂] using rank
  · rintro _ ⟨k, m, rfl⟩; rw [𝓢.toAction_baseChange_eq_baseChange_act, level k m]
  · intro h m; rw [𝓢.toAction_baseChange_eq_baseChange_act]; exact (𝓢.old.toPoint.excess_spec_le ..).trans m.1
  intro h m y u o small
  obtain ⟨w, -, k, l, rfl⟩ := inside o
  have eq : G.toGt (G.real (w * h⁻¹) * k) = G.toGt (G.real w * k) * (G.toGt (G.real h))⁻¹ := by
    rw [map_mul G.real, ← (commute_real l _).right_comm]; simp
  refine ⟨w * h⁻¹, interior_subset (by_contra fun n => ?_), k, l, eq⟩
  obtain ⟨L, _, _, j, triv⟩ := exists_trivial_res 𝓢.M
  have const (X : 𝓢.F.Sub Unit) (m : 𝓢.V.const X) : j.toPoint.comp y.x X = j (𝓢.B.c X) := congrArg (fun X => j X) (y.const m)
  have s := sound 𝓢 L j _ _ triv const const
  have := free L _ s.left (by simpa [Action.one_apply] using s.keeps 1) _
    ⟨interior_subset (mul (Set.mul_mem_mul o m.2)), _, by simpa [G.realPart_of_level l] using n, eq⟩
  rw [𝓢.toAction_baseChange_eq_baseChange_act, 𝓜.v.act_K _ mem] at small
  linarith [this.trans (((Galois.Point.comp red j.toPoint).excess_spec_le ..).trans small), lt.2]

end SteinbergRankThree.Gauss
