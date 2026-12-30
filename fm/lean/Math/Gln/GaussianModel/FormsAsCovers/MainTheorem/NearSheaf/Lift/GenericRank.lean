import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.CombinationOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.BoundedCoordinates

namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology FunctionOperatorPair
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

variable {K F L G E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [OpField L] [OpField G] [Consts L G] [Serves L G] [Algebra ℚ L]
  [AddCommGroup E] [Module ℚ E] {d : ℕ} {ε : ℝ}

theorem exists_wide (X : Variety K E d) (n : ℕ) (p : 0 < ε) : ∃ m : ℕ, 0 < X.vol (m • X.H) ∧ X.vol ((n + m) • X.H) < X.vol (m • X.H) * (1 + ε) := by
  obtain ⟨m, l, z⟩ := (((((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).add_const 1).pow d).eventually_lt_const (u := 1 + ε) (by simpa)).and
    (eventually_gt_atTop 0)).exists
  have := X.vol_pos
  simp only [FormsAsCovers.Near.Lift.vol_nsmul X X.polytope]
  rw [div_add_one (by positivity), div_pow, div_lt_iff₀ (by positivity)] at l
  exact ⟨m, by positivity, by push_cast; nlinarith⟩

theorem exists_folner (A : Chart K F E d) (n : ℕ) (p : 0 < ε) :
    ∃ m : ℕ, ∀ U ∈ A.variety.sections (m • A.H), ∀ᶠ N in A.variety.sections (n • A.H), IsFolner (F := F) K ε N U := by
  classical
  obtain ⟨m, pos, lt⟩ := exists_wide A.variety (n + 1) p
  have rich := A.even _ (A.polytope.nsmul m) _ pos
  have poor := A.even _ (A.polytope.nsmul (n + 1 + m))
  change 0 < (A.pads K).vol (m • A.H) at pos
  change (A.pads K).vol (_ • A.H) < (A.pads K).vol (m • A.H) * _ at lt
  change Tendsto (fun i => excess K (A.κ i * (A.pads K).vol (m • A.H)) _ _) _ (𝓝 (min 1 (_ / (A.pads K).vol (m • A.H)))) at rich
  generalize (A.pads K).vol (m • A.H) = v, (A.pads K).vol ((n + 1 + m) • A.H) = v' at *
  obtain ⟨Λ, one, large⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop (v * (1 + ε))).eventually_le_const p)).exists
  have z := one_pos.trans_le one
  obtain ⟨t, lo, hi⟩ := exists_between (div_lt_div_of_pos_right lt z)
  refine ⟨m, fun U u => ?_⟩
  filter_upwards [(A.pads K).eventually_excess (n • A.H) (m • A.H) one_pos (sub_pos.2 hi), (A.pads K).eventually_finite _] with (N : Set F) h fin T c
  obtain ⟨i, h, rich, poor, copy, big⟩ := (h.and ((rich.eventually_const_le (u := 1 - ε) (by simpa [pos.ne'])).and
    (((poor Λ z).eventually_lt_const ((min_le_right ..).trans_lt lo)).and (((A.axioms.tendsto_pad _).eventually (Free.eventually_copy u)).and
      ((((tendsto_natCast_atTop_atTop.comp A.κ_top).atTop_mul_const pos).const_mul_atTop p).eventually_ge_atTop 1))))).exists
  obtain ⟨B, e⟩ : ∃ B : Finset F, ↑B = (A.pads K).pad (m • A.H) i := ((A.pads K).finite_pad ..).exists_finset_coe
  rw [← e] at h rich copy
  rw [show n • A.H + m • A.H + (1 : ℝ) • (A.pads K).H = (n + 1 + m) • A.H by dsimp only; module] at h
  obtain ⟨T', c', lies⟩ := exists_lies_all fin.countable
  obtain ⟨g, k⟩ := Site.exists_extend (f := even) (c.union c') even.injective.injOn
  obtain ⟨f, moves⟩ := exists_move_on odd B.countable_toSet
  have back {b} (m : b ∈ B) : (g⁻¹ * f) • b = g⁻¹ • od b := (mul_smul ..).trans (congrArg _ (moves b m).symm)
  have eq : (g • ·) '' (N * (B.image ((g⁻¹ * f) • ·) : Set F)) = tens N B := by
    rw [tens_eq, Finset.coe_image, ← image2_mul, image2_image_right, image_image2]
    exact image2_congr fun a m b n => by
      rw [smul_mul', back n, smul_inv_smul]; exact congrArg (· * _) (move_eq even (lies a m) fun s m => by simp [k s (.inr m)]).symm
  obtain ⟨w, r, r0, le, small⟩ := exists_of_excess_lt (K := K) (Λ := A.κ i * Λ) (S := N * (B.image ((g⁻¹ * f) • ·) : Set F)) (T := ∅) (c := v * (1 + ε) / Λ) <| by
    rw [← excess_copy g, eq, image_empty]
    refine (excess_triangle _ (od '' (A.pads K).pad ((n + 1 + m) • A.H) i) _).trans_lt ((add_lt_add_of_le_of_lt
      ((excess_mono (le_mul_of_one_le_right (Nat.cast_nonneg _) one) subset_rfl subset_rfl).trans h) (lt_of_eq_of_lt ?_ poor)).trans_eq (sub_add_cancel ..))
    simpa using excess_image_oddEmbedding (K := K) (F := F) ((A.pads K).finite_pad ..) finite_empty
  refine ⟨B.image ((g⁻¹ * f) • ·), by rw [Finset.coe_image]; exact copy _, Finset.forall_mem_image.2 fun b m => back m ▸ ((lies_range_odd_oddEmbedding b).image g⁻¹).mono ?_, A.κ i * v, big,
    rich.trans_eq (by rw [← excess_copy (g⁻¹ * f), image_empty, Finset.coe_image]), w, by simp only [id] at large; linarith, ?_⟩
  · rintro _ ⟨t, o, rfl⟩ m; exact disjoint_left.1 disjoint_halves ⟨_, (k _ (.inl m)).symm.trans (by simp)⟩ o
  rw [Submodule.span_empty, bot_sup_eq] at le
  refine le.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' z).1 (by linarith [norm_nonneg w])) (Nat.cast_nonneg _)

theorem nsmul_H_mono (X : Pads K E) : Monotone fun n : ℕ => n • X.H := fun _ _ l G => nsmul_le_nsmul_left (X.H_nonneg G) l

theorem tendsto_one (X : Pads K E) {α} (l : Filter α) (n : ℕ) : Tendsto (fun _ => 1) l (X.sections (n • X.H)) :=
  tendsto_const_pure.mono_right fun _ u => X.one_mem_sections (X.sections_mono (by simpa using nsmul_H_mono X n.zero_le) u)

theorem tendsto_union_one (X : Pads K E) (n : ℕ) : Tendsto (· ∪ 1) (X.sections (n • X.H)) (X.sections (n • X.H)) :=
  X.tendsto_union.comp (tendsto_id.prodMk (tendsto_one X _ n))

namespace Setting
variable (R : Setting K F L G) (A : Chart K F E d) (n : ℕ) (p : 0 < ε)
include p

theorem eventually_le_snd : ∀ᶠ N in A.variety.sections (n • A.H), ∀ x ∈ R.span N, ‖fst x‖ ≤ ‖snd x‖ + ε := by
  obtain ⟨δ, l, z⟩ := ((((by fun_prop : Continuous fun δ : ℝ => 5 * δ + 7 * δ ^ 2).tendsto' 0 0 (by simp)).eventually_le_const p).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨m, h⟩ := exists_folner A n (pow_pos z 2)
  filter_upwards [(tendsto_union_one (A.pads K) n).eventually (h _ univ_mem)] with N h x m
  obtain ⟨c, small, u⟩ := Variety.exists_isUnit_add L (fst x)
  have := R.le_of_isUnit h z (.inr rfl) (add_mem (R.span_mono subset_union_left m) (R.const_mem (.inr rfl) c)) u
  grw [map_add, norm_add_le, snd_const, norm_hom ev] at this
  linarith

theorem eventually_norm : ∀ᶠ N in A.variety.sections (n • A.H), ∀ x ∈ R.span N, |‖fst x‖ - ‖snd x‖| ≤ ε := by
  have z : 0 < ε / 8 := by positivity
  obtain ⟨m, h⟩ := exists_folner A n z
  filter_upwards [(tendsto_union_one (A.pads K) n).eventually (h _ (R.eventually_le_snd A m z)), R.eventually_le_snd A n p] with N h k x m
  exact abs_sub_le_iff.2 ⟨by linarith [k x m], by linarith [R.snd_le h z (.inr rfl) (R.span_mono subset_union_left m)]⟩

theorem eventually_rk (ι : Type) [Fintype ι] :
    ∀ᶠ N in A.variety.sections (n • A.H), ∀ a : Matrix ι ι _, (∀ i j, a i j ∈ R.span N) → |Mx.rk (a.map fst) - Mx.rk (a.map snd)| ≤ ε := by
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [R.eventually_norm A n z] with N h a m
  obtain ⟨x, m, e⟩ := R.exists_fold m
  grw [e, e, ← mul_sub, abs_mul, Nat.abs_cast, h x m, l]

end Setting
end FormsAsCovers.Summit.Near
