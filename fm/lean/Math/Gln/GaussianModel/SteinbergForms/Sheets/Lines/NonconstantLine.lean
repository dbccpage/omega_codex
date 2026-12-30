import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.PointsToDivisors
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Existence
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.FieldAtPlace
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces
import Gln.GaussianModel.SteinbergForms.Adic.Prime
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.LocalEstimates
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Excess

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations GaussianFoundations.Motives Maass Maass.Legs Maass.Legs.Exact SteinbergRankThree Filter Topology Finset Lin.Sub
open GaussianFoundations.Places (val)
open Maass.Reduction.ValuationRanks.Valuations (ord HasValue)
open RankTwoForms (hasOrder_ord)
open scoped Classical

namespace Moving

section
open Polynomial

def gap {R : Type} [CommRing R] (a b : ℕ) (k l : ℕ) (p : R[X]) : R[X] := p %ₘ (X - C (a : R)) ^ k - p %ₘ (X - C (b : R)) ^ l %ₘ (X - C (a : R)) ^ k

theorem exists_gap (a d : ℕ) {k l : ℕ} (h : k + k ≤ l) (m n : ℕ) : ∃ z : ℤ, (gap a (a + d) k l (X ^ m : ℚ[X])).coeff n = d ^ k * z := by
  have mon (a k : ℕ) := (monic_X_sub_C (a : ℤ)).pow k
  obtain ⟨P, Q, e⟩ := Ideal.mem_span_pair.1 ((Ideal.span {(X - C (a : ℤ)) ^ k, C (d : ℤ) ^ k}).add_pow_mem_of_pow_mem_of_le (a := X - C (a : ℤ)) (b := -C (d : ℤ))
    (m := k) (n := k) (k := l) (Ideal.subset_span (by simp)) (by rw [neg_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (by omega))
  rw [show X - C (a : ℤ) + -C (d : ℤ) = X - C ((a + d : ℕ) : ℤ) by simp; ring] at e
  obtain ⟨R, r⟩ := dvd_modByMonic_sub (X ^ m : ℤ[X]) ((X - C ((a + d : ℕ) : ℤ)) ^ l)
  have : gap a (a + d) k l (X ^ m : ℤ[X]) = (d : ℤ) ^ k • (-(Q * R) %ₘ (X - C (a : ℤ)) ^ k) := by
    rw [gap, ← sub_modByMonic, ← smul_modByMonic]
    exact modByMonic_eq_of_dvd_sub (mon ..) ⟨-(P * R), by rw [smul_eq_C_mul, C_pow]; linear_combination R * e - r⟩
  rw [show gap a (a + d) k l (X ^ m : ℚ[X]) = (gap a (a + d) k l (X ^ m : ℤ[X])).map (Int.castRingHom ℚ) by
    simp only [gap, Polynomial.map_sub, map_modByMonic _ (mon ..)]; simp, this, coeff_map, coeff_smul]
  exact ⟨_, by simp; left; rfl⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {𝓦 : Wide τ ℚ L} (T : Polys 𝓦.toMatrices) {η : ℝ}

theorem red_K_le [SteinbergRankThree.Datum] {v : L.Place} {θ : ℝ} (o : 0 < ord (𝓦.div ellSpot) v) (p : 0 < η) (θ0 : 0 < θ) : ∃ q > 0, ∀ (a t : ℕ) U, On T.sitesᶜ U →
    redAt v (ord (𝓦.div ellSpot) v * θ) (T.K (.single (a + q * t : ℕ) (2 * η)) ⊔ U) ≤ redAt v (ord (𝓦.div ellSpot) v * θ) (T.K (.single a η) ⊔ U) := by
  obtain ⟨C, c⟩ := Adic.Admissible.bounded (ℓ := ℓ) (a := T.toMonomials) (T.admissible.imp fun _ h => h.mono fun _ h _ _ _ => h ..)
  obtain ⟨D, d⟩ := Adic.Admissible.bounded (ℓ := ℓ) (a := T.ofMonomials) (T.inverse.choose_spec.1.imp fun _ h => h.mono fun _ h _ _ _ => h ..)
  obtain ⟨M, big⟩ := exists_lt_nsmul (mul_pos Place.log_pos (half_pos p)) (C + D + θ + 1)
  refine ⟨ℓ ^ M, pow_pos (Fact.out : Nat.Prime ℓ).pos _, fun a t => ?_⟩
  have m₁ := modulus (τ := τ) (a : ℚ) η; have m₂ := modulus (τ := τ) ((a + ℓ ^ M * t : ℕ) : ℚ) (2 * η)
  have op : IsOp fun i : τ => gap (R := ℚ) a (a + ℓ ^ M * t) ⌊η * τ.N i⌋₊ ⌊2 * η * τ.N i⌋₊ := m₁.op.sub (m₁.op.comp m₂.op)
  have size := Place.hasSize_act 𝓦 (C := -(θ + 1)) T.chart (T.admissible_mat op) <| by
    filter_upwards [c, d, (IsLen.floor (τ := τ) p.le).2.eventually_const_lt (half_lt_self p)] with i c d long u v
    have N : (0 : ℝ) < τ.N i := (Nat.cast_nonneg _).lt_of_ne' fun z => by rw [z, div_zero] at long; linarith
    rw [lt_div_iff₀ N] at long
    have e : T.poly i v = ∑ y, T.toMonomials i y v • X ^ (Fintype.equivFin _ y).1 := ((T.poly i v).as_sum_range' _ (T.degree_lt i v)).trans (by
      rw [Finset.sum_range, ← (Fintype.equivFin _).sum_comp]; simp [Polys.toMonomials, smul_X_eq_monomial])
    rw [Matrix.map_apply, Polys.mat, Matrix.of_apply, T.coord_eq, e, ← IsLinearMap.mk'_apply (op.linear i)]
    simp only [map_sum, map_smul, finsetSum_coeff, mul_sum, coeff_smul, IsLinearMap.mk'_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y _ => ?_
    obtain ⟨z, e⟩ := exists_gap a (ℓ ^ M * t) (k := ⌊η * τ.N i⌋₊) (l := ⌊2 * η * τ.N i⌋₊)
      (Nat.le_floor (by push_cast; linarith [Nat.floor_le (mul_pos p N).le])) (Fintype.equivFin _ y) (Fintype.equivFin _ x)
    simp only [Matrix.map_apply] at c d
    simp only [e, smul_eq_mul, map_mul, map_pow, map_natCast, map_intCast, norm_mul, norm_pow, Nat.cast_mul, Nat.cast_pow]
    grw [c, d, Padic.norm_int_le_one, IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] t, Padic.norm_p]
    rw [← Real.exp_log (one_pos.trans Bop.one_lt)]
    simp only [mul_one, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    rw [nsmul_eq_mul] at big
    nlinarith [mul_le_mul_of_nonneg_left long.le (mul_nonneg M.cast_nonneg Place.log_pos.le)]
  have zero := rk_eq_zero.1 (((Remote.Depth.rk_map_mem ((hasOrder_ord (𝓦.div_nonneg _) o).regular o) (mul_pos θ0 o) _ _ ⟨one_half_pos, one_half_lt_one⟩).2.trans
    ((size.rkAt (hasOrder_ord (𝓦.div_nonneg _) o) o θ0.le).2 (by simp))).antisymm (rk_nonneg _))
  have h : HasValue (redAt v _) (T.op _) 0 := .of_le fun u w r => (mem_bot.1 (zero.le (mem_map_snd.2 ⟨u, r⟩))).symm
  rw [mul_comm _ θ]
  intro U off x m
  simpa using (HasValue.one.sub h).mem (Y := T.K (.single a η) ⊔ U) m fun _ m => by
    obtain ⟨x, mem, y, k, rfl⟩ := Lin.Sub.mem_sup.1 m
    refine Lin.Sub.mem_sup.2 ⟨_, ?_, _, sub_mem k (T.op_mem op off k), (map_add (1 - T.op _) x y).symm⟩
    obtain ⟨w, z⟩ := T.mem_K_single.1 mem
    have := T.op_rem m₁.op m₂ (.of_forall fun _ _ => rfl) x
    rw [show T.rem _ x = 0 from z, map_zero] at this
    unfold gap
    rw [Lin.Map.sub_apply, show T.op _ = _ from T.op_sub m₁.op (m₁.op.comp m₂.op), Lin.Map.sub_apply, ← this, sub_zero]
    exact T.sub_cut_mem w _ _

end

variable {τ : Scale} {L : Lin} [World L] {𝓜 : Matrices τ ℚ Adic.Admissible L} (T : Polys 𝓜) {η ε δ c : ℝ}

theorem excess_le_sum_jets {s : Finset ℚ} (p : 0 ≤ η) (l : T.width ≤ #s * η) (S) {U : L.Sub Unit} (o : On T.sitesᶜ U) : exc S U ≤ ∑ a ∈ s, exc S (T.K (.single a η) ⊔ U) := by
  have key (s : Finset ℚ) : On T.sites (s.inf fun a => T.K (.single a η)) ∧ exc S ((s.inf fun a => T.K (.single a η)) ⊔ U) ≤ ∑ a ∈ s, exc S (T.K (.single a η) ⊔ U) := by
    induction s using Finset.induction with
    | empty => simp [excess_eq_zero₂.2 le_top]
    | insert a s n ih =>
      have := inf_sup_pow (On.indep_compl (T.on_K (.single a η)) o) (On.indep_compl ih.1 o)
      rw [pow_unit] at this
      rw [inf_insert, sum_insert n, this]
      exact ⟨Class.inf _ (T.on_K _) ih.1, by grw [excess_inf_le₂, ih.2]⟩
  refine (excess_mono₃ le_rfl (sup_le (le_trans (b := T.K (∑ a ∈ s, .single a η)) (fun x m => ?_) ?_) le_rfl)).trans (key s).2
  · have k (a) (h : a ∈ s) := T.mem_K_single.1 (inf_le (f := fun a => T.K (.single a η)) h m)
    obtain ⟨a, h⟩ : s.Nonempty := nonempty_iff_ne_empty.2 fun e => T.width_pos.not_ge (by simpa [e] using l)
    exact T.mem_K.2 ⟨(k a h).1, fun a => by by_cases h : a ∈ s <;> simp [Finsupp.single_apply, h, k]⟩
  refine (rk_eq_zero.1 ?_).trans_le bot_le
  rw [T.rk_K (sum_nonneg fun _ _ => by simpa), ← Finsupp.sum_finsetSum_index (by simp) (by simp)]; simp [l]

theorem corank_K (top : T.whole = ⊤) (p : 0 ≤ η) (l : η ≤ T.width) (a) : rk (T.K (.single a η)) = 1 - η / T.width := by
  have := T.width_pos
  simp [T.rk_K (d := .single a η) (by simpa), l, Polys.unit, top]; field_simp

theorem excess_le_of_reduction [Sheaves L] [Places L] {v : L.Place} {h : ℝ} {R} {K U V : L.Sub Unit} (reg : RegularPlace v) (p : 0 < h)
    (k : On R K) (a : On Rᶜ U) (b : On Rᶜ V) (m : Neutral U) (n : Neutral V) (G) :
    (1 - rk K) * exc V U ≤ exc G (redAt v h (K ⊔ U)) + exc G (redAt v h (K ⊔ V)) + (1 - rk K) * rk V - (rk (G ⊔ redAt v h K) - rk K) := by
  have low := Reduction.Valuation.rk_val_le_redAt reg p (.fst + .snd) ((K ⊔ V).prod (K ⊔ U))
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at low
  replace low := (rk_mono (show val v K ⊔ val v (V ⊔ U) ≤ _ by
    rw [Places.val_sup v n m, sup_sup_distrib_left]; gcongr <;> exact sup_le ((val v).mono le_sup_left) ((val v).mono le_sup_right))).trans low
  rw [(On.indep_compl (Places.on_val v k) (Places.on_val v (Class.sup _ b a))).rk_sup, Spec.rk_eq, Spec.rk_eq] at low
  have e (U) : exc (G ⊔ redAt v h K) (redAt v h (K ⊔ U)) ≤ exc G (redAt v h (K ⊔ U)) := by
    have : redAt v h K ≤ redAt v h (K ⊔ U) := (redAt v h).mono le_sup_left
    grw [excess_sup_le₂, excess_eq_zero₂.2 this, add_zero]
  have t := excess_triangle₄ (redAt v h (K ⊔ V)) (G ⊔ redAt v h K) (redAt v h (K ⊔ U))
  rw [exc, excess_swap₂ (G ⊔ _), Spec.rk_eq, Spec.rk_eq, (On.indep_compl k a).rk_sup, (On.indep_compl k b).rk_sup] at t
  rw [exc]; linarith [e U, e V]

variable (O : Origin) {X : Marked ℚ O.L} {u : Dial O.L} {R : Set Site} (r : R.Countable ∧ Disjoint R u.sites ∧ ∀ b, On R (X b)) (mean : X.mean = 1 / 2)
include r mean

theorem exists_sections {w : ℝ} (p : 0 < w) (l : #X.support ≤ w) (c0 : 0 ≤ c) (big : c * #X.support ≤ count O.W.rat.toMatrices X 1 (#X.support / 2)) :
    ∃ (T : Polys O.W.rat.toMatrices) (S : _), T.width = w ∧ T.whole = ⊤ ∧ R ∪ u.sites ⊆ T.sitesᶜ ∧ S ≤ T.sols X 1 ∧ 1 / 2 + #X.support / w * (c ^ 2 - 1 / 4) ≤ rk S ∧
      ∀ a, X a = ⊤ → ∀ η ≥ 0, exc S (T.K (.single a η) ⊔ value O.W.rat.toMatrices u X 1 a) ≤ 8 * η * (η / w) := by
  have E := ExactLines.out O.W.rat
  obtain ⟨T, rfl, top, d⟩ := Polys.exists_frame (𝓜 := O.W.rat.toMatrices) p (r.1.union u.countable)
  obtain ⟨S, -, le, rank, v⟩ := E.sections u T one_pos (by simpa) r.2.2 r.2.1 d
  have unit : T.unit = T.width⁻¹ := by simp [Polys.unit, top]
  refine ⟨T, S, rfl, top, d.subset_compl_right, le, le_trans ?_ rank, fun a t η q => (v a t η q).trans_eq (by rw [unit]; ring)⟩
  grw [unit, ← Theta.le_integral_count E one_pos c0 mean (by simpa using big), mean]
  exact le_of_eq (by field_simp; ring)

variable (const : ∀ a : ℕ, X a = ⊤ → Neutral (value O.W.rat.toMatrices u X 1 a))
include const

theorem exists_near (e : 0 < ε) : ∃ a : ℕ, X a = ⊤ ∧ {b | X b = ⊤ ∧ exc (value O.W.rat.toMatrices u X 1 b) (value O.W.rat.toMatrices u X 1 a) ≤ 42 * ε}.Infinite := by
  obtain ⟨_⟩ : Nonempty (Sheaves O.L) := ⟨inferInstance⟩
  obtain ⟨_⟩ : Nonempty (Places O.L) := ⟨inferInstance⟩
  have E := ExactLines.out O.W.rat
  have off (b) := On.mono (r.2.2 b) r.2.1.subset_compl_right
  obtain ⟨w, p, l, wide⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (#X.support : ℝ)).and ((tendsto_id.const_div_atTop (#X.support : ℝ)).eventually_le_const e)).exists
  obtain ⟨T, S, rfl, top, sub, -, rank, v⟩ := exists_sections O r mean p l le_rfl (by
    obtain ⟨a, t⟩ := X.exists_top
    rw [zero_mul, ← E.integral_step _ one_pos t]; exact intervalIntegral.integral_nonneg (by positivity) fun _ _ => rk_nonneg _)
  obtain ⟨n, one, thin⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop T.width).eventually_le_const e))).exists
  have n0 : (0 : ℝ) < n := one_pos.trans_le one
  have η0 := div_pos p n0
  obtain ⟨A, free⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ (Nat.cast_injective (R := ℚ)).tendsto_cofinite.eventually X.finite : ∀ᶠ a : ℕ in atTop, X a = ⊤)
  obtain ⟨a, m, fill⟩ : ∃ a ∈ Ico A (A + n), rk S / n ≤ exc S (T.K (.single a (T.width / n))) := exists_le_of_sum_le (by simpa using n0) <| by
    have := excess_le_sum_jets T (s := (Ico A (A + n)).map Nat.castEmbedding) η0.le (by simp [mul_div_cancel₀ _ n0.ne']) S (Class.bot _)
    simpa [mul_div_cancel₀ _ n0.ne'] using this
  have ta := free a (mem_Ico.1 m).1
  let := atPrime 2
  have law := RankTwoForms.PlaceLaw.of (V := O.W.rat.div ellSpot) ⟨O.W.rat.div_nonneg _, O.W.rat.unit_pos.trans_eq (O.W.rat.divisorDegree_div _).symm⟩
  have := law.isProbability
  obtain ⟨x, pos, lim⟩ := (law.ae_ord_pos.and (law.ae_tendsto_atTop (.fst + .snd) (S.prod (T.K (.single a (T.width / n)))))).exists
  obtain ⟨θ, θ0, keep⟩ := ((eventually_gt_atTop 0).and (lim.eventually_const_le (sub_lt_self _ (div_pos e n0)))).exists
  rw [RankTwoForms.testAt_eq_redAt (O.W.rat.div_nonneg _) pos θ0, Lax.map_prod, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at keep
  obtain ⟨d, d0, le⟩ := red_K_le T pos η0 θ0
  refine ⟨a, ta, Set.infinite_of_injective_forall_mem (f := fun t : ℕ => ((a + d * t : ℕ) : ℚ)) (fun s t h => by simpa [d0.ne'] using h) fun t => ?_⟩
  have tb := free (a + d * t) (le_add_right (mem_Ico.1 m).1)
  have on {a} (t : X a = ⊤) := On.mono (E.on_value u one_pos t off r.2.2) sub
  have rank' {a} (t : X a = ⊤) := (E.rk_value u one_pos t off).trans mean
  replace le := le a t _ (on tb)
  have deep := mul_pos pos θ0
  generalize a + d * t = b, ord (O.W.rat.div ellSpot) x * θ = h at *
  have lie {a η} (t : X a = ⊤) (p : 0 ≤ η) := ((redAt x h).excess_spec_le _ _).trans (v a t η p)
  have h₁ := lie ta η0.le; have h₂ := (excess_mono₃ le_rfl le).trans (lie tb (mul_pos two_pos η0).le)
  rw [mul_div_assoc, div_div_cancel_left' p.ne'] at h₂; rw [div_div_cancel_left' p.ne'] at h₁
  refine ⟨tb, (div_le_div_iff_of_pos_right n0).1 ?_⟩
  have := excess_le_of_reduction ((hasOrder_ord (O.W.rat.div_nonneg _) pos).regular pos) deep
    (T.on_K (.single a (T.width / n))) (on ta) (on tb) (const a ta) (const b tb) (redAt x h S)
  rw [rank' tb] at this; rw [exc] at fill
  rw [corank_K T top η0.le (div_le_self p.le one), div_div_cancel_left' p.ne'] at this fill
  replace rank := div_le_div_of_nonneg_right (show 1 / 2 - ε ≤ rk S by simp only [id] at wide; linarith) n0.le
  replace thin := div_le_div_of_nonneg_right thin n0.le
  simp only [id, div_eq_mul_inv] at this fill keep h₁ h₂ rank thin ⊢
  linarith

theorem sq_le (c0 : 0 ≤ c) (big : c * #X.support ≤ count O.W.rat.toMatrices X 1 (#X.support / 2))
    (bal : ∀ U, #X.support * (rk U / 2 - δ) ≤ ∑ b ∈ X.support, exc U (X b)) : c ^ 2 ≤ δ := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  have E := ExactLines.out O.W.rat
  have off (b) := On.mono (r.2.2 b) r.2.1.subset_compl_right
  have one : (1 : ℝ) ≤ #X.support := Nat.one_le_cast.2 (card_pos.2 (nonempty_iff_ne_empty.2 fun h => by simp [Marked.mean, h] at mean))
  have p := one_pos.trans_le one
  obtain ⟨a, ta, many⟩ := exists_near O r mean const (ε := ε / 50) (by positivity)
  obtain ⟨T, S, w, top, sub, le, rank, v⟩ := exists_sections O r mean p le_rfl c0 big
  have on {a} (t : X a = ⊤) := On.mono (E.on_value u one_pos t off r.2.2) sub
  have half := (E.rk_value u one_pos ta off).trans mean
  have o := on ta
  generalize value O.W.rat.toMatrices u X 1 a = U at *
  obtain ⟨n, n1, thin⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop 1).and
    ((tendsto_id.const_div_atTop (#X.support : ℝ)).eventually_le_const (u := ε / 50) (by positivity)))).exists
  have n0 : (0 : ℝ) < n := one_pos.trans_le n1
  obtain ⟨s, mem, rfl⟩ := many.exists_subset_card_eq n
  have h₁ := (excess_le_sum_jets T (s := s) (div_pos p n0).le (by rw [mul_div_cancel₀ _ n0.ne', w]) S o).trans (sum_le_card_nsmul _ _ (ε / #s) fun b m => by
    obtain ⟨t, near⟩ := mem m
    have := excess_sup_pow₂ (On.indep_compl (T.on_K (.single b (#X.support / #s))) (on t)).symm (On.indep_compl (T.on_K _) o).symm
    rw [pow_unit, sup_comm, sup_comm U, corank_K T top (div_pos p n0).le ((div_le_self p.le n1).trans w.ge), sub_sub_cancel, w] at this
    grw [excess_triangle₄, v b t _ (div_pos p n0).le, this, near, div_div_cancel_left' p.ne', show _ / (#s : ℝ) ≤ _ from thin]
    exact le_of_eq (by ring))
  have h₂ := (excess_le_sum_jets T (s := X.support) zero_le_one (by simp [w]) (S ⊓ U) (Class.bot _)).trans
    (sum_le_sum (g := fun b => (rk U - exc U (X b)) / #X.support) fun b _ => by
      have ob := On.mono (On.inl (r.2.2 b)) sub
      refine (excess_mono₃ (show S ⊓ U ≤ T.K (.single b 1) ⊔ U ⊓ X b from fun x m => ?_) le_rfl).trans ?_
      · obtain ⟨w, k⟩ := (T.mem_sols fun b => On.mono (On.inl (r.2.2 b)) sub).1 (le m.1)
        exact (T.mem_K_sup (Class.inf _ o ob) w).2 ⟨T.cut_mem _ _ o m.2, k b⟩
      rw [sup_bot_eq, exc, sup_of_le_left le_sup_left, (On.indep_compl (T.on_K _) (Class.inf _ o ob)).rk_sup, corank_K T top zero_le_one (w ▸ one), w, excess_eq_rank_sub_rank_inf₂]
      exact le_of_eq (by ring))
  rw [nsmul_eq_mul, mul_div_cancel₀ _ n0.ne', excess_eq_rank_sub_rank_inf₂] at h₁
  grw [← sum_div, sum_sub_distrib, ← bal, sum_const, nsmul_eq_mul, ← mul_sub, mul_div_cancel_left₀ _ p.ne'] at h₂
  rw [div_self p.ne'] at rank; rw [excess_bot₂] at h₂
  linarith

open SteinbergRankThree.Line SteinbergRankThree.Line.Theta in
omit r mean const in
theorem eventually_balanced {𝔩 : Ideles.Place ℚ} {μ : Away 𝔩 → L.Sub Unit} {M j X} (h : Marking μ M δ) (b : AreBoxes μ j X) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ U, #(X m).support * (rk U / 2 - (δ + 2 * ε)) ≤ ∑ a ∈ (X m).support, exc U (X m a) := by
  obtain ⟨I, D, a, -, low⟩ := h.inner ε e
  have pos (m : ℕ) : 0 < (Ideles.pnorm 𝔩 : ℝ) ^ (m + j) := zpow_pos (mod_cast Ideles.pnorm_pos 𝔩) _
  have lim (Y) := (((tendsto_sample j (D Y)).div (h.tendsto_card b) h.pos.ne').congr fun m => div_div_div_cancel_right₀ (pos m).ne' ..).sub_const ((D Y).mass / M)
  filter_upwards [(tendsto_finsetSum I fun Y _ => (lim Y).abs).eventually_le_const (u := ε) (by simpa), (h.tendsto_card b).eventually_const_lt h.pos] with m near n U
  replace n := (div_pos_iff_of_pos_right (pos m)).1 n
  have one : ∑ Y ∈ I, (sample (m + j) (D Y)).sum (fun _ t => t) * exc U Y ≤ ∑ a ∈ (X m).support, exc U (X m a) := by
    have key (Y) (i : Y ∈ I) (x) (n : sample (m + j) (D Y) x ≠ 0) : sample (m + j) (D Y) x ≤ 1 ∧ X m x = Y := by
      obtain ⟨k, q, n⟩ := of_sample n
      rw [q, b, ite_eq_left k]; exact ((a Y i).2.2 _).imp_right (· n)
    refine (sum_le_sum fun Y i => ?_).trans (sum_fiberwise_le_sum_of_sum_fiber_nonneg (t := I) (g := X m) fun _ _ => sum_nonneg fun _ _ => exc_nonneg ..)
    rw [Finsupp.sum, sum_mul]
    refine (sum_le_sum fun x k => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun x k => ?_) fun _ _ _ => exc_nonneg ..) <;>
      obtain ⟨l, e⟩ := key Y i x (Finsupp.mem_support_iff.1 k)
    exacts [e ▸ mul_le_of_le_one_left (exc_nonneg ..) (e ▸ l), by simp [e, (a Y i).1]]
  have two := low (.refl _) U
  simp only [GaussianFoundations.Galois.PartialFieldEmb.refl_apply] at two
  rw [← le_div_iff₀' h.pos, sum_div] at two
  grw [← one, ← le_div_iff₀' n, sum_div]
  refine le_trans (by rw [sum_sub_distrib]; linarith) (sum_le_sum (f := fun Y => (D Y).mass * exc U Y / M -
    |(sample (m + j) (D Y)).sum (fun _ t => t) / #(X m).support - (D Y).mass / M|) fun Y _ => ?_)
  rw [mul_div_right_comm, mul_div_right_comm]
  generalize (D Y).mass / M = x, (sample (m + j) (D Y)).sum (fun _ t => t) / #(X m).support = y
  nlinarith [neg_abs_le (y - x), abs_nonneg (y - x), exc_nonneg U Y, (excess_le_rk₂ U Y).trans (rk_le_one U)]

end Moving

open SteinbergRankThree.Line.Theta in
theorem Moving.exists_line {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝔩} {𝓦 : Wide τ F L} (S : Design 𝔩 𝓦) :
    ∃ X, AreBoxes S.μ 0 X ∧ ∀ᶠ m in atTop, S.gain * #(X m).support ≤ count 𝓦.toMatrices (X m) 1 (#(X m).support / 2) :=
  have b := S.areBoxes 1 0
  ⟨_, (congrArg (AreBoxes · 0 _) (funext fun v => congrArg S.μ (one_smul (Away 𝔩)ˣ v))).mp b, ((tendsto_zpow 𝔩 _ 0).eventually S.big).mono fun _ h => by
    simpa only [one_mul, Design.P] using h (Away.adele (0 : Away 𝔩)) 1 one_pos⟩

theorem Moving.exists_box (O : Origin) (𝔩 : Ideles.Place ℚ) :
    ∃ (X : Marked ℚ O.L) (u : Dial O.L) (a : ℕ), X a = ⊤ ∧ (∀ b, On u.sitesᶜ (X b)) ∧ ¬Neutral (value O.W.rat.toMatrices u X 1 a) := by
  obtain ⟨S⟩ : Nonempty (SteinbergRankThree.Line.Theta.Design 𝔩 O.W.rat) := inferInstance
  obtain ⟨X, b, big⟩ := exists_line S
  obtain ⟨m, mean, big, bal⟩ := ((S.marking.eventually_mean b).and (big.and (eventually_balanced S.marking b (ε := (S.gain ^ 2 - S.δ) / 4) (by linarith [S.lt])))).exists
  by_contra! no
  have on (a) : On S.R (X m a) := by rw [b]; split_ifs; exacts [S.on_μ _, Class.top _]
  linarith [S.lt, sq_le O ⟨S.spec.1, S.spec.2.1, on⟩ mean (fun a t => no _ _ a t fun b => On.mono (on b) S.spec.2.1.subset_compl_right) S.gain_nonneg big bal]

theorem exists_moving (O : Origin) : ∃ (X : Marked ℚ O.L) (a : ℕ) (s : ℝ) (u : Dial O.L), X a = ⊤ ∧ (∀ b ∈ X.support, ∃ n : ℕ, n = b) ∧ 0 < s ∧
    (∀ b, On u.sitesᶜ (X b)) ∧ ¬Neutral (value (O.W.wide (algebraMap ℚ Qbar)).toMatrices u X s a) := by
  obtain ⟨X, u, a, t, off, h⟩ := Moving.exists_box O (Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩)
  obtain ⟨A, low⟩ := ((X.support.eventually_all.2 fun b _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (-b))).exists
  obtain ⟨d, d0, int⟩ : ∃ d : ℕ, (d : ℚ) ≠ 0 ∧ ∀ b ∈ X.support, (b + A).den ∣ d := ⟨∏ b ∈ X.support, (b + A).den, by positivity, fun _ => dvd_prod_of_mem _⟩
  let move (e : ℚ ≃ ℚ) : Marked ℚ O.L := ⟨X ∘ e, X.finite.preimage e.injective.injOn, fun _ => X.neutral _⟩
  let e : ℚ ≃ ℚ := (Equiv.divRight₀ _ d0).trans (.subRight A)
  have ea (b) : e (((a + A) * d : ℕ) + 1 * b) = a + (d : ℚ)⁻¹ * b := by simp [e]; field_simp; ring
  have top : move e ((a + A) * d : ℕ) = ⊤ := by simpa [move, t] using congrArg X (ea 0)
  refine ⟨move e, _, 1, u, top, fun b m => ?_, one_pos, fun _ => off _, fun n => h (cast (congrArg (Neutral ·) ?_) n)⟩
  · replace m : e b ∈ X.support := by simpa [move] using m
    obtain ⟨k, q⟩ := int _ m
    obtain ⟨n, eq⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (neg_le_iff_add_nonneg'.1 (low _ m)))
    refine ⟨n * k, ?_⟩
    rw [Nat.cast_mul, ← Int.cast_natCast n, ← eq, ← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, ← q]; simp [e, d0]
  have E := ExactLines.out O.W.rat
  let Y := move (((Equiv.mulLeft₀ 1 one_ne_zero).trans (.addLeft (((a + A) * d : ℕ) : ℚ))).trans e)
  have one := E.step_affine (X' := Y) one_pos top one_ne_zero fun _ => rfl
  rw [E.step_affine (X' := Y) one_pos t (inv_ne_zero d0) fun b => congrArg X (ea b)] at one
  rw [show O.W.wide (algebraMap ℚ Qbar) = O.W.rat from congrArg _ (Subsingleton.elim ..), value, value, one, card_equiv e (t := X.support) (by simp [move])]

end SteinbergForms.Sheets.Lines
