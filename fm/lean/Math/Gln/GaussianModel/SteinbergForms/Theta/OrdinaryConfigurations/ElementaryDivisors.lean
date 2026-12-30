import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.Defs
import Gln.GaussianModel.SteinbergForms.Theta.Adic.MatrixConfigurations

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass Maass.Adic SteinbergRankThree SteinbergRankThree.Half Matrix Module NumberField Real
open GaussianFoundations (Spot)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Fintype (card)

variable {τ : Scale} {ι κ μ : τ → Type} {F : Type} [Field F] [NumberField F]

theorem exists_integral {a : ∀ i, Matrix (κ i) (ι i) F} (h : Admissible a) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ i in τ.𝒰, ∀ u v, IsIntegral ℤ ((D : F) ^ τ.N i * a i u v) ∧ house (a i u v) ≤ D ^ τ.N i := by
  obtain ⟨S, h⟩ := h
  have one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) : HeightOneSpectrum.adicAbv F v n ≤ 1 := HeightOneSpectrum.adicAbv_natCast_le_one F v n
  have fin (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ∀ᶠ m : ℕ in atTop, HeightOneSpectrum.adicAbv F v m.factorial ≤ exp (-S (some v)) := by
    have l : HeightOneSpectrum.adicAbv F v (algebraMap (𝓞 F) F v.asIdeal.absNorm) < 1 := (v.adicAbv_coe_lt_one_iff _ _).2 v.asIdeal.absNorm_mem
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (exp_pos (-S (some v))) l
    filter_upwards [eventually_ge_atTop (v.asIdeal.absNorm ^ k)] with m b
    obtain ⟨c, e⟩ := Nat.dvd_factorial (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) k) b
    grw [e, Nat.cast_mul, map_mul, one v c, ← l]; simp
  obtain ⟨m, fin, big⟩ := (((S.support.preimage some (Option.some_injective _).injOn).eventually_all.2 fun v _ => fin v).and
    ((tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).eventually_ge_atTop (exp (S none)))).exists
  refine ⟨_, m.factorial_pos, h.mono fun i h u u' => ⟨?_, ?_⟩⟩
  · obtain ⟨x, e⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F ((m.factorial : F) ^ τ.N i * a i u u') fun v => by
      have f : HeightOneSpectrum.adicAbv F v m.factorial ≤ exp (-S (some v)) := by
        by_cases z : S (some v) = 0; exacts [by simpa [z] using one v _, fin v (by simpa)]
      have h : HeightOneSpectrum.adicAbv F v _ ≤ _ := h (some v) u u'
      have : HeightOneSpectrum.adicAbv F v ((m.factorial : F) ^ τ.N i * a i u u') ≤ 1 := by
        grw [map_mul, map_pow, f, h, ← exp_nat_mul, ← exp_add]; simp [mul_comm]
      exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 this
    exact e ▸ x.2
  obtain l | l := le_total (house (a i u u')) 1
  · exact l.trans (one_le_pow₀ (mod_cast m.factorial_pos))
  refine ((le_self_pow₀ l finrank_pos.ne').trans (h none u u')).trans ?_
  rw [mul_comm, exp_nat_mul]; gcongr; exact big

theorem adm_map (j : F →+* Qbar) {a : ∀ i, Matrix (μ i) (ι i) F} (h : Admissible a) : Adm fun i => (a i).map j := ⟨F, _, _, j, a, h, .of_forall fun _ => rfl⟩

namespace Adm
variable {a : ∀ i, Matrix (κ i) (ι i) Qbar}

theorem of_integral {s : Finset Qbar} {D : ℕ} {C : ℝ} (z : 0 < D)
    (h : ∀ᶠ i in τ.𝒰, ∀ u v, a i u v ∈ Subfield.closure (s : Set Qbar) ∧ IsIntegral ℤ ((D : Qbar) ^ τ.N i * a i u v) ∧ ∀ e : Qbar →+* ℂ, ‖e (a i u v)‖ ≤ exp (C * τ.N i)) :
    Adm a := by
  obtain ⟨n, m⟩ := (s.eventually_all.2 fun x _ => show ∀ᶠ n in atTop, x ∈ layer n from
    let ⟨n, m⟩ := exists_layers.choose_spec.2 x; (eventually_ge_atTop n).mono fun _ l => layer_mono l m).exists
  let j := algebraMap (layer n) Qbar
  let b (i) := (a i).map (Function.invFun j)
  have e : ∀ᶠ i in τ.𝒰, ∀ u v, j (b i u v) = a i u v := h.mono fun i h u v => Function.invFun_eq ⟨⟨_, Subfield.closure_le (t := (layer n).toSubfield) |>.2 m (h u v).1⟩, rfl⟩
  have k : Admissible fun i => (D : layer n) ^ τ.N i • b i := (Below.of_isIntegral (C := log D + C) <| by
    filter_upwards [h, e] with i h e u v
    refine ⟨(isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by convert (h u v).2.1 <;> first | exact Subsingleton.elim _ _ | simp [e]), (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun φ => ?_⟩
    have := (h u v).2.2 (ComplexEmbedding.lift Qbar φ)
    rw [← e, ComplexEmbedding.lift_algebraMap_apply] at this
    rw [add_mul, exp_add, mul_comm (log _), exp_nat_mul, exp_log (by positivity)]
    grw [← this]; simp).admissible
  refine ⟨layer n, inferInstance, inferInstance, j, b, ?_, e.mono fun i e => Matrix.ext fun u v => (e u v).symm⟩
  simpa [smul_smul, z.ne'] using (Admissible.pow (D : layer n)⁻¹ (n := τ.N) (C := 1) (by simp)).smul k

theorem eventually_layer (h : Adm a) : ∀ᶠ n in atTop, ∃ b : ∀ i, Matrix (κ i) (ι i) (layer n), Admissible b ∧ ∀ᶠ i in τ.𝒰, a i = (b i).map (algebraMap _ Qbar) := by
  obtain ⟨F, _, _, j, b, h, e⟩ := h
  filter_upwards [eventually_factors j] with n
  rintro ⟨f, rfl⟩; exact ⟨_, h.map f, e⟩

theorem of_entries {κ' ι' : τ → Type} (h : Adm a) (e : ∀ i, κ' i → ι' i → Option (κ i × ι i)) : Adm fun i => .of fun u v => (e i u v).elim 0 fun p => a i p.1 p.2 := by
  obtain ⟨F, _, _, j, b, h, k⟩ := h
  refine ⟨F, _, _, j, fun i => .of fun u v => (e i u v).elim 0 fun p => b i p.1 p.2, h.of_entries (.of_forall fun i u v => ?_), k.mono fun i k => Matrix.ext fun u v => ?_⟩
  all_goals cases t : e i u v <;> simp [*]
  exact .inr ⟨_, _, rfl⟩

theorem congr {b} (h : Adm a) (e : ∀ᶠ i in τ.𝒰, a i = b i) : Adm b :=
  let ⟨F, _, _, j, c, h, k⟩ := h; ⟨F, _, _, j, c, h, (e.and k).mono fun _ h => h.1 ▸ h.2⟩

theorem fromRows {b : ∀ i, Matrix (μ i) (ι i) Qbar} (h : Adm a) (k : Adm b) : Adm fun i => fromRows (a i) (b i) :=
  let ⟨_, ⟨_, h, e⟩, _, k, f⟩ := (h.eventually_layer.and k.eventually_layer).exists
  (adm_map _ (h.fromRows k)).congr (by filter_upwards [e, f] with i e f; rw [e, f, fromRows_map])

theorem mul [∀ i, Fintype (ι i)] {b : ∀ i, Matrix (ι i) (μ i) Qbar} (h : Adm a) (k : Adm b) (p : τ.Poly fun i => card (ι i)) : Adm fun i => a i * b i :=
  let ⟨_, ⟨_, h, e⟩, _, k, f⟩ := (h.eventually_layer.and k.eventually_layer).exists
  (adm_map _ (h.mul k p)).congr (by filter_upwards [e, f] with i e f; rw [e, f, Matrix.map_mul])

end Adm

variable [Datum]

theorem norm_le_one_of_isIntegral {k : Type} [CommRing k] (f : k →+* Cl) {x : k} (h : IsIntegral ℤ x) : ‖f x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := Cl))).isIntegral_iff_v_le_one.1 (h.map f.toIntAlgHom).tower_top

theorem one_le_norm_mul (f : F →+* Cl) {x : F} {H : ℝ} (i : IsIntegral ℤ x) (z : x ≠ 0) (h : ∀ e : F →+* ℂ, ‖e x‖ ≤ H) : 1 ≤ ‖f x‖ * H ^ finrank ℚ F := by
  let y : 𝓞 F := ⟨x, i⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (Ideal.span {y}).absNorm_mem
  have n : (Ideal.span {y}).absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 fun h => z congr($(Ideal.span_singleton_eq_bot.1 h).1)
  have a : ((Ideal.span {y}).absNorm : ℝ) ≤ H ^ finrank ℚ F := by
    have := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ (y : F))‖)
    rw [← Algebra.coe_norm_int, map_intCast, norm_prod, Complex.norm_intCast] at this
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, this, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with e; exact h e
  generalize (Ideal.span {y}).absNorm = m at e n a
  have b : ‖(m : Cl)‖ ≤ ‖f x‖ := by
    rw [← map_natCast (f.comp (algebraMap (𝓞 F) F)), e, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_isIntegral f c.2)
  grw [← a, ← b, ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast n), Padic.valuation_natCast,
    _root_.zpow_neg, zpow_natCast, one_le_inv_mul₀ (pow_pos (mod_cast (Fact.out : ℓ.Prime).pos) _)]
  exact mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero n) pow_padicValNat_dvd

theorem norm_det_le_of_near {r : ℕ} {a b : Matrix (Fin r) (Fin r) Cl} {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (h : ∀ u v, ‖a u v‖ ≤ 1) (k : ∀ u v, ‖(a - b) u v‖ ≤ δ) :
    ‖a.det‖ ≤ δ ^ (r - b.rank) := by
  have one (u v) : ‖b u v‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (a u v) (-(a - b) u v)).trans (max_le (h u v) (by grw [norm_neg, k, d1]))
  rw [← add_sub_cancel b a, show (b + (a - b)).det = ∑ s : Finset (Fin r), det (.of (s.piecewise b (a - b))) from detRowAlternating.map_add_univ ..]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s _ => ?_
  by_cases z : det (.of (s.piecewise b (a - b))) = 0
  · rw [z, norm_zero]; positivity
  have l : s.card ≤ b.rank := by
    have i : LinearIndependent Cl (b.submatrix ((↑) : s → _) id).row := by
      convert (linearIndependent_rows_of_det_ne_zero z).comp ((↑) : s → _) Subtype.val_injective using 1
      ext u v; simp [Finset.piecewise]
    simpa [i.rank_matrix] using rank_submatrix_le b ((↑) : s → _) id
  grw [← pow_le_pow_of_le_one d0 d1 (Nat.sub_le_sub_left l r), ← det_transpose, det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun g _ => ?_
  rw [norm_units_zsmul, norm_prod]
  refine le_of_le_of_eq (b := ∏ u, if u ∈ sᶜ then δ else 1) ?_ (by rw [Fintype.prod_ite_mem]; simp [Finset.card_compl])
  gcongr with u
  by_cases m : u ∈ s
  · simpa [m, Finset.piecewise] using one ..
  · simpa [m, Finset.piecewise] using k ..

theorem one_le_of_near {m n : Type} [Fintype m] [Fintype n] [Nonempty n] (f : F →+* Cl) {a : Matrix m n F} {b : Matrix m n Cl} {δ H : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (h1 : 1 ≤ H)
    (h : ∀ u v, IsIntegral ℤ (a u v) ∧ ∀ e : F →+* ℂ, ‖e (a u v)‖ ≤ H) (k : ∀ u v, ‖(a.map f - b) u v‖ ≤ δ) :
    1 ≤ δ ^ (a.rank - b.rank) * ((card n * H) ^ card n) ^ finrank ℚ F := by
  obtain ⟨s, t, z⟩ := exists_minor a
  have r := a.rank_le_card_width
  refine (one_le_norm_mul f (x := (a.submatrix s t).det) (H := (card n * H) ^ card n) (IsIntegral.det fun _ _ => (h ..).1) z fun e => ?_).trans ?_
  · rw [e.map_det]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) fun _ _ => (h ..).2 e).trans ?_
    grw [Fintype.card_fin, nsmul_eq_mul, Nat.factorial_le_pow, Nat.cast_pow, ← mul_pow]
    exact le_trans (by gcongr) (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (mod_cast Fintype.card_pos) h1) r)
  gcongr
  rw [f.map_det]
  exact (norm_det_le_of_near (b := b.submatrix s t) d0 d1 (fun _ _ => norm_le_one_of_isIntegral f (h ..).1) fun _ _ => k ..).trans
    (pow_le_pow_of_le_one d0 d1 (Nat.sub_le_sub_left (rank_submatrix_le ..) _))

theorem ordinary_map (f : F →+* Cl) {a : ∀ i, Matrix (κ i) (ι i) F} (h : Admissible a) : Ordinary fun i => (a i).map f := by
  obtain ⟨D, z, h⟩ := exists_integral h
  obtain ⟨𝕜, m⟩ := Coef.exists_subset (Set.finite_range fun u => f (finBasis ℚ F u))
  refine .of_le (r := ‖(D : Cl)‖⁻¹) 𝕜 (h.mono fun i h u v => ⟨?_, ?_⟩)
  · rw [map_apply, ← (finBasis ℚ F).sum_repr (a i u v), map_sum]
    exact sum_mem fun u _ => by rw [map_rat_smul]; exact SubfieldClass.qsmul_mem _ _ (m ⟨u, rfl⟩)
  rw [inv_pow, ← one_div, le_div_iff₀' (by simp [pow_pos, z.ne'])]
  simpa using norm_le_one_of_isIntegral f (h u v).1

theorem Adm.ordinary {a : ∀ i, Matrix (κ i) (ι i) Qbar} (h : Adm a) (f : Qbar →+* Cl) : Ordinary fun i => (a i).map f :=
  let ⟨_, _, _, j, _, h, e⟩ := h; (ordinary_map (f.comp j) h).congr (e.mono fun _ e => by rw [e]; rfl)

theorem Adm.tendsto_ordRank [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {a : ∀ i, Matrix (κ i) (ι i) Qbar} (h : Adm a) (f : Qbar →+* Cl)
    (p : τ.Poly fun i => card (ι i)) (n : ∀ᶠ i in τ.𝒰, Nonempty (ι i)) : Tendsto (fun i => ((a i).rank / card (ι i) : ℝ)) τ.𝒰 (𝓝 (ordRank fun i => (a i).map f)) := by
  obtain ⟨ρ, t⟩ : ∃ ρ, Tendsto (fun i => ((a i).rank / card (ι i) : ℝ)) τ.𝒰 (𝓝 ρ) := ⟨_, tendsto_ratio fun i => (a i).rank_le_card_width⟩
  obtain e | l := (ordRank_le_of_tendsto (a := fun i => (a i).map f) n (by simpa only [rank_map_field] using t)).eq_or_lt
  · rwa [e]
  obtain ⟨b, -, null, s⟩ := exists_tendsto_ordRank n (h.ordinary f)
  obtain ⟨ε, e0, l⟩ := exists_between (sub_pos.2 l)
  obtain ⟨F, _, _, j, c, h, e⟩ := h
  obtain ⟨D, z, h⟩ := exists_integral h
  obtain ⟨C, c0, big⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const e0).eventually_gt_atTop ((1 + 2 * D) * finrank ℚ F : ℝ))).exists
  obtain ⟨i, e, h, _, p, null, l⟩ := (e.and <| h.and <| n.and <| (p.le_exp one_pos).and <| (nullMatrix_iff.1 null (-C)).and ((t.sub s).eventually_const_le l)).exists
  have N := τ.N_pos i
  have key := one_le_of_near (f.comp j) (a := (D : F) ^ τ.N i • c i) (b := (D : Cl) ^ τ.N i • b i) (δ := exp (-C * τ.N i)) (H := exp (2 * D * τ.N i)) (exp_nonneg _)
    (by simpa using by positivity) (one_le_exp (by positivity)) (fun u v => ⟨(h u v).1, fun e => by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul, map_pow, map_natCast, norm_pow, Complex.norm_natCast,
        show exp (2 * D * τ.N i) = exp D ^ τ.N i * exp D ^ τ.N i by rw [← exp_nat_mul, ← exp_add]; ring_nf]
      have : (D : ℝ) ≤ exp D := by linarith [add_one_le_exp D]
      grw [norm_embedding_le_house, (h u v).2]; gcongr⟩) fun u v => by
      refine le_trans ?_ (null u v)
      simpa [e, ← mul_sub] using mul_le_of_le_one_left (norm_nonneg (f (j (c i u v)) - b i u v))
        (pow_le_one₀ (n := τ.N i) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one Cl D))
  have r {k : Type} [Field k] [CharZero k] (a : Matrix (κ i) (ι i) k) : ((D : k) ^ τ.N i • a).rank = a.rank :=
    rank_smul_of_mem_nonZeroDivisors _ (by simp [z.ne'])
  rw [← sub_div, le_div_iff₀ (by positivity), e, rank_map_field] at l
  have l : ε * card (ι i) ≤ ((c i).rank - (b i).rank : ℕ) := l.trans (sub_le_iff_le_add.2 (mod_cast le_tsub_add))
  grw [r, r, p] at key
  simp only [← exp_add, ← exp_nat_mul, one_le_exp_iff] at key
  have := mul_lt_mul_of_pos_left big (show (0 : ℝ) < τ.N i * card (ι i) by positivity)
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ C * τ.N i by positivity)
  dsimp at *; linarith

end SteinbergForms.Theta
