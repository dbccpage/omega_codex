import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.StarInequality
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.FractionApproximation

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Finset Polynomial
open Fintype (card)
open Real (logb)
open scoped PowerSeries NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P ι : Type} [Leaf P] [Fintype ι] {U Y : Set P} {u : ℝ → P → ℝ} {T : Set Cl} {α : ι → Cl} {π l β : Cl} {c : Cl → P} {R : ℕ}

theorem exists_harmonic (n : π ≠ 0) (le : ‖π‖ ≤ 1) (unit : ∀ j, ‖α j‖ = 1 ∧ ‖π‖ < 1) (ap : ∀ i j, i ≠ j → ‖α i - α j‖ = 1) (q : Cl[X]) (z : q ≠ 0)
    (h : ∀ t, ‖t‖ < ‖π‖⁻¹ → (∀ j, ‖π‖ < ‖t - α j‖) → q.eval t ≠ 0) : ∃ r : Option ι → ℝ, ∏ j, r j = ‖q.eval 0‖ ^ (card ι + 1) ∧
      ∀ j, ∀ᶠ x in gaussPoint, ‖q.eval (endAt π α j x)‖ = r j := by
  classical
  have one : 1 ≤ ‖π‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 n)).2 le
  induction q using roots_induction with
  | const c => exact ⟨fun _ => ‖c‖, by simp [pow_succ']⟩
  | step q γ nq i =>
    obtain ⟨r, e, g⟩ := i nq fun t a b e => h t a b (by simp [e])
    refine ⟨fun j => (j.elim (max ‖γ‖ ‖π‖⁻¹) fun j => max ‖α j - γ‖ ‖π‖) * r j, ?_, fun j => ?_⟩
    · rw [prod_mul_distrib, e, eval_mul, norm_mul, mul_pow]; congr 1
      simp only [Fintype.prod_option, Option.elim, eval_sub, eval_X, eval_C, zero_sub, norm_neg]
      obtain l | l := le_or_gt ‖π‖⁻¹ ‖γ‖
      · have k (j) : ‖α j - γ‖ = ‖γ‖ := (norm_sub_rev ..).trans (ultrametric_norm_sub_eq ((unit j).1.trans_lt (((one_lt_inv₀ (norm_pos_iff.2 n)).2 (unit j).2).trans_le l)))
        simp [k, l, le.trans (one.trans l), pow_succ']
      obtain ⟨i, d⟩ : ∃ i, ‖γ - α i‖ ≤ ‖π‖ := by by_contra! k; exact h γ l k (by simp)
      rw [norm_eq_of_lt (d.trans_lt ((unit i).2.trans_eq (unit i).1.symm)), (unit i).1, Fintype.prod_eq_single i fun j k => ?_]
      · simp [one, norm_sub_rev (α i), d, n]
      · rw [← sub_sub_sub_cancel_right _ _ (α i), ultrametric_norm_sub_eq (d.trans_lt ((unit i).2.trans_eq (ap j i k).symm)), ap j i k, max_eq_left le]
    obtain _ | j := j
    · filter_upwards [g none, gauss_affine (-γ) π⁻¹] with x a b
      rw [eval_mul, norm_mul, a]; congr 1; simpa [endAt, inv_mul_eq_div, neg_add_eq_sub] using b
    · filter_upwards [g j, gauss_affine (α j - γ) π] with x a b
      rw [eval_mul, norm_mul, a]; simp [endAt, add_sub_right_comm, b]

theorem bound_fraction {p q : Cl[X]} {B : ℝ} (z : p.eval β = 0) (n : l ≠ 0) (far : Far l β q) (h : ∀ t, ‖t‖ = 1 → ‖p.eval (β + l * t)‖ ≤ B * ‖q.eval (β + l * t)‖)
    {s : Cl} (le : ‖s‖ ≤ 1) : ∀ᶠ 𝕜 in atTop, SeriesBound₂ 𝕜 (‖s‖ * B) (ex (l * s) β p * ix (l * s) β q) := by
  obtain ⟨⟨r, e, b, -⟩, r', e', -, f⟩ := And.intro (exists_gaussNorm l β p) (exists_gaussNorm l β q)
  obtain ⟨t, u, e, e'⟩ := (gauss_norm.and (e.and e')).exists
  have h := h t u
  rw [e, e', ← f far] at h
  have eq : ex (l * s) β p = (ex l β p).rescale s := RingHom.congr_fun (f := (ex (l * s) β).toRingHom) (g := (PowerSeries.rescale s).comp (ex l β).toRingHom) (by
    have (a : Cl) : (PowerSeries.C a).rescale s = .C a := by ext (_ | _) <;> simp only [PowerSeries.coeff_rescale] <;> simp
    ext : 2 <;> simp [this, mul_assoc]) p
  filter_upwards [b, Coef.eventually_mem s, Far.bound (l := l * s) fun γ d => far γ (d.trans_le (by grw [norm_mul, le, mul_one]))] with 𝕜 b m k
  refine (SeriesBound₂.mul (r := ‖s‖ * r) (fun d => ?_) k.2).mono (by grw [h]; simp [mul_assoc, far.ne n])
  rw [← PowerSeries.coeff_def rfl, eq, PowerSeries.coeff_rescale]
  cases d ()
  · simpa [z] using Below.zero (mul_nonneg (norm_nonneg s) (b 0).nonneg)
  · exact .mul ⟨pow_mem m _, (norm_pow ..).trans_le (pow_le_of_le_one (norm_nonneg _) le (by omega))⟩ (b _)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem IsLength.curve_le (h : IsLength K Y u) (inn : Inner U Y) (cv : IsCurve T U c) (n : π ≠ 0) (le : ‖π‖ ≤ 1) (unit : ∀ j, ‖α j‖ = 1 ∧ ‖π‖ < 1)
    (ap : ∀ i j, i ≠ j → ‖α i - α j‖ = 1) (mem : ∀ t, ‖t‖ < ‖π‖⁻¹ → (∀ j, ‖π‖ < ‖t - α j‖) → t ∈ T) (ends : ∀ j, ∀ᶠ x in gaussPoint, endAt π α j x ∈ T)
    {θ b : ℝ} {θs : Option ι → ℝ} (ps : 0 ≤ θs) (e : ∑ j, θs j = (card ι + 1) * θ) (fr : ∃ᶠ x in gaussPoint, b ≤ ∑ j, u (θs j) (c (endAt π α j x))) :
    b ≤ (card ι + 1) * u θ (c 0) := by
  refine (h.sum_le (d := Unit) inn le unit ap (fun t _ => c t) (fun 𝕜 D => Eventually.frequently ?_) ps e (by simpa only [Fintype.sum_unique])).trans (by simp)
  obtain ⟨p, q, eq⟩ := cv.exists_denom
  obtain ⟨R, -, _, _, -, -, -, reg, -⟩ := id inn
  have qπ := norm_pos_iff.2 n
  filter_upwards [inn.exists_fraction σ 𝕜 D] with C frac
  let l := π * ℓ * ℓ ^ (C + R)
  have l₁ : ‖(ℓ : Cl) ^ (C + R)‖ ≤ 1 := (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) norm_l_lt.le)
  have l₂ : ‖π * ℓ‖ < ‖π‖ := (norm_mul ..).trans_lt (mul_lt_of_lt_one_right qπ norm_l_lt)
  have ll : ‖l‖ ≤ ‖π‖ := by grw [norm_mul, l₁, l₂, mul_one]
  let s (β v) := ((ℓ : Cl) ^ C)⁻¹ • (ex l β (p v - .C (coord (c β) v) * q) * ix l β q)
  have van (β : T) (v) : (p v - .C (coord (c β) v) * q).eval β.1 = 0 := by simp [eq β β.2]
  have zero (β : T) (v) : (s β v).constantCoeff = 0 := by simp [s, eq β β.2]
  let Ψ (β : T) : _ →ₐ[Cl] Cl⟦X⟧ := MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (zero β))
  let G : Submonoid Cl[X] := ⟨⟨{q | ∀ t ∈ T, q.eval t ≠ 0}, fun a b t m => by simp [a t m, b t m]⟩, by simp⟩
  let Φ (β : T) := (Ψ β).comp ((MvPowerSeries.rescaleAlgHom fun _ => (ℓ : Cl) ^ C).comp (expandAt (coord (c β))))
  have poly (f : MvPolynomial (Var P) Cl) : ∃ p, ∃ q ∈ G, ∀ β : T, Φ β f * ex l β q = ex l β p ∧ f.eval (coord (c β)) * q.eval β.1 = p.eval β.1 := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨.C a, 1, one_mem _, by simp⟩
    | add _ _ a b =>
      obtain ⟨⟨p, q, m, e⟩, p', q', m', e'⟩ := And.intro a b
      exact ⟨p * q' + p' * q, _, mul_mem m m', fun β => by simp only [map_add, map_mul, eval_add, eval_mul, ← (e β).1, ← (e β).2, ← (e' β).1, ← (e' β).2]; constructor <;> ring⟩
    | mul_X f v a =>
      obtain ⟨p', q', m, e⟩ := a
      refine ⟨p' * p v, q' * q, mul_mem m fun t m => (eq t m).1, fun β => ⟨?_, by simp [← (e β).2, eq β β.2]; field_simp [(eq β β.2).1]⟩⟩
      have : Φ β (.X v) = .C (coord (c β) v) + (ℓ : Cl) ^ C • s β v := by
        simp only [Φ, AlgHom.comp_apply, expandAt, MvPolynomial.aeval_X, map_add, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.rescaleAlgHom,
          MvPowerSeries.substAlgHom_X, Pi.smul_apply', map_smul, Ψ]; rfl
      rw [map_mul, this, smul_inv_smul₀ (pow_ne_zero _ l_ne)]; simp only [map_mul, map_sub, ex_C, ← (e β).1]
      linear_combination Φ β f * ex l β q' * (ex l β (p v) - .C (coord (c β) v) * ex l β q) * expansion_mul_inverse (l := l) (eq β β.2).1
  obtain ⟨Q, mQ, N, frac⟩ := frac (deg := natDegree) G (fun β : T => c β) Ψ (ex l ·) ⟨natDegree_C, natDegree_add_le, fun _ _ => natDegree_mul_le⟩ (fun β => cv.mem β β.2)
    fun _ f fn => by
      obtain ⟨a, b, ⟨w, ew⟩, e⟩ := exists_quotient fn
      obtain ⟨⟨p, q, m, x⟩, p', q', m', y⟩ := And.intro (poly a) (poly b)
      refine ⟨p * q', q * p', mul_mem m fun t k => by simp [← (y ⟨t, k⟩).2, ew, m' t k], fun β => ?_⟩
      simp only [map_mul, ← (x β).1, ← (y β).1, Φ, AlgHom.comp_apply, ← e, MvPowerSeries.rescaleAlgHom_apply]; ring
  choose! g deg err using frac
  have m₀ (t) (d : ‖0 - t‖ < ‖π‖) : t ∈ T := by
    have d : ‖t‖ < 1 := by simpa using d.trans_le le
    exact mem t (d.trans_le ((one_le_inv₀ qπ).2 le)) fun j => by rw [norm_sub_rev, ultrametric_norm_sub_eq (d.trans_eq (unit j).1.symm), (unit j).1]; exact (unit j).2
  have key (β) (d : ∀ t, ‖β - t‖ < ‖π‖ → t ∈ T) : Unfolds U Y 𝕜 C D l (fun f i => .of fun _ _ : Unit => g f i) β (fun _ => c β) (logb ℓ ‖Q.eval β‖) := by
    have m := d β (by simpa)
    have int (v) := bound_fraction (l := π * ℓ) (q := q) (B := ℓ ^ R) (van ⟨β, m⟩ v) (mul_ne_zero n l_ne) (fun γ l => (eq γ (d γ (l.trans l₂))).1) (fun t u => by
      have k := d (β + π * ℓ * t) (by simpa [u] using l₂)
      grw [← ultrametric_norm_sub_le₇ (r := ℓ ^ R) ((reg _ (cv.mem _ k)).1.1 v) ((reg _ (cv.mem _ m)).1.1 v), ← norm_mul, sub_mul]; simp [eq _ k]) l₁
    let a : Arc (Var P) := ⟨s β, zero ⟨β, m⟩, (eventually_all.2 int).exists.imp fun 𝕜 b v =>
      ((b v).smul (.self (inv_mem (pow_mem (natCast_mem ..) _)))).mono (by simp [pow_add, l_pos.ne'])⟩
    obtain ⟨_, b⟩ := (Far.bound (l := l) fun γ k => mQ γ (d γ (k.trans_le ll))).exists
    have pos := norm_pos_iff.2 (mQ β m)
    let E : Cl⟦X⟧ˣ := .mkOfMulEqOne _ _ (expansion_mul_inverse (l := l) (mQ β m))
    have one : Sized 0 fun _ : σ => (1 : Matrix Unit Unit Cl⟦X⟧) := .const (𝕜 := ⊥) fun _ _ => SeriesBound₂.monomial .one 0
    refine ⟨fun _ => a, fun i => (E⁻¹ ^ σ.N i).map (Matrix.scalar Unit).toMonoidHom, 1, fun _ => cv.mem β m,
      ⟨(Sized.of_pow (η := 1) (n := σ.N) (inv_pos.2 pos) (by simp) fun i _ _ => b.2.pow (σ.N i)).mono (by simp),
        (Sized.of_pow (η := 1) (n := σ.N) pos (by simp) fun i _ _ => b.1.pow (σ.N i)).mono (by simp)⟩, ⟨one, one⟩, fun f mf => ?_⟩
    obtain ⟨e, ⟨𝕜₁, r, pr, sz⟩, k⟩ := err f mf ⟨β, m⟩
    obtain ⟨𝕜₂, ba, l₂⟩ := (a.bound.and (eventually_ge_atTop 𝕜₁)).exists
    refine ⟨𝕜₂, r, pr, sz.mono fun i sz _ _ => ?_⟩
    change SeriesBound₂ _ _ _; convert ba _ _ (Sizes.mono sz l₂ le_rfl) using 1
    have k : a.hom (seriesAt C (c β) (f i) - e i) * (E ^ σ.N i).1 = ex l β (g f i) := k i
    rw [map_sub, ← Units.eq_mul_inv_iff_mul_eq, ← inv_pow] at k
    simp only [Pi.one_apply, Units.val_one, mul_one, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique]
    change a.hom _ - (E⁻¹ ^ σ.N i).1 * ex l β (g f i) = _; linear_combination k
  have z := mQ 0 (m₀ 0 (by simpa))
  obtain ⟨r, er, gr⟩ := exists_harmonic n le unit ap Q (by rintro rfl; simp at z) fun t a b => mQ t (mem t a b)
  refine ⟨l, mul_ne_zero (mul_ne_zero n l_ne) (pow_ne_zero _ l_ne), N, _, _, (logb ℓ <| r ·), ll, ?_, fun f m i _ _ => deg f m i, key 0 m₀, fun j => ?_⟩
  · rw [← Real.logb_prod _ _ (prod_ne_zero_iff.1 (by simpa only [er] using pow_ne_zero _ (norm_ne_zero_iff.2 z))), er]; simp [Real.logb_pow]
  filter_upwards [gr j, gauss_class (ends j)] with x e k
  refine e ▸ key _ fun t d => ?_
  obtain _ | j := j
  · simpa [endAt, n] using k (t * π) (by
      rw [norm_sub_rev, show x - t * π = (x / π - t) * π by field_simp]; grw [norm_mul, le, mul_one]; exact d.trans_le le)
  · obtain ⟨t, rfl⟩ : ∃ y, t = α j + π * y := ⟨(t - α j) / π, by field_simp; ring⟩
    exact k t (by simpa [endAt, ← mul_sub, mul_lt_iff_lt_one_right qπ, norm_sub_rev] using d)

theorem IsLength.isSuper (h : IsLength K Y u) (i : Inner U Y) (p : ∀ z ∈ U, ∀ θ ≥ 0, 0 ≤ u θ z) (c : ∀ z ∈ U, ConcaveOn ℝ (.Ici 0) (u · z)) : IsSuper U u := by
  refine ⟨p, c, fun {T c} cv mem ends θ t ε q => by_contra fun n => ?_, fun {T c S π} cv s θ θ' b' θs b t ts e far near => ?_⟩
  · simpa [q.not_ge] using h.curve_le (α := Empty.elim) (θ := θ) (θs := fun _ => θ) (b := u θ (c 0) + ε) i cv one_ne_zero (by simp) (by simp) (by simp) (by simpa)
      (by simpa [Option.forall, endAt]) (fun _ => t) (by simp) ((not_eventually.1 n).mono fun x l => by rw [Fintype.sum_option]; simpa [endAt] using le_of_not_ge l)
  · simpa using h.curve_le (α := fun a : S => a) (θ := θ) (θs := (·.elim θ' (θs ·))) (b := b' + ∑ a ∈ S, b a) i cv s.ne s.lt.le (fun a => ⟨s.unit a a.2, s.lt⟩)
      (fun a b n => s.apart a a.2 b b.2 (Subtype.val_injective.ne n)) (by simpa using s.inner) (Option.rec s.far fun a => s.near a a.2) (Option.rec t fun a => ts a a.2)
      (by simp [e, sum_attach]) ((far.and (S.eventually_all.2 near)).mono fun x l => by
        grw [l.1, sum_le_sum l.2, ← sum_attach]; simp [endAt]).frequently

theorem inner_around (z : P) {δ δ' : ℝ} (p : 0 < δ) (l : δ < δ') : Inner (around R δ z) (around (R + 1) δ' z) := by
  obtain ⟨x, (lo : δ < ‖x‖), (hi : ‖x‖ < δ')⟩ := exists_nnnorm_between (a := ⟨δ, p.le⟩) (b := ⟨δ', (p.trans l).le⟩) l
  obtain ⟨𝕜, hz, hx⟩ := ((Coef.eventually_has z).and (Coef.eventually_mem x)).exists
  obtain ⟨R', v⟩ := exists_region z
  obtain ⟨t, sub, fin, net⟩ := Rees.exists_net P (R' + (R + 1) + (R' + (R + 1)) + 1)
  have px := p.trans lo
  have pw {a} (m : a ∈ t) (y : P) := norm_pos_iff.2 (wall_ne_zero (sub m) y)
  refine ⟨R, 𝕜, (fun a y => a (coord y) / (x * a (coord z))) '' t ∪ (fun a y => a (coord z) / (x * a (coord y))) '' t, δ / ‖x‖, (div_lt_one px).2 lo,
    (fin.image _).union (fin.image _), ?_, fun y m => ⟨m.1, ?_⟩, fun y m k => ⟨m, fun a w => ?_⟩⟩
  · rintro _ (⟨a, m, rfl⟩ | ⟨a, m, rfl⟩) <;> have k := (Leaf.isWall a (sub m)).mem hz
    · exact (isFn_wall (sub m)).div (isFn_const (inv_mem (mul_mem hx k)))
    · exact (isFn_const k).div ((IsInv.const hx).mul (isFn_wall_inv (sub m)))
  · rintro _ (⟨a, w, rfl⟩ | ⟨a, w, rfl⟩) <;> rw [norm_div, norm_mul]
    · grw [(m.2 a (sub w)).1, mul_div_mul_right _ _ (pw w z).ne']
    · grw [(m.2 a (sub w)).2, mul_div_mul_right _ _ (pw w y).ne']
  obtain ⟨b, mb, d, ld, e⟩ := net a w
  have eq {y : P} (m : y ∈ region P (R' + (R + 1))) : ‖a (coord y)‖ = ‖b (coord y)‖ := by
    generalize R' + (R + 1) = R at *
    have : ‖Rees.affine d (coord y)‖ ≤ ℓ ^ R := ultrametric_norm_add_le₇ (by grw [norm_algebraMap', norm_fst_le, ld, ← one_lt_l, one_pow])
      (ultrametric_norm_sum_le₈ fun i _ => by grw [norm_smul, norm_le_pi_norm d.2, norm_snd_le, ld, one_mul]; exact m.1 i)
    refine (congrArg _ (e _)).trans (ultrametric_norm_sub_eq ?_)
    grw [norm_mul, this, ← inv_le_of_inv_le₀ (b := (ℓ : ℝ) ^ R) (pw mb y) ((norm_inv _).ge.trans (m.2 b (sub mb)))]
    have := l_pos; rw [norm_pow, norm_ell, inv_pow]; simp only [pow_add]; field_simp; exact one_lt_l
  have x := k _ (.inl ⟨b, mb, rfl⟩)
  have x' := k _ (.inr ⟨b, mb, rfl⟩)
  rw [norm_div, norm_mul, div_le_one (mul_pos px (pw mb _))] at x x'
  grw [eq (region_mono (by omega) m), eq (region_mono (by omega) v), ← hi]; exact ⟨x, x'⟩

end SteinbergForms.Length
