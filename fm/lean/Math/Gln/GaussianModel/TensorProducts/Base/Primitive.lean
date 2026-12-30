import Gln.GaussianModel.TensorProducts.Base.Polarisations
import Gln.GaussianModel.TensorProducts.Base.Label

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory Finset Base

variable {I P ι A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ρ : ℝ} {R L Q ω c K : ι → ℝ} {𝒯 : Theory R P} {α : ι → A → ℝ} {S : ι → Finset ℕ}
  {q : ι → ℕ} {a : A} {B Z V : ι → P → ℝ} {X : ι → Loc P} {d y y' : ι → Cls P}

namespace Ready
variable {s : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)} (h : Ready 𝒯 s q c a B)
  (x : Carried 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) X) (o : Over R 𝒯.good Z)
include h x o

theorem kill_total (f : Fit 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) V) (k : Evals R 𝒯.good Z X V y) (b : Bounded R K)
    (le : ∀ i p, |V i p| ≤ K i * zs (S i) p) (sub : ∀ i p, V i p ≠ 0 → (s i).stump (q i) (c i) a p ≠ 0 ∨ bridge (q i) (c i) p ≠ 0) :
    IsNegligibleClass R fun i => cl (s i).total * y i + cl (deep (S i) (ω i) (B i)) * y i := by
  have u := h.normed_total.add (h.site.normed_deep h.bω)
  have g := (u.actual 𝒯).good
  have slim := (slim_abs_of_good f.good).min x.test.slim
  have part := (slim.comp (Sigma.fst (β := fun i => S i))).min_good
    (((h.site.comp (Sigma.fst (β := fun i => S i))).fibre (·.2.2)).normed.actual (𝒯.terms S)).good fun _ p _ => fibreWeight_nonneg _ p
  choose H H' cv cv' sz sz' e using fun r : Σ i, S i => (s r.1).flat r.2 r.2.2
  refine (x.kill f k o u (((IsTest.dv slim g).mul (x.test.mono slim x.lives.tame.step fun _ _ _ => min_le_right ..)).null_sum (s := S)
    (U := fun i r p => min (min |V i p| (strip ρ (α i a) p / 2)) (zp r p)) h.site.card part ?_ ?_)).congr fun _ => by rw [cl_add, add_mul]
  · refine (x.comp (Sigma.fst (β := fun i => S i))).null_of_concave part (g.comp _) cv cv' ⟨_, h.bQ.comp _, sz⟩ ⟨_, h.bQ.comp _, sz'⟩ fun r p m ne => ?_
    obtain ⟨l, z⟩ := lt_min_iff.1 ((part.nonneg r p m).lt_of_ne' ne)
    obtain ⟨v, t⟩ := lt_min_iff.1 l
    have key {σ} (k : OnGraph ρ (α r.1 a) p σ) := e r k z <| (h.support (sub _ p (abs_pos.1 v))).imp_right fun far => by
      have pr := h.site.prime (h.mem r.1)
      have z' := (zp'_pos_iff pr k.ne).1 (far.trans_le' (mul_nonneg (by linarith [h.two_le r.1]) (fibreWeight_nonneg ..)))
      rwa [← leg_eq_of_zp_pos pr z', leg_eq_of_zp_pos (h.site.prime r.2.2) z] at far
    obtain ⟨σ, l, ne, -⟩ := exists_of_strip h.site.pos h.site.small (div_ne_zero_iff.1 t.ne').1
    refine ⟨(key ⟨l.le, ne⟩).2, fun t => ?_⟩
    obtain ⟨σ, k, eq, -⟩ := h.site.on_near t
    rw [← (key k).1, deep, h.site.eq _ p m, eq, zs_eq_zp_of_pos (fun _ => h.site.prime) r.2.2 z]
  · refine .of_le_mul (b.max (.const 1)) fun i p m => ?_
    have z := slim.nonneg i p m
    have l := (min_le_left _ (strip ρ (α i a) p / 2)).trans (le i p)
    generalize min |V i p| (strip ρ (α i a) p / 2) = U at z l ⊢
    have pos (r) (_ : r ∈ S i) := le_min z (fibreWeight_nonneg r p)
    have : min U (zs (S i) p) ≤ ∑ r ∈ S i, min U (zp r p) := by
      obtain ⟨-, e⟩ | ⟨r, m, -, e⟩ := setFibre_eq_zero_or_eq_primeFibre (S := S i) (fun _ => h.site.prime) p <;> rw [e]
      exacts [(min_le_right ..).trans (sum_nonneg pos), single_le_sum pos m]
    have z' := setFibre_nonneg (S i) p
    grw [abs_of_nonneg z, ← this, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (le_mul_of_one_le_left z (le_max_right ..)) (by grw [← le_max_left, l])

variable (un : Under R (fun i => zs (S i)) Z)
include un

theorem kill_bridge (k : Evals R 𝒯.good Z X (fun i => bridge (q i) (c i)) y) : IsNegligibleClass R fun i => cl (curve (q i) (c i / 2)) * y i := by
  have f := h.site.fits_curve_of_exp_le h.mem h.second
  have g := h.site.normed_curve h.mem (Site.one_le h.second)
  have u := (Site.under_curve h.mem (Site.one_le h.second)).trans un
  obtain ⟨t, e⟩ := x.exists_evals f g u
  obtain ⟨d, e'⟩ := x.exists_evals (h.site.fits_deep_of_one_le h.bω h.one_le) (h.site.normed_deep h.bω) .refl
  have one := h.site.point x o h.mem h.first un h.bω h.one_le e e' f fun i p _ _ far =>
    curve_of_ge (half_pos (h.pos i)) (by nlinarith [h.pos i, fibreWeight_nonneg (q i) p])
  have two := h.site.point x o h.mem h.second un h.bω h.one_le e e' f fun i _ _ _ far => curve_of_ge (half_pos (h.pos i)) far.le
  refine (((x.symm h.fit_strip_near_bridge f k e h.normed_bridge g ((Under.of_le h.bridge_le).trans un) u o).add (one.add one)).sub two).congr fun i => ?_
  rw [cl_congr (u := bridge (q i) (c i)) fun p => by rw [bridge, two_mul], cl_sub, cl_add,
    cl_congr (u := fun p : P => zp' (q i) p / (c i / 2)) (v := fun p => zp' (q i) p / c i + zp' (q i) p / c i) fun _ => by ring, cl_add]
  ring

variable (kd : Evals R 𝒯.good (fun i => deep (S i) (ω i) (B i)) X (fun i => deep (S i) (ω i) (B i)) d)
include kd

omit x o un kd in
theorem stump_trunk {i} {p : P} {σ} (k : OnGraph ρ (α i a) p σ) (far : c i / 2 * zp (q i) p < zp' (q i) p) :
    (s i).stump (q i) (c i) a p = zp (q i) p + (s i).shift a (q i) * (zp (q i) p - bridge (q i) (c i) p) := by
  have z := fibreWeight_nonneg (q i) p
  rw [Stumps.stump, (s i).trunk k (h.mem i) (by nlinarith [h.far i]), (s i).associatedObject_eq k,
    tau_of_trunk (h.site.prime (h.mem i)) k.ne (far.trans_le' (by grw [h.site.exp_le k, h.second])),
    min_eq_left ((primeFibre_le_setFibre (h.mem i) p).trans (le_mul_of_one_le_left (setFibre_nonneg ..) (h.one_le i)))]
  ring

theorem curve_tilt (w : 𝒯.full.Label (fun i => strip ρ (α i a)) fun i p => tilt (c i) (α i a) p)
    (x' : Carried 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) fun i => lab (fun p => tilt (c i) (α i a) p) * X i)
    (k : Evals R 𝒯.good Z (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) (fun i => bridge (q i) (c i)) y) :
    IsNegligibleClass R fun i => cl (curve (q i) (c i)) * y i - cl (fun p => 2 * (zp (q i) p + zp' (q i) p)) * d i := by
  have f := h.site.fits_curve_of_exp_le h.mem h.first
  have g := h.site.normed_curve h.mem (Site.one_le h.first)
  have z (i) (p : P) := curve_nonneg (q := q i) (h.pos i).le p
  have z' (i p) := le_min (fibreWeight_nonneg (q i) p) (h.site.nonneg i p)
  obtain ⟨t, e⟩ := x'.exists_evals f g ((Site.under_curve h.mem (Site.one_le h.first)).trans un)
  have W := x.full_isCuttingDivisor.min_good f.good fun i p _ => z i p
  have le (i p) (m : p ∈ 𝒯.good i) : |min (strip ρ (α i a) p) (curve (q i) (c i) p)| ≤ 1 * strip ρ (α i a) p := by
    rw [abs_of_nonneg (W.nonneg i p m), one_mul]; exact min_le_left ..
  have same {i} {p : P} (t : p ∈ near ρ (α i a)) : min (strip ρ (α i a) p) (curve (q i) (c i) p) = curve (q i) (c i) p :=
    let ⟨_, k, e, _⟩ := h.site.on_near t
    min_eq_right ((curve_le_tau (h.site.prime (h.mem i)) k.ne ((h.site.exp_le k).trans (h.first i))).trans e.ge)
  have e₁ := (Evals.label_iff (𝒯 := 𝒯.full) x.test (.of_le_mul (.const 2) fun i p m => (le i p m).trans_eq (by ring)) w W.good (.const 1) le g
    (Theory.Below.refl.of_le fun i p m => (abs_of_nonneg (W.nonneg i p m)).trans_le (min_le_right ..)) ((Site.under_curve h.mem (Site.one_le h.first)).trans un)).1
    (x'.congr ⟨W.good, _, .const 1, fun i p m _ => le i p m⟩ f.good e fun _ _ _ t => (same t).symm)
  obtain ⟨M, bM, lM⟩ := w.bounded
  have f₁ : Fit 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) fun i p => tilt (c i) (α i a) p * min (strip ρ (α i a) p) (curve (q i) (c i) p) := by
    refine ⟨(w.good W.good (.const 1) le).re.congr fun _ _ _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re], M, bM, fun i p m t => ?_⟩
    obtain ⟨σ, k, e, -⟩ := h.site.on_near t
    have pos := ((tau_nonneg p σ).lt_of_ne' k.ne).trans_eq e.symm
    grw [abs_mul, le i p m, one_mul, ← lM i p m pos, Complex.norm_real, norm_eq_abs]
  have m := (h.site.fibre h.mem).normed.min h.site.normed
  have f₂ := ((h.site.fits_of_abs_le_mul_tau m (.const 1) fun i p _ σ _ e => by rw [abs_of_nonneg (z' i p), one_mul, e]; exact min_le_right ..).add (f.const_mul h.bc)).const_mul (.const (-2))
  have g₂ := (m.add (g.const_mul h.bc)).const_mul (.const (-2))
  have u₂ : Under R (fun i p => -2 * (min (zp (q i) p) (B i p) + c i * curve (q i) (c i) p)) Z := by
    refine (Under.of_le_mul ((Bounded.const 2).mul ((Bounded.const 1).add h.bc)) fun i p => ?_).trans un
    have := primeFibre_le_setFibre (h.mem i) p; have := h.pos i; have := min_le_left (zp (q i) p) (B i p); have : curve (q i) (c i) p ≤ zp (q i) p := min_le_left ..
    rw [abs_of_nonpos (by nlinarith [z i p, z' i p])]; nlinarith
  obtain ⟨t₂, e₂⟩ := x.exists_evals f₂ g₂ u₂
  have value (i p) (ne : deep (S i) (ω i) (B i) p ≠ 0) : curve (q i) (c i) p = zp' (q i) p / c i ∧
      -2 * (min (zp (q i) p) (B i p) + c i * curve (q i) (c i) p) = -(2 * (zp (q i) p + zp' (q i) p)) := by
    have l : ω i * zs (S i) p < B i p := by simpa [deep] using ne
    rw [curve_of_le (h.pos i) (h.site.le_of_deep (h.one_le i) ne (h.mem i) (h.first i)), mul_div_cancel₀ _ (h.pos i).ne',
      min_eq_left (by nlinarith [primeFibre_le_setFibre (h.mem i) p, h.one_le i, setFibre_nonneg (S i) p]), neg_mul]
    exact ⟨rfl, rfl⟩
  have move := x.kill_zero (f₁.sub f₂) (x.sub f₁ f₂ e₁ e₂) o (h.site.normed_deep h.bω) fun i p _ t => not_imp_comm.1 fun ne => by
    rw [same t, (value i p ne).2, (value i p ne).1]
    obtain ⟨u, v⟩ | ⟨σ, k, -, -, e⟩ := h.site.of_deep (h.one_le i) ne (h.mem i)
    · rw [u, v]; simp
    have := h.pos i
    obtain ⟨r, l, nz⟩ := t
    have := h.site.small
    rw [tilt, spot_eq nz (by linarith), dwell_apart nz k.ne (by linarith [k.le, abs_sub_le r (α i a) σ, abs_sub_comm (α i a) σ]), e, exp_neg]; field_simp; ring
  exact ((((h.site.curve_congr x' o h.mem h.first h.fit_strip_near_bridge f k e fun i p _ _ _ far =>
    ((bridge_spec (h.pos i) p).2.2.2 far.le).trans (curve_of_ge (h.pos i) far.le).symm).add (h.site.curve_deep x' o h.mem h.first un h.bω h.one_le e)).sub move).sub
    (h.site.deep_mul x o h.mem h.first h.bω h.one_le e₂ kd f₂ g₂ u₂ h.fibre_outer.normed.neg fun i p ne => (value i p ne).2)).congr fun _ => by rw [cl_neg]; ring

theorem primitive (w : 𝒯.full.Label (fun i => strip ρ (α i a)) fun i p => tilt (c i) (α i a) p)
    (x' : Carried 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) fun i => lab (fun p => tilt (c i) (α i a) p) * X i)
    (k : Evals R 𝒯.good Z X (fun i => (s i).stump (q i) (c i) a) y)
    (k' : Evals R 𝒯.good Z (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) (fun i => bridge (q i) (c i)) y') :
    IsNegligibleClass R (fun i => cl (outer (q i) (c i)) * (d i + y i + y' i)) ∧
      ∃ u, Fibre R u ∧ IsNegligibleClass R fun i => cl ((s i).polar (q i) (c i)) * (d i + y i + y' i) - cl (u i) * d i := by
  have fibre {u} (l : Fibre R u) := (h.site.kill_fibre x o h.fit_strip_polarisationPart k l).add (h.site.kill_fibre x' o h.fit_strip_near_bridge k' l)
  have F₁ := (h.site.fibre' h.mem).div_const (.inv_of_le one_pos (Site.one_le h.first))
  have F₂ := (h.site.fibre' h.mem).div_const (.inv_of_le one_pos (Site.one_le h.second))
  have one := (h.site.point x o h.mem h.first un h.bω h.one_le k kd h.fit_strip_polarisationPart fun i p _ k far => by
    rw [h.stump_trunk k (by nlinarith [h.pos i, fibreWeight_nonneg (q i) p]), (bridge_spec (h.pos i) p).2.2.2 far.le]; ring).add (h.curve_tilt x o un kd w x' k')
  have out (q c) : cl (outer q c : P → ℝ) = cl (fun p => 2 * (zp q p + zp' q p)) - cl (curve q c) := cl_sub ..
  constructor
  · exact (((fibre h.fibre_outer).sub one).sub (negligible_sub_of_eqOn_support kd.supp (h.site.normed_curve h.mem (Site.one_le h.first)) F₁.normed
      fun i p ne => curve_of_le (h.pos i) (h.site.le_of_deep (h.one_le i) ne (h.mem i) (h.first i)))).congr fun _ => by rw [out]; ring
  have f := h.site.fits_curve_of_exp_le h.mem h.second
  obtain ⟨t, e⟩ := x.exists_evals f (h.site.normed_curve h.mem (Site.one_le h.second)) ((Site.under_curve h.mem (Site.one_le h.second)).trans un)
  obtain ⟨b, e'⟩ := x.exists_evals h.fit_strip_near_bridge h.normed_bridge ((Under.of_le h.bridge_le).trans un)
  have f' := (f.sub h.fit_strip_near_bridge).const_mul h.bshift
  have two := ((h.site.point x o h.mem h.second un h.bω h.one_le (x.sub h.fit_strip_polarisationPart f' k ((x.sub f h.fit_strip_near_bridge e e').const_mul h.bshift)) kd (h.fit_strip_polarisationPart.sub f')
    fun i p _ k far => by rw [h.stump_trunk k far, curve_of_ge (half_pos (h.pos i)) far.le]; ring).add
    (((h.site.point x o h.mem h.second un h.bω h.one_le e kd f fun i _ _ _ far => curve_of_ge (half_pos (h.pos i)) far.le).sub (h.kill_bridge x o un e')).smul
      h.bshift.ofReal)).add (h.kill_bridge x' o un k')
  obtain ⟨_, v, -, V, value⟩ := h.exists_fibres
  have bound := (h.bω.add h.bQ).add (.const 1)
  have total := ((h.kill_total x o h.fit_strip_polarisationPart k bound h.stump_le fun _ _ => .inl).sub
    (h.site.deep_mul x o h.mem h.first h.bω h.one_le k kd h.fit_strip_polarisationPart h.normed_stump ((Under.of_le_mul bound h.stump_le).trans un) V.normed (value · · · |>.2))).add
    ((h.kill_total x' o h.fit_strip_near_bridge k' (.const 1) (fun i p => (h.bridge_le i p).trans (one_mul _).ge) fun _ _ => .inr).sub
      (x'.kill_zero h.fit_strip_near_bridge k' o (h.site.normed_deep h.bω) fun _ _ _ _ => not_imp_comm.1 h.bridge_deep))
  obtain ⟨u, U, eq⟩ := h.polar_deep
  refine ⟨_, ((U.add V).add (F₁.sub h.fibre_outer)).add (F₂.add (F₂.const_mul h.bshift)), (((((negligible_sub_of_eqOn_support kd.supp h.normed_polar U.normed eq).add
    (fibre (h.fibre.const_mul ((Bounded.const 2).mul h.bQ)))).sub total).add ((fibre h.fibre_outer).sub one)).add ((fibre h.fibre_outer).sub two)).congr fun i => ?_⟩
  unfold Stumps.polar
  simp only [cl_add, cl_sub, cl_mul, out, Algebra.smul_def]; ring

omit x o un kd in
theorem label_tilt (five : ∀ i, 𝒯.good i ⊆ placesOver {q | 5 ≤ q}) : 𝒯.full.Label (fun i => strip ρ (α i a)) fun i p => tilt (c i) (α i a) p := by
  have k := label_full (χ := fun _ σ => (exp (-σ) : ℝ)) h.site.bounded five h.site.pos h.site.small ⟨Q, h.bQ, fun i σ l => ?_⟩
  · exact ((Label.const k.slim ((Bounded.const (-2)).mul h.bc.ofReal)).mul ((Label.const k.slim (.const 1)).add k)).congr fun _ _ _ _ => by simp [tilt]
  have le {σ} (l : |σ - α i a| < 1 / 4) : ‖exp (-σ)‖ ≤ Q i :=
    (abs_exp _).trans_le ((exp_le_exp.2 (by linarith [abs_lt.1 l, neg_abs_le (α i a)])).trans (h.exp_le i))
  simp only [← Complex.ofReal_sub, Complex.norm_real]
  exact ⟨le l, fun r m => (convex_ball (α i a) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun σ _ => (hasDerivAt_neg σ).exp.hasDerivWithinAt)
    (fun σ l => by rw [mul_neg_one, norm_neg]; linarith [le l, add_one_le_exp (Q i)]) l m⟩

theorem primitive' (five : ∀ i, 𝒯.good i ⊆ placesOver {q | 5 ≤ q}) (e : ∀ i, cut (fun p => strip ρ (α i a) p / 2) * X i = X i)
    (k : Evals R 𝒯.good Z X (fun i => (s i).stump (q i) (c i) a) y)
    (k' : Evals R 𝒯.good Z (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) (fun i => bridge (q i) (c i)) y') :
    IsNegligibleClass R (fun i => cl (outer (q i) (c i)) * (d i + y i + y' i)) ∧
      ∃ u, Fibre R u ∧ IsNegligibleClass R fun i => cl ((s i).polar (q i) (c i)) * (d i + y i + y' i) - cl (u i) * d i :=
  h.primitive x o un kd (h.label_tilt five) (x.label (h.label_tilt five) e) k k'

end Ready
end GaussianTensorProducts
