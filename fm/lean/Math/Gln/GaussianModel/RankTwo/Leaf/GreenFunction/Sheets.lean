import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.LatticeExponents
import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.Units

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory ValuedField

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {ι α : Type} [Finite ι]
  {A : Pt → F.Sub ι} {H : Heights 𝓕} {t t' : ℚ} {Q : ℚ → Orbit} {φ : ℚ → 𝕋} {M M' : K.Mod ι} {R : ℕ → ℚ} {O : Origin V}

def origin (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (t : ℚ) : Ultrafilter Pt := (Q t).point.map (· + (φ t, 0))

theorem exponent_origin (h : 𝓕.Fn A) (w : M ≋ ball 0) (w' : M' ≋ ball 0) :
    V.exponent A (origin Q φ t) M M' = ⇑(ev Q φ (latticeExponentFunction V A M) t - ev Q φ (latticeExponentFunction V A M') t) := by
  ext θ
  simp only [ContinuousMap.sub_apply, ev, rot_apply, latticeExponentFunction_apply h w, latticeExponentFunction_apply h w']
  rw [← (V.regular_expAt h _ _ w).value_map_rotate (Q t).generic, ← (V.regular_expAt h _ _ w').value_map_rotate (Q t).generic, ← V.exponent_eq_value,
    ← V.exponent_eq_value, ← V.exponent_add A _ M M' (ball 0) θ, add_sub_cancel_right, origin]

theorem tame_latticeExponentFunction (h : 𝓕.Fn A) (w : M ≋ ball 0) : Tame Q φ (latticeExponentFunction V A M) :=
  have ⟨_, p, a, b⟩ := w.exists_pos
  (exists_compact h V p).imp fun _ s => ⟨s.1, fun t => by simpa using! s.2 _ M 1 (φ t) (Q t).generic one_pos (by simpa using a) (by simpa using b)⟩

def Agrees (O : Origin V) (Q : ℚ → Orbit) (φ : ℚ → 𝕋) : Prop := ∃ ω : ℕ → 𝕋, Tendsto ω O.𝒱 (𝓝 0) ∧
  ∀ (T : ℕ) f, Regular f → ∀ θ, value (Q T).point f (θ + φ T) = value (O.point T) f (θ + ω T)

theorem inner_comm (T : Term F K ι) (d) : T.inner V d ≋ ball 0 := by have := T.lattice_L; unfold Term.inner; within

theorem Agrees.exists_order (a : Agrees O Q φ) (h : 𝓕.Fn A) (T : Term F K ι) (t : ℝ) (f) : ∃ g : C(𝕋, ℝ), T.order O A = g ∧
    Tendsto (fun s : ℕ => (s - t)⁻¹ • (ev Q φ (latticeExponentFunction V A (T.inner V (s - t))) s - f)) O.𝒱 (𝓝 g) := by
  obtain ⟨ω, z, e⟩ := a
  refine (exists_ord (Y := T.Y) O h T.nonneg T.lattice_L t).imp fun g l => ⟨l.1, ?_⟩
  have := ((continuous_rot continuous_fst continuous_snd).tendsto _).comp (z.prodMk_nhds l.2)
  convert (((tendsto_natCast_div_add_atTop (-t)).mono_left O.le).smul (this.sub ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ).mono_left O.le).smul_const f))).congr'
    (((eventually_gt_atTop 0).filter_mono O.le).mono fun s p => ?_) using 2 <;> ext θ
  · simp
  have w := inner_comm (V := V) T (s - t)
  simp [ev, ← Term.inner.eq_1, latticeExponentFunction_apply h w, expC_apply h (O.over s).generic _ w, V.exponent_eq_value, e s _ (V.regular_expAt h _ _ w), ← sub_eq_add_neg]
  field

variable [Complete F] [Maass.IsRich F] {J : V.Jensen H} (E : Units (degrees J) 1 R)
include E

theorem integral_terms_le [Finite α] [Nonempty α] (o : ∀ t, (Q t).Over V 0 t) (a : Agrees O Q φ) (j : ℕ)
    (split : Split (degrees J) Q (V.ideal ^ j) ((degrees J).critical - j) φ) (T : α → Term F K ι) (h : 𝓕.Fn A) (l : (degrees J).critical - j < t) (r : t < t')
    (per : ∀ i, Per (V.ideal ^ j) (latticeExponentFunction V A (T i).M (Q t))) (steady : ∀ i, Steady Q φ (latticeExponentFunction V A (T i).M) t) :
    ∫ θ, ⨆ i, (fold V.p j (fun θ => (T i).order O A θ + (T i).rise A V (origin Q φ t) (origin Q φ t') (t' - t) θ / (t' - t)) θ -
      laplace V.p j (t - (degrees J).critical) (V.exponent A (origin Q φ t) (T i).M (ball 0)) θ) ≤ H.ht A := by
  have := Fintype.ofFinite α
  have ne := (V.hasOrd_pow j).ne_bot
  obtain ⟨Δ, inv, lap⟩ := exists_laplace l
  let e (M) := ev Q φ (latticeExponentFunction V A M)
  choose g ord lim using fun i => a.exists_order h (T i) t (e (T i).L t)
  let S (i) := (t' - t : ℝ)⁻¹ • (e (T i).M t' - e ((T i).inner V (t' - t)) t' - (e (T i).M t - e (T i).L t))
  have rise (i) : (fun θ => (T i).order O A θ + (T i).rise A V (origin Q φ t) (origin Q φ t') (t' - t) θ / (t' - t)) = ⇑(S i + g i) := by
    ext θ; simp [Term.rise, ord, exponent_origin h (T i).lattice_L (T i).lattice_M, exponent_origin h (inner_comm (T i) _) (T i).lattice_M, S, e]; ring
  have base (i) : V.exponent A (origin Q φ t) (T i).M (ball 0) = e (T i).M t := by
    ext θ; simp [exponent_origin h (T i).lattice_M (.refl _), e, ev, latticeExponentFunction_apply h (.refl _), value]
  simp only [rise, base, lap, fold_eq]
  refine integral_iSup_le (I := V.ideal ^ j) (f := fun i => torsionAverage _ (S i + g i) - Δ (e (T i).M t)) (fun i ω z θ => ?_) fun χ sim p => ?_
  · simp only [ContinuousMap.sub_apply, periodic_torsionAverage _ _ ω z, ← lap, laplace, Leaf.fold, e, ev, rot_apply, add_right_comm _ ω, per i ω z]
  suffices ∑ i, avg (χ i * (S i + g i - Δ (e (T i).M t))) ≤ H.ht A by simpa only [mul_sub, map_sub, (p _).avg_mul ne] using this
  refine le_of_tendsto (tendsto_finsetSum _ fun i _ => (avg.continuous.tendsto _).comp ((((lim i).const_add _).sub_const _).const_mul _))
    (((tendsto_natCast_atTop_atTop.eventually_ge_atTop t').filter_mono O.le).mono fun s b => ?_)
  obtain ⟨v, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (T i).o)).exists
  obtain ⟨N, zero, mem⟩ := exists_ideals J h pos (r.le.trans b)
  choose f mf ef using fun i => mem ⊥ (T i).M (by within) (T i).lattice_M v (by simp)
  choose L mL eL using fun i => mem ((T i).L ⊓ sub (V.emb (T i).Y)) (T i).L (by have := (T i).lattice_L; within) (T i).lattice_L _ ⟨(T i).nonneg, le i⟩
  replace ef (i u) (a : t ≤ u) (b : u ≤ s) : ev Q φ (f i) u = e (T i).M u + (u - t : ℝ) • (v * target A) • 1 := by
    have w := (T i).lattice_M
    ext θ
    simp [e, ev, ef i _ u (o u) a b, latticeExponentFunction, expC_apply h (Q u).generic _ w, expC_apply (M := twist (v * (u - t)) (T i).M) h (Q u).generic _ (by within),
      V.exponent_twist h (Q u).generic _ _ _ _ w (.refl _)]; ring
  replace eL (i u) (a : t ≤ u) (b : u ≤ s) : ev Q φ (L i) u = e ((T i).inner V (u - t)) u := congr(rot _ $(eL i _ u (o u) a b))
  have := poisson o E (V.hasOrd_pow j) split l inv zero mf mL sim p r b
    (fun i ω z θ => by
      have (θ : 𝕋) := congr($(ef i t le_rfl (r.le.trans b)) (θ - φ t))
      simp [e, ev] at this; simp [this, per i ω z])
    fun i => (steady i).congr (r.trans_le b) _ (ef i)
  have one : v * target A * ∑ i, avg (χ i) = v * target A := by rw [← map_sum, avg_apply]; simp [(sim _).2]
  have z : (t' - t : ℝ) ≠ 0 := by simpa [sub_eq_zero] using r.ne'
  have self (i) : (T i).inner V 0 = (T i).L := by simp [Term.inner, twist_zero]
  rw [← sub_le_iff_le_add, ← one, mul_sum, ← sum_sub_distrib] at this
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) this
  rw [← smul_eq_mul (v * target A), ← map_smul, ← map_sub, Function.comp]
  congr 1; ext θ
  simp [slopes, ef, eL, r.le, b, r.le.trans b, S, self]; field

theorem nonempty_sheets (O : Origin V) : Nonempty (Sheets H O) := by
  choose x ω ox e using fun T => exists_orbit (O.over T)
  obtain ⟨Q, o, q⟩ : ∃ Q : ℚ → Orbit, (∀ t, (Q t).Over V 0 t) ∧ ∀ T : ℕ, Q T = x T := by
    choose Q o using Orbit.exists_over V 0
    exact ⟨fun t => if ⌊t⌋₊ = t then x ⌊t⌋₊ else Q t, by grind, by simp⟩
  obtain ⟨φ, one, two, a⟩ : ∃ φ, Split (degrees J) Q ⊤ (degrees J).critical φ ∧ Split (degrees J) Q V.ideal ((degrees J).critical - 1) φ ∧ Agrees O Q φ := by
    obtain ⟨φ, one, two⟩ := E.exists_origins o
    obtain ⟨c, l⟩ : ∃ c, Tendsto (fun T => ω T - φ T) O.𝒱 (𝓝 c) := ⟨_, (O.𝒱.map fun T => ω T - φ T).le_nhds_lim⟩
    exact ⟨(φ · + c), Split.congr one c (by simp), Split.congr two c (by simp), _, sub_self c ▸ l.const_sub c, fun T f r θ => by rw [e T f r, q]; congr 1; module⟩
  have lip {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {M M' : K.Mod ι} {t t' : ℚ} (h : 𝓕.Fn A) (w : M ≋ ball 0) (w' : M' ≋ ball 0) (l : (degrees J).critical - 1 < t)
      (r : t ≤ t') : ∫ θ, |V.exponent A (origin Q φ t') M M' θ - V.exponent A (origin Q φ t) M M' θ| ≤ 2 * H.ht A * (t' - t) := by
    obtain ⟨S, -, m⟩ := exists_lattices J h le_rfl
    obtain ⟨N, s⟩ := S.exists_sub (m M' w')
    obtain ⟨X, c, i⟩ := tame_latticeExponentFunction (V := V) (Q := Q) (φ := φ) h w
    obtain ⟨Y, d, j⟩ := tame_latticeExponentFunction (V := V) (Q := Q) (φ := φ) h w'
    simpa only [exponent_origin h w w'] using! E.lipschitz o one two (by simpa using s _ (m M' w')) (s _ (m M w))
      ⟨_, (c.prod d).image continuous_sub, fun t => ⟨(_, _), ⟨i t, j t⟩, rfl⟩⟩ l r
  have steady {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {M : K.Mod ι} {t : ℚ} (h : 𝓕.Fn A) (w : M ≋ ball 0) (l : (degrees J).critical - 1 < t) :
      Steady Q φ (latticeExponentFunction V A M) t :=
    have ⟨_, z, m⟩ := exists_lattices J h le_rfl
    (tame_latticeExponentFunction h w).steady fun _ => E.lipschitz o one two z (m M w) (tame_latticeExponentFunction h w) l
  have per {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {M : K.Mod ι} {t : ℚ} (h : 𝓕.Fn A) (w : M ≋ ball 0) (l : t < (degrees J).critical) : Per V.ideal (latticeExponentFunction V A M (Q t)) :=
    have ⟨_, z, m⟩ := exists_lattices J h le_rfl
    E.per o z (m M w) l.le
  refine ⟨(degrees J).critical, origin Q φ, fun t => (o t).point.rotate _, fun {_ _ A L L' t} h w w' l θ => ?_, fun T t t' h l r => ?_, fun T t t' h l b r => ?_, lip⟩
  · have u : L ⊔ L' ≋ ball 0 := by within
    have z : Kills V.ideal V.p.inv := fun _ m => (Angle.coe_mul ..).symm.trans (Angle.coe_eq_zero_iff.2 (V.p.mul_inv_int.2 m))
    simp only [length_eq L L' _ w w', exponent_origin h w' (.refl _), exponent_origin h u (.refl _), ContinuousMap.sub_apply, ev, rot_apply, add_right_comm θ _ (φ t),
      per h w' l _ z, per h u l _ z, per h (.refl _) l _ z]
  · simpa [Leaf.fold] using integral_terms_le E o a 0 (Split.mono one (by simp) (by simp)) T h (by simpa) r (fun _ => (per_top _).mono (by simp)) fun i => steady h (T i).lattice_M (by linarith)
  · simpa using integral_terms_le E o a 1 (Split.mono two (by simp) (by simp)) T h (by simpa) r (fun i => by simpa using per h (T i).lattice_M b)
      fun i => steady h (T i).lattice_M l

end RankTwoForms.Leaf.Green
