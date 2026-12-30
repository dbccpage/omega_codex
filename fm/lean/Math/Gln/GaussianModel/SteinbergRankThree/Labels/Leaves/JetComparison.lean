import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.ShortCokernels
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Trace
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Basic
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section

namespace SteinbergRankThree.Thick
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open Fintype (card)

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {ρ ρ' c t n : ℕ} {C δ : ℝ} {y z : P} {𝕜 : Coef}

theorem exists_jetOf_eq_single (m : z ∈ region P ρ) (h : 𝕜.Has z) {j} (l : ρ * n ≤ j) (x : Jet P n) :
    ∃ f ∈ Integral 𝕜 (region P ρ), jetOf n z f = (ℓ : Cl) ^ j • Pi.single x 1 := by
  have a := isFn_monomialAt h x.1
  refine ⟨fun y => ℓ ^ j * monomialAt z x.1 y, ⟨by is_fn, fun y k => ?_⟩, by rw [jetOf_const_mul _ a, jetOf_monomialAt]⟩
  have d (v) : ‖coord y v - coord z v‖₊ ≤ ℓ ^ ρ := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (k.1 v) (by simpa using m.1 v))
  simp only [monomialAt, nnnorm_mul, nnnorm_prod, nnnorm_pow, nnnorm_ell, inv_pow]
  refine inv_mul_le_one_of_le₀ ?_ zero_le
  grw [d, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← pow_mul]
  exact pow_le_pow_right' one_lt_ell.le ((Nat.mul_le_mul_left _ x.2.le).trans l)

variable (σ) in
theorem exists_basis (m : y ∈ region P ρ) (h : 𝕜.Has y) (t : ℕ) : ∃ (g g' : ∀ i, Matrix (Jet P (t * σ.N i)) (Jet P (t * σ.N i)) Cl)
    (F : ∀ i, Jet P (t * σ.N i) → Integral 𝕜 (region P ρ)), Denom ((ρ + 1) * t) g ∧ Denom ((ρ + 1) * t) g' ∧ ∀ᶠ i in σ.𝒰, g' i * g i = 1 ∧
      (∀ f ∈ Integral 𝕜 (region P ρ), ∀ w, (g' i *ᵥ jetOf _ y f) w ∈ 𝕜.int) ∧ ∀ w, jetOf _ y (F i w) = (g i · w) := by
  let Y i : Submodule 𝕜.int (Jet P (t * σ.N i) → Cl) := LinearMap.range
    { toFun (f : Integral 𝕜 (region P ρ)) := jetOf _ y f
      map_add' f g := jetOf_add f.2.1 g.2.1
      map_smul' (c : 𝕜.int) f := jetOf_const_mul c.1 f.2.1 : _ →ₗ[𝕜.int] _ }
  have b (i) : ∀ v ∈ Y i, ∀ u, ‖v u‖ ≤ ℓ ^ ((ρ + 1) * t * σ.N i) := by
    rintro _ ⟨f, rfl⟩ u; simpa [mul_assoc] using norm_jetOf_le (B := 1) f.2.1 f.2.2 m u
  have e (c : ℕ) (i) : Real.exp (c * Real.log ℓ * σ.N i) = ℓ ^ (c * σ.N i) := by
    rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (mod_cast ell_pos)]
  have s (i x) : (ℓ : Cl) ^ ((ρ + 1) * t * σ.N i) • Pi.single x 1 ∈ Y i :=
    let ⟨f, k, e⟩ := exists_jetOf_eq_single m h (j := (ρ + 1) * t * σ.N i) (by rw [mul_assoc]; gcongr; simp) x
    ⟨⟨f, k⟩, e⟩
  obtain ⟨g, g', og, og', k⟩ := IsOrdLat.exists_basis (Y := Y) ⟨⟨_, .of_forall fun i v m u => (b i v m u).trans (e ..).ge⟩,
    .of_forall (by rintro i _ ⟨f, rfl⟩ u; exact f.2.1.coeff_mem h _)⟩ ⟨-(((ρ + 1) * t : ℕ) * Real.log ℓ), .of_forall fun i v m l => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun x _ => ?_
      convert (Y i).smul_mem (⟨v x / ℓ ^ ((ρ + 1) * t * σ.N i), div_mem (m x) (pow_mem (natCast_mem ..) _), ?_⟩ : 𝕜.int) (s i x) using 1
      · simp [← Pi.single_smul, Subring.smul_def, ell_ne_zero]
      · change ‖(_ : Cl)‖ ≤ 1
        grw [norm_div, l, neg_mul, Real.exp_neg, e]; simp [ell_ne_zero]⟩
  have int : ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, ∀ w, (g' i *ᵥ v) w ∈ 𝕜.int := k.mono fun i k v m w => by
    rw [← k.1] at m
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; change (g' i * g i) w x ∈ _; rw [mul_eq_one_comm.1 k.2, one_apply]; split <;> simp
    | zero => simp
    | add _ _ _ _ a b => rw [mulVec_add]; exact add_mem a b
    | smul c _ _ a => rw [mulVec_smul]; exact mul_mem c.2 a
  obtain ⟨F, f⟩ := skolem.1 (k.mono fun i k => Classical.skolem.1 fun w => show (g i · w) ∈ Y i from k.1 ▸ Submodule.subset_span ⟨w, rfl⟩)
  refine ⟨g, g', F, ⟨⟨og.bounded, _, og.coef⟩, f.mono fun i f u w => b i _ ⟨_, f w⟩ u⟩, ⟨⟨og'.bounded, _, og'.coef⟩, int.mono fun i k w x => ?_⟩, ?_⟩
  · have : ‖(_ : Cl)‖ ≤ 1 := (k _ (s i x) w).2
    rw [← inv_mul_le_one₀ (pow_pos (mod_cast ell_pos) _)]; simpa [mulVec_smul] using this
  · filter_upwards [k, int, f] with i k int f using ⟨mul_eq_one_comm.1 k.2, fun f m => int _ ⟨⟨f, m⟩, rfl⟩, f⟩

theorem norm_scale_le {f} {B : ℝ} (h : IsFn 𝕜 f) (l : ∀ y ∈ region P ρ, ‖f y‖ ≤ B) (m : z ∈ region P ρ) (x) :
    ‖(scale (ρ + 1) Jet.exp *ᵥ jetOf n z f) x‖ ≤ B := by
  have p := (norm_nonneg _).trans (l z m)
  rw [scale, mulVec_diagonal, norm_mul, norm_pow, norm_ell, inv_pow, inv_mul_le_iff₀' (pow_pos (mod_cast ell_pos) _)]
  exact (norm_coeff_le h l m x.exp).trans (by gcongr; exacts [one_le_ell_real, by simp])

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem Short.conj {V W : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [HasChart V] [HasChart W]
    {b : Pencil P K} {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ν : ∀ i, (P → Cl) → Matrix (W i) (W i) Cl} {u : ∀ i, Matrix (W i) (V i) Cl}
    {v : ∀ i, Matrix (V i) (W i) Cl} {a a' : ∀ i, Matrix (V i) (V i) Cl} {g g' : ∀ i, Matrix (W i) (W i) Cl}
    (h : Short b ρ t δ fun i f => a' i * μ i f * a i) (n : b.IsIntegral ρ) (p : 0 ≤ δ) (pC : 0 ≤ C) (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i))
    (du : Denom 0 u) (dv : Denom 0 v) (da : Denom (c * t) a) (da' : Denom (c * t) a') (dg : Denom (c * t) g) (dg' : Denom (c * t) g') (k : Acts ν)
    (s : SmallOn ρ 0 fun i f => g' i * ν i f * g i)
    (e : ∀ᶠ i in σ.𝒰, a i * a' i = 1 ∧ g' i * g i = 1 ∧ u i * v i = 1 ∧ ∀ 𝕜 f, IsFn 𝕜 f → ν i f * u i = u i * μ i f) :
    Short b ρ t (C * (2 * (2 * c : ℕ) + 1) * δ) fun i f => g' i * ν i f * g i := by
  refine h.quotient n p pC l (((dg'.mul du).mul da).mono (by linarith)) (((da'.mul dv).mul dg).mono (by linarith)) ((k.mul_left dg'.1).mul_right dg.1) s
    (e.mono fun i ⟨ea, eg, eu, e⟩ => ⟨?_, fun 𝕜 f h => ?_⟩)
  all_goals simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (a i) (a' i), ea, Matrix.mul_one]
  · rw [Matrix.mul_assoc _ (u i), eu, Matrix.mul_one, eg]
  · rw [Matrix.mul_assoc _ (g i), mul_eq_one_comm.1 eg, Matrix.mul_one, Matrix.mul_assoc _ _ (u i), e 𝕜 f h, ← Matrix.mul_assoc]

theorem exists_short_jets (my : y ∈ region P ρ) : ∃ s > 0, ∃ C > 0, ∀ b : Pencil P K, b.IsIntegral (ρ + 1) → ∀ t > 0, ∀ δ ≥ 0,
    (Short b (ρ + 1) t δ fun i => scaled (ρ + 1) (Box.exp (k := s * t * σ.N i)) y) →
      ∀ z ∈ region P ρ, Short b (ρ + 1) t (C * δ) fun i => scaled (ρ + 1) (Jet.exp (n := t * σ.N i)) z := by
  obtain ⟨D, circles⟩ := small_of_taylor my
  obtain ⟨c, ec⟩ : ∃ c, c = 2 * ρ + 3 := ⟨_, rfl⟩
  obtain ⟨s, ps, ls⟩ : ∃ s > 0, D * (c + 1) ≤ s := ⟨_, Nat.succ_pos _, Nat.le_succ _⟩
  set m := card (Var P)
  refine ⟨s, ps, 2 * (s ^ m * m.factorial * (2 * c + 1)) * (m.factorial * (2 * (2 * ((ρ + 2) * (m + 1) * s) : ℕ) + 1)), by positivity,
    fun b n t pt δ p h z mz => ?_⟩
  have := NeZero.of_pos ps; have := NeZero.of_pos pt
  obtain ⟨𝕜, hy, hz⟩ := ((Coef.eventually_has y).and (Coef.eventually_has z)).exists
  have sub := region_mono (P := P) ρ.le_succ
  have bot {f} (h : f ∈ Integral ⊥ (region P (ρ + 1))) : f ∈ Integral 𝕜 (region P (ρ + 1)) := ⟨h.1.mono bot_le, h.2⟩
  obtain ⟨g, g', F, dg, dg', k⟩ := exists_basis σ (sub my) hy (s * t)
  have o := isFn_one (𝕜 := ⊥) (P := P)
  have w {n} (e : Jet P n) (x) (l : x ≤ e.exp) := Box.mem_range fun j => ((l j).trans (Finsupp.le_degree ..)).trans_lt e.2
  have h := Short.conj (C := m.factorial) (c := (ρ + 2) * (m + 1) * s) (ν := fun i => jetMul (s * t * σ.N i) y) h n p (by positivity)
    (.of_forall fun i => by rw [Box.card_eq]; exact_mod_cast le_card_jet (by have := σ.N_pos i; positivity))
    (u := fun _ => mulMat Jet.exp Box.exp y fun _ => 1) (v := fun _ => mulMat Box.exp Jet.exp y fun _ => 1) (.of_int fun _ => mulMat_one_mem)
    (.of_int fun _ => mulMat_one_mem) ((denom_invScalingMatrix (t := (m + 1) * (s * t)) _ fun i u => by grw [u.degree_le, mul_assoc (m + 1), ← m.le_add_right]).mono (by linarith))
    ((denom_scale ..).mono zero_le) (dg.mono (by grw [← Nat.le_add_left 1 m]; linarith)) (dg'.mono (by grw [← Nat.le_add_left 1 m]; linarith)) (.jetMul y)
    ((((Acts.jetMul y).mul_left dg'.1).mul_right dg.1).smallOn (k.mono fun i k f m u v => by
      have := (k.2.1 (fun y => f y * (F i v).1 y) (mul_mem (bot m) (F i v).2) u).2
      rw [← jetMul_mulVec m.1 (F i v).2.1, k.2.2, mulVec_mulVec] at this
      rwa [neg_zero, zero_mul, Real.rpow_zero]))
    (k.mono fun i k => ⟨by simp, k.1, by simp [mulMat_mul Box.exp_injective w o o, mulMat_one Jet.exp_injective], fun _ f h => by
      rw [jetMul_eq_exp h, mulMat_mul Box.exp_injective w o h, mulMat_mul Jet.exp_injective Jet.lower h o]; simp⟩)
  let J i f := scale (ρ + 1) Jet.exp *ᵥ jetOf (t * σ.N i) z f
  let u i : Matrix _ _ Cl := .of fun x w => J i (F i w) x
  have key : ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral 𝕜 (region P (ρ + 1)), ∀ x, ‖(J i f - u i *ᵥ g' i *ᵥ jetOf _ y f) x‖ ≤ (ℓ : ℝ)⁻¹ ^ ((c + 1) * t * σ.N i) :=
    k.mono fun i k f m x => by
      set e := g' i *ᵥ jetOf _ y f
      have a (w) : (fun y => e w * (F i w).1 y) ∈ Integral 𝕜 (region P (ρ + 1)) := Subalgebra.smul_mem _ (F i w).2 ⟨_, k.2.1 f m w⟩
      have a' : (fun y => ∑ w, e w * (F i w).1 y) ∈ Integral 𝕜 (region P (ρ + 1)) := by simpa only [Finset.sum_fn] using sum_mem fun w _ => a w
      have j (n z) : (jetOf n z fun y => f y - ∑ w, e w * (F i w).1 y) = jetOf n z f - (of fun x w => jetOf n z (F i w) x) *ᵥ e := by
        rw [jetOf_sub m.1 a'.1, jetOf_sum fun w _ => (a w).1]; ext; simp [jetOf_const_mul _ (F i _).2.1, mulVec, dotProduct, mul_comm (jetOf ..)]
      have l : D * ((c + 1) * t * σ.N i) ≤ s * t * σ.N i := by grw [← ls]; linarith
      convert norm_scale_le (m.1.sub a'.1) (B := (ℓ : ℝ)⁻¹ ^ ((c + 1) * t * σ.N i)) (circles 𝕜 _ _ (sub_mem m a') fun d h => ?_) mz x using 3
      · rw [j, mulVec_sub, mulVec_mulVec e]; rfl
      · have := j (s * t * σ.N i) y
        rw [show (of fun x w => jetOf _ y (F i w) x) = g i by ext; simp [k.2.2], mulVec_mulVec, mul_eq_one_comm.1 k.1, one_mulVec, sub_self] at this
        exact (nnnorm_eq_zero.2 (congrFun this ⟨d, h.trans_le l⟩)).trans_le zero_le
  have ex (i) (x : Jet P (t * σ.N i)) : ∃ f ∈ Integral 𝕜 (region P (ρ + 1)), J i f = (ℓ : Cl) ^ (c * t * σ.N i) • Pi.single x 1 := by
    have l : (ρ + 1) * (t * σ.N i) + (ρ + 1 + 1) * x.exp.degree ≤ c * t * σ.N i := by grw [show x.exp.degree ≤ _ from x.2.le, ec]; linarith
    obtain ⟨f, m, e⟩ := exists_jetOf_eq_single (sub mz) hz (Nat.le_sub_of_add_le l) x
    refine ⟨f, m, ?_⟩
    simp only [J, e, scale, ← Pi.single_smul, diagonal_mulVec_single, smul_eq_mul, mul_one, ← pow_add]; congr; omega
  choose G mG eG using ex
  let v i : Matrix _ _ Cl := .of fun w x => (g' i *ᵥ jetOf _ y (G i x)) w
  have du : Denom 0 u := .of_mem 𝕜 (.of_forall fun i x w => ⟨by
    simp only [u, J, of_apply, scale, mulVec_diagonal]; exact mul_mem (pow_mem (natCast_mem ..) _) ((F i w).2.1.coeff_mem hz _),
    by rw [zero_mul]; exact norm_scale_le (B := 1) (F i w).2.1 (fun y m => (F i w).2.2 y (sub m)) mz x⟩)
  have dv : Denom (c * t) fun i => ((ℓ : Cl) ^ (c * t * σ.N i))⁻¹ • v i := .of_mem 𝕜 (k.mono fun i k w x =>
    have l := k.2.1 _ (mG i x) w
    ⟨mul_mem (inv_mem (pow_mem (natCast_mem ..) _)) l.1, by grw [Matrix.smul_apply, norm_smul, show ‖v i w x‖ ≤ 1 from l.2]; simp⟩)
  have a := acts_scaled (d := fun i => Jet.exp (n := t * σ.N i)) (ρ + 1) z fun _ u => u.2.le
  have r (c i) : (ℓ : ℝ)⁻¹ ^ (c * σ.N i) = (ℓ : ℝ) ^ (-c * σ.N i : ℝ) := by rw [neg_mul, Real.rpow_neg (by simp), inv_pow]; norm_cast
  convert h.near_quotient (C := s ^ m * m.factorial) n (by positivity) (by positivity) (.of_forall fun i => ?_) (du.mono zero_le) dv a
    (smallOn_scaled _ (sub mz)) pt (key.mono fun i k x x' => ?_) (((a.mul_right du.1).sub (h.acts.mul_left du.1)).smallOn ?_) using 1
  · ring
  · norm_cast; grw [card_jet_le, mul_assoc, mul_pow, le_card_jet (mul_pos pt (σ.N_pos i)), mul_assoc]
  · have k : ‖_ - (u i * v i) x x'‖ ≤ _ := k _ (mG i x') x
    have z : (ℓ : Cl) ^ (c * t * σ.N i) ≠ 0 := by simp [ell_ne_zero]
    rw [← r, ← mul_le_mul_iff_right₀ (norm_pos_iff.2 z), ← norm_mul, Matrix.mul_smul]
    simpa [eG, mul_sub, z, add_mul, pow_add, one_apply, Pi.single_apply, norm_sub_rev] using k
  · filter_upwards [key, k] with i key k f m x w
    convert key (fun y => f y * (F i w).1 y) (mul_mem (bot m) (F i w).2) x using 1
    · simp only [J, ← jetMul_mulVec m.1 (F i w).2.1, k.2.2, mulVec_mulVec]
      change ‖(scaled _ _ _ _ *ᵥ _ *ᵥ _) x - _‖ = _
      rw [mulVec_mulVec, scaled, Matrix.mul_assoc _ (invScalingMatrix _ _), unscale_mul, Matrix.mul_one, ← jetMul_eq_exp m.1, ← Matrix.mul_assoc (u i)]; rfl
    · rw [r]; congr; push_cast; ring

end SteinbergRankThree.Thick
