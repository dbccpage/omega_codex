import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LineBundleDegrees
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Flatness

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {K : Type} [Field K] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {Λ'' : Submodule ℤ U}
  {X : Scheme A Λ p K} {Y : Scheme B Λ' p K} {Z : Scheme C Λ'' p K} {H G : Matrix ι ι ℂ} {H' : Matrix κ κ ℂ}

theorem exists_det_ne [Infinite K] {E T I : Type*} [AddCommGroup E] [Module K E] [Fintype I] [DecidableEq I] (f : T → E →ₗ[K] Matrix I I K)
    (h : ∀ b, ∃ e, (f b e).det ≠ 0) (s : Finset T) : ∃ e, ∀ b ∈ s, (f b e).det ≠ 0 := by
  classical
  choose e h using h
  let P (b) : MvPolynomial T K := (Matrix.of fun i j => ∑ c ∈ s, MvPolynomial.X c * .C (f b (e c) i j)).det
  have v (b x) : (P b).eval x = (f b (∑ c ∈ s, x c • e c)).det := by rw [RingHom.map_det]; congr 1; ext; simp [Matrix.sum_apply]
  have : ∏ b ∈ s, P b ≠ 0 := Finset.prod_ne_zero_iff.2 fun b m z => h b (by simpa [z, m] using (v b fun c => if c = b then 1 else 0).symm)
  obtain ⟨x, z⟩ := not_forall.1 (mt MvPolynomial.funext this)
  rw [map_zero, map_prod] at z
  exact ⟨_, fun b m => v b x ▸ Finset.prod_ne_zero_iff.1 z b m⟩

namespace Scheme
variable (X)

theorem finite_Θ (h : A.Ample Λ H) : FiniteDimensional K (X.Θ H) := let ⟨_, b, _⟩ := X.exists_basis h; .of_basis b

theorem finrank_Θ (h : A.Ample Λ H) : finrank K (X.Θ H) = A.vol Λ H := by
  obtain ⟨_, b, _, e, -⟩ := X.exists_basis h; simpa [finrank_eq_card_basis b]

theorem exists_jet (h : A.Ample Λ H) (a) (ν : ℕ) (g) : ∃ f ∈ X.Θ ((ν + 1) • H), f a - g ∈ deep ι K ν := by
  classical
  induction ν generalizing g with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ ν ih =>
    obtain ⟨u, n, i⟩ := X.exists_unit (h.nsmul (ν + 1).succ_pos) {a}
    have i := ((i a (by simp)).map constantCoeff).ne_zero
    choose x m c j using X.exists_coords h a
    have j : jacobian (Germ.mk (x · a) c) = 1 := Matrix.ext j
    obtain ⟨w, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Germ.ideal_of_isUnit (j ▸ isUnit_one)).ge
      (show g - (constantCoeff g / constantCoeff (u a)) • u a ∈ _ by simp [i]))
    choose f l d using fun k => ih (w k)
    refine ⟨(constantCoeff g / constantCoeff (u a)) • u + ∑ k, f k * x k,
      add_mem (Submodule.smul_mem _ _ n) (sum_mem fun k _ => succ_nsmul H (ν + 1) ▸ X.mul_mem (h.nsmul ν.succ_pos) h (l k) (m k)), ?_⟩
    convert sum_mem (t := .univ) fun k _ => mul_mem_deep (d k) (mem_deep_one.2 (c k))
    simp only [Germ.coe_mk] at e
    simp [sub_mul, e]; abel

theorem exists_jets (h : A.Ample Λ H) (ν r : ℕ) : ∃ k > 0, ∀ s : Finset (tame Λ p), s.card ≤ r → ∀ g : tame Λ p → MvPowerSeries ι K,
    ∃ f ∈ X.Θ (k • H), ∀ a ∈ s, f a - g a ∈ deep ι K ν := by
  classical
  have sep (a) (s : Finset (tame Λ p)) (c : s.card ≤ r) : ∃ w ∈ X.Θ H ^ r, IsUnit (w a) ∧ ∀ b ∈ s, b ≠ a → constantCoeff (w b) = 0 := by
    obtain ⟨u, n, i⟩ := X.exists_unit h {a}
    have i := i a (by simp)
    induction r generalizing s with
    | zero => exact ⟨1, Submodule.one_le.1 (pow_zero _).ge, by simp_all⟩
    | succ r ih =>
      obtain ⟨b, m, z⟩ | z := em (∃ b ∈ s, b ≠ a)
      · obtain ⟨w, l, i, v⟩ := ih (s.erase b) (by simpa [m])
        obtain ⟨f, k, e, j⟩ := X.separates h b a z
        exact ⟨w * f, pow_succ (X.Θ H) r ▸ Submodule.mul_mem_mul l k, i.mul j, fun c m z => by by_cases q : c = b <;> simp [q, e, v, m, z]⟩
      · exact ⟨_, Submodule.pow_mem_pow _ n _, i.pow _, fun b m y => (z ⟨b, m, y⟩).elim⟩
  refine ⟨ν + 1 + r * ν, by positivity, fun s c g => ?_⟩
  choose w m i z using fun a => sep a s c
  choose v e using fun a => ((i a).pow ν).dvd (a := g a)
  choose f l d using fun a => X.exists_jet h a ν (v a)
  refine ⟨∑ a ∈ s, f a * w a ^ ν, sum_mem fun a _ => ?_, fun a k => ?_⟩
  · have := Submodule.mul_mem_mul (l a) (Submodule.pow_mem_pow _ (m a) ν)
    rw [← pow_mul] at this
    obtain e | z := (r * ν).eq_zero_or_pos
    · simpa only [e, pow_zero, mul_one] using this
    · rw [add_nsmul]; exact X.mul_le (h.nsmul ν.succ_pos) (h.nsmul z) (mul_le_mul' le_rfl (X.pow_le h z) this)
  · rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ k, add_sub_right_comm, e, mul_comm _ (v a)]
    exact add_mem (sub_mul (f a a) .. ▸ Ideal.mul_mem_right _ _ (d a)) (sum_mem fun b m => Ideal.mul_mem_left _ _ <| by
      simpa using pow_mem_deep (mem_deep_one.2 (z b a k (Finset.ne_of_mem_erase m).symm)) ν)

theorem exists_le_pow {R : Type} [CommRing R] (X : Scheme A Λ p R) (h : A.Ample Λ H) : ∃ c > 0, ∀ k : ℕ, X.Θ ((c + k) • H) ≤ X.Θ (c • H) * X.Θ H ^ k := by
  obtain ⟨c, l⟩ := X.le_mul (r := 1) (fun _ => H) fun _ => h
  refine ⟨c + 1, c.succ_pos, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have := l (fun _ => c + 1 + k) 0 (by omega)
    rw [Fin.sum_univ_one] at this
    rw [← add_assoc, succ_nsmul, pow_succ, ← mul_assoc]; exact this.trans (mul_le_mul' ih le_rfl)

variable {X}

namespace Hom

theorem exists_below {R : Type} [CommRing R] {X : Scheme A Λ p R} {Y : Scheme B Λ' p R} (φ : X.Hom Y) (h : A.Ample Λ H) (a : B.Ample Λ' H')
    (l : ∀ d : X.State, d (φ.sys H') ≤ d (X.Θ H)) {S} (r : X.Regular S) {j : ℕ} (z : 0 < j) :
    ∃ k > 0, Below (S * φ.sys ((k * j) • H')) (X.Θ ((k * (j + 1)) • H)) := by
  obtain ⟨k, w, b⟩ := le_of_states (φ.regular_sys a) (X.regular h) l H h (2 * j)
  obtain ⟨c, x, e⟩ := Y.exists_le_pow a
  obtain ⟨t, f, y⟩ := (((r.mul (φ.regular_sys (a.nsmul x))).eventually (h.nsmul w)).and (eventually_gt_atTop 0)).exists
  rw [← pow_mul, ← pow_mul] at b
  have q : 0 < 2 * j * k := by positivity
  have g := (h.nsmul q).add (h.nsmul w)
  have b := ((b.trans (.of_le ((mul_le_mul' (X.pow_le h q) le_rfl).trans (X.mul_le (h.nsmul q) (h.nsmul w))))).pow t).trans (.of_le (X.pow_le g y))
  refine ⟨2 * k * t, by positivity, ?_⟩
  rw [show (2 * k * t * (j + 1)) • H = t • k • H + t • ((2 * j * k) • H + k • H) by module]
  refine .trans ?_ ((f.mul b).trans (.of_le (X.mul_le ((h.nsmul w).nsmul y) (g.nsmul y))))
  rw [mul_assoc S, ← pow_mul, ← pullSys_pow, ← pullSys_mul]
  exact .mul (.refl _) (.pull ((Y.below_of_sub (a.nsmul (by positivity)) (by convert a.nsmul x using 1; module)).trans (.of_le (e _))) _ _)

theorem degree [Infinite K] [A.HasCM] [Λ.IsLattice ℚ] (φ : X.Hom Y) (c : Fintype.card κ = Fintype.card ι) (f : φ.germ.IsFinite) (s : Surjective φ.addr)
    [Finite φ.addr.ker] : φ.Degree (Nat.card φ.addr.ker * φ.germ.length) := by
  classical
  obtain ⟨H, h⟩ := A.exists_ample Λ
  obtain ⟨ν, l⟩ := id f
  obtain ⟨k, z, j⟩ := X.exists_jets h ν (Nat.card φ.addr.ker)
  obtain ⟨m, bm⟩ := f.exists_basis c
  refine ⟨mul_pos Nat.card_pos f.length_pos, _, h.nsmul z, ?_⟩
  generalize hr : Nat.card φ.addr.ker * φ.germ.length = r
  suffices ∀ b, ∃ L : (Fin r → X.Θ (k • H)) →ₗ[K] Matrix (Fin r) (Fin r) K, (∃ e, (L e).det ≠ 0) ∧ ∀ e, (L e).det ≠ 0 → φ.IsBasis (fun i => e i) b by
    choose L x y using this
    exact fun s => let ⟨e, d⟩ := exists_det_ne L x s; ⟨_, fun i => (e i).2, fun b m => y b e (d b m)⟩
  intro b
  have q : {a // φ.addr a = b} ≃ φ.addr.ker := φ.addr.fiberEquivKerOfSurjective s b
  have : Fintype {a // φ.addr a = b} := @Fintype.ofFinite _ (.of_equiv _ q.symm)
  have t : {a // φ.addr a = b} × Fin φ.germ.length ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_prod, Nat.card_congr q, Nat.card_fin, hr])
  let ε (i) (a : tame Λ p) := if (t.symm i).1.1 = a then m (t.symm i).2 else 0
  let Φ : (Fin r → MvPowerSeries κ K) ≃ₗ[K] {a // φ.addr a = b} → MvPowerSeries ι K :=
    .ofBijective (σ₁₂ := .id K) ⟨⟨fun (c : Fin r → MvPowerSeries κ K) (a : {a // φ.addr a = b}) => ∑ i, ε i a * φ.germ.pull (c i), fun _ _ => by ext1; simp [mul_add, Finset.sum_add_distrib]⟩,
      fun _ _ => by ext1; simp [Finset.smul_sum]⟩ <| by
    convert (Bijective.piMap fun _ : {a // φ.addr a = b} => bm).comp ((Equiv.curry ..).bijective.comp t.bijective.comp_right)
    funext c a
    simp [← t.sum_comp, Fintype.sum_prod_type, ε, ← Subtype.ext_iff]
  have v (c a) : Φ c a = ∑ i, ε i a * φ.germ.pull (c i) := rfl
  clear_value Φ
  have lin {I : Type} [Fintype I] (c : I → MvPowerSeries κ K) (x : I → _) :
      Φ (fun l => ∑ i, c i * Φ.symm (x i) l) = fun a => ∑ i, x i a * φ.germ.pull (c i) := by
    ext1 a
    simp only [v, map_sum, Finset.mul_sum]
    refine Finset.sum_comm.trans (Fintype.sum_congr _ _ fun i => ?_)
    conv_rhs => rw [← Φ.apply_symm_apply (x i), v, Finset.sum_mul]
    simp only [mul_comm (c i), map_mul, mul_assoc]
  let N : X.Θ (k • H) →ₗ[K] _ := Φ.symm.toLinearMap ∘ₗ LinearMap.funLeft K _ Subtype.val ∘ₗ Submodule.subtype _
  refine ⟨⟨⟨fun e => .of fun i l => constantCoeff (N (e i) l), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, ?_, fun e d => ?_⟩
  · choose e n d using fun i => j (Finset.univ.map (.subtype (φ.addr · = b))) (by rw [← Nat.card_congr q]; simp) (ε i)
    refine ⟨fun i => ⟨_, n i⟩, (congrArg Matrix.det (Matrix.ext fun i i' => ?_)).trans_ne (Matrix.det_one.trans_ne one_ne_zero)⟩
    choose w g using fun a : {a // φ.addr a = b} => Ideal.mem_span_range_iff_exists_fun.1 (l (d i a (by simp [a.2])))
    have : N ⟨_, n i⟩ = Pi.single i 1 + fun l => ∑ k, .X k * Φ.symm (w · k) l := Φ.symm_apply_eq.2 <| by
      rw [map_add, lin]; ext1 a; simp [g, v, Pi.single_apply]
    simp [this, Pi.single_apply, Matrix.one_apply, eq_comm]
  · have u : IsUnit (Matrix.of fun i => N (e i)) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_constantCoeff.2 (by rw [RingHom.map_det]; exact d.isUnit))
    unfold IsBasis
    convert Φ.bijective.comp ⟨Matrix.vecMul_injective_of_isUnit u, Matrix.vecMul_surjective_iff_isUnit.2 u⟩ using 1
    exact funext fun c => (lin c fun i a => (e i).1 a).symm

variable {φ : X.Hom Y} {r : ℕ}

def combine (φ : X.Hom Y) (e : Fin r → tame Λ p → MvPowerSeries ι K) (u : tame Λ p → MvPowerSeries ι K) (H') :
    (Fin r → Y.Θ H') →ₗ[K] tame Λ p → MvPowerSeries ι K where
  toFun c := ∑ i, u * (e i * φ.pull (c i))
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

theorem IsBasis.eq_zero {e : Fin r → _} {b} (h : φ.IsBasis e b) {c : Fin r → MvPowerSeries κ K}
    (z : ∀ a, φ.addr a = b → ∑ i, e i a * φ.germ.pull (c i) = 0) : c = 0 := h.1 (funext fun a => by simpa using z a a.2)

theorem IsBasis.finrank_combine {e : Fin r → _} {b} (h : φ.IsBasis e b) (a : B.Ample Λ' H') {u} (z : ∀ a, u a ≠ 0) :
    finrank K (φ.combine e u H').range = r * B.vol Λ' H' := by
  have := Y.finite_Θ a
  rw [LinearMap.finrank_range_of_inj, finrank_pi_fintype, ← Y.finrank_Θ a]
  · simp
  refine (injective_iff_map_eq_zero _).2 fun c k => funext fun i => Subtype.ext (Y.eq_zero_of_jet a (c i).2 (congrFun (h.eq_zero (c := fun i => (c i).1 b) ?_) i))
  rintro x rfl
  simpa [combine, ← Finset.mul_sum, z] using congrFun k x

theorem Degree.mul_vol_le (d : φ.Degree r) (c : Fintype.card κ = Fintype.card ι) (h : A.Ample Λ H) (a : B.Ample Λ' H')
    (l : ∀ d : X.State, d (φ.sys H') ≤ d (X.Θ H)) : r * B.vol Λ' H' ≤ A.vol Λ H := by
  obtain ⟨-, G, g, d⟩ := d
  obtain ⟨e, m, b⟩ := d {0}
  refine le_of_tendsto (x := atTop) (by simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow (Fintype.card ι)).mul_const (r * B.vol Λ' H'))
    ((eventually_gt_atTop 0).mono fun j z => ?_) (f := fun j : ℕ => (j / (j + 1) : ℝ) ^ Fintype.card ι * (r * B.vol Λ' H'))
  obtain ⟨k, w, l⟩ := φ.exists_below h a l (X.regular g) z
  have a' := a.nsmul (mul_pos w z)
  have h' := h.nsmul (mul_pos w j.succ_pos)
  obtain ⟨u, i, l⟩ := l {0}
  obtain ⟨f, n, v⟩ := Below.one_iff.1 ((X.regular g).mul (φ.regular_sys a')).1 {0}
  have := X.finite_Θ h'
  have := Nat.mono_cast (α := ℝ) <| Submodule.finrank_mono (s := (φ.combine e u ((k * j) • H')).range) (t := X.Θ ((k * j.succ) • H)) <| by
    rintro _ ⟨c, rfl⟩; exact sum_mem (t := .univ) fun i _ => l (e i * φ.pull (c i)) (Submodule.mul_mem_mul (m i) ⟨_, (c i).2, rfl⟩)
  rw [(b 0 (by simp)).finrank_combine a' fun x z => ((i 0 (by simp)).mul (v 0 (by simp))).ne_zero
    (congrFun (X.eq_zero_of_jet h' (l f n) (a := x) (by simp [z])) 0), X.finrank_Θ h', Torus.vol_nsmul, Torus.vol_nsmul, c] at this
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  push_cast [mul_pow] at this
  exact le_of_mul_le_mul_left (a := (k : ℝ) ^ Fintype.card ι) (by linarith) (by positivity)

theorem Pulls.isFinite (l : φ.Pulls H' H) (h : A.Ample Λ H) : φ.germ.IsFinite := by
  classical
  obtain ⟨_, ⟨u, rfl⟩, -, G, g, -, e⟩ := l
  choose x m c j using X.exists_coords h 0
  have j : jacobian (Germ.mk (x · 0) c) = 1 := Matrix.ext j
  let q := (Ideal.Quotient.mkₐ K φ.germ.ideal).comp (Pi.evalAlgHom K (fun _ : tame Λ p => MvPowerSeries ι K) 0)
  have := X.finite_Θ g
  obtain ⟨w, n, i⟩ := X.exists_unit g {0}
  have o : (φ.sys H').map q.toLinearMap ≤ 1 := by
    rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩
    exact Submodule.mem_one.2 ⟨constantCoeff (f 0), .symm (Ideal.Quotient.eq.2 <| by
      simpa [MvPowerSeries.algebraMap_apply] using Germ.pull_mem_ideal (ψ := φ.germ) (f := f 0 - .C (constantCoeff (f 0))) (by simp))⟩
  have nil (k) : ∀ᶠ ν in atTop, x k 0 ^ ν ∈ φ.germ.ideal := by
    have st (ν : ℕ) : q ((u⁻¹.1 * x k) ^ ν * w) ∈ (X.Θ G).map q.toLinearMap := by
      induction ν with
      | zero => exact ⟨w, n, by simp⟩
      | succ ν ih =>
        obtain ⟨f, a, b⟩ := ih
        have := X.mul_mem h g (m k) a
        rw [← e, ← Submodule.span_singleton_mul, mul_assoc, Submodule.mem_span_singleton_mul] at this
        obtain ⟨y, a, t⟩ := this
        rw [pow_succ', mul_assoc, map_mul q _ (_ * w), ← b, AlgHom.toLinearMap_apply, ← map_mul, mul_assoc, ← t, u.inv_mul_cancel_left]
        exact mul_le_of_le_one_left' o (Submodule.map_mul _ _ q ▸ Submodule.mem_map_of_mem a)
    obtain ⟨P, a, z⟩ : ∃ P : Polynomial K, q (P.aeval (u⁻¹.1 * x k) * w) = 0 ∧ P ≠ 0 := by
      by_contra! z
      refine Polynomial.not_finite (.of_injective (LinearMap.codRestrict ((X.Θ G).map q.toLinearMap)
        (q.toLinearMap ∘ₗ .mulRight K w ∘ₗ (Polynomial.aeval (u⁻¹.1 * x k)).toLinearMap) fun P => ?_)
        ((injective_iff_map_eq_zero _).2 fun P h => z P (congrArg Subtype.val h)))
      induction P using Polynomial.induction_on' with
      | add _ _ a b => rw [map_add]; exact add_mem a b
      | monomial ν c => rw [← Polynomial.smul_X_eq_monomial, map_smul]; exact Submodule.smul_mem _ _ (by simpa using st ν)
    obtain ⟨Q, f, d⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd z 0
    rw [f] at a
    have a := Ideal.Quotient.eq_zero_iff_mem.1 a
    have v : IsUnit (Q.aeval (u⁻¹.1 * x k) 0) := isUnit_iff_constantCoeff.2 <| by
      rw [← Q.X_mul_divX_add]; simpa [c, Polynomial.X_dvd_iff, MvPowerSeries.algebraMap_apply, -Polynomial.X_mul_divX_add] using d
    refine (eventually_ge_atTop (P.rootMultiplicity 0)).mono fun _ => Ideal.pow_mem_of_pow_mem _ ?_
    rw [← Ideal.unit_mul_mem_iff_mem _ ((u⁻¹.isUnit.apply 0).pow (P.rootMultiplicity 0)), ← Ideal.mul_unit_mem_iff_mem _ v,
      ← Ideal.mul_unit_mem_iff_mem _ (i 0 (by simp))]
    simpa [mul_pow] using a
  obtain ⟨ν, l, z⟩ := ((eventually_all.2 nil).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk z
  exact ((Germ.isFinite_pow ν).comp ⟨1, (Germ.ideal_of_isUnit (j ▸ isUnit_one)).ge⟩).imp fun _ h =>
    h.trans (Ideal.span_le.2 (Set.range_subset_iff.2 (by simpa)))

end Hom
end Scheme
end SteinbergForms.Abelian
