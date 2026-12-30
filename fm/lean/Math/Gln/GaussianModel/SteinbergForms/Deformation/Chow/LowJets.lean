import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.OperatorLatticeLengths
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Frames
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Mixtures

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Matrix MeasureTheory
open SteinbergRankThree (AdicField ordOp Ordinary Bop Spanned monomialAt)
open MvPowerSeries (coeff)
open scoped NNReal

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] (J : Jets K P) {β η t : ℝ} {i : σ} {𝕜 : Coef}
  {f f' : P → Cl} {φ : P → P} {y z : P} {R : ℕ} {s : J.Fun}

def trunc (β : ℝ) (i : σ) : Matrix (J.Idx i) (J.Idx i) Cl := diagonal fun u => if (J.deg i u).degree < β * σ.N i then 1 else 0

theorem isInt_trunc (β) : IsInt (trunc J β) := ⟨⊥, .of_forall fun _ => .diagonal fun _ => by split_ifs <;> simp⟩

@[fun_prop] theorem ordinary_trunc (β) : Ordinary (trunc J β) := (isInt_trunc J β).ordinary

theorem trunc_mulVec (x u) : (trunc J β i *ᵥ x) u = if (J.deg i u).degree < β * σ.N i then x u else 0 := by simp [trunc, mulVec_diagonal]

@[simp] theorem trunc_mul_trunc : trunc J β i * trunc J β i = trunc J β i := by simp +contextual [trunc]

def poly (z : P) (x : J.Idx i → Cl) : P → Cl := ∑ v, x v • monomialAt z (J.deg i v)

theorem isFn_monomial (h : 𝕜.Has z) (d) : IsFn 𝕜 (monomialAt z d) := Lam.Lists.isFn_monomial (isFn_point h) d

theorem eventually_isFn_poly (z) (x : J.Idx i → Cl) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 (poly J z x) := by
  filter_upwards [Coef.eventually_has z, eventually_all.2 fun v => Coef.eventually_mem (x v)] with 𝕜 a b
  rw [poly, Finset.sum_fn]; exact .sum fun v _ => (isFn_const (b v)).mul (isFn_monomial a _)

theorem jet_monomial (z v) : J.jet i z (monomialAt z (J.deg i v)) = Pi.single v 1 := by
  classical
  ext; simp [Jets.jet, MvPowerSeries.coeff_monomial, Pi.single_apply]

@[simp] theorem jet_poly (z) (x : J.Idx i → Cl) : J.jet i z (poly J z x) = x := by
  obtain ⟨𝕜, a, b⟩ := ((Coef.eventually_has z).and (eventually_isFn_poly J z x)).exists
  rw [J.jet_eq b]; ext; simp [poly, J.jetMap_eq (isFn_monomial a _), jet_monomial, Pi.single_apply]

theorem monomial_le_one (a : z ∈ region P 0) (b : y ∈ region P 0) (d) : ‖monomialAt z d y‖₊ ≤ 1 := by simpa using Dim.monomial_le a b d

theorem trunc_subst {g} (b : β ≤ 1) (h : IsFn 𝕜 f) (h' : IsFn 𝕜 f') (k : IsFn 𝕜 g) (p : IsFn 𝕜 φ)
    (e : trunc J β i *ᵥ J.jet i (φ y) f = trunc J β i *ᵥ J.jet i (φ y) f') :
    trunc J β i *ᵥ J.jet i y (fun z => g z * f (φ z)) = trunc J β i *ᵥ J.jet i y fun z => g z * f' (φ z) := by
  ext u; simp only [trunc_mulVec, Jets.jet, Lam.Lists.coeff_subst h k p, Lam.Lists.coeff_subst h' k p]
  refine ite_congr rfl (fun l => Finset.sum_congr rfl fun d _ => congrArg (· * _) ?_) fun _ => rfl
  have l : d.1.degree < β * σ.N i := l.trans_le' (mod_cast Nat.lt_succ_iff.1 d.2)
  obtain ⟨v, x⟩ := J.exists_deg i (mod_cast l.trans_le (mul_le_of_le_one_left (by positivity) b))
  simpa [trunc_mulVec, Jets.jet, x, l] using congrFun e v

theorem size_eq_pow (t : ℝ) (i : σ) : (size t i : ℝ) = ((ℓ : ℝ) ^ t) ^ σ.N i := by rw [coe_size, Real.rpow_mul_natCast (by positivity)]

variable {J} in
theorem norm_app_sub_le {A} {ι : Type} [Fintype ι] (b : J.Bdd (R + 1) t s) (a : IsOper A) {q} {p : ι → _} (z : ι → P) (o : Ordinary q) (k : ∀ j, Ordinary (p j))
    {r : ℝ} (n : 0 ≤ r) (h : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec ⊥ (region P R) fun _ => size t i, ‖q i *ᵥ J.jet i y (A i f) - ∑ j, p j i *ᵥ J.jet i (z j) f‖ ≤ r ^ σ.N i) :
    ‖ordOp K J.chart q * J.app A s y - ∑ j, ordOp K J.chart (p j) * s (z j)‖ ≤ r := by
  have := (Spanned.comp (b.lies_app (A := fun b => cond b A fun _ f => f) (Bool.rec .id a)) (fun j : Option ι => j.elim (true, y) (false, z ·))
    (.of_forall fun i _ => Set.mem_image_of_mem fun (v : Bool × P → J.Idx i → Cl) (j : Option ι) => v (j.elim (true, y) (false, z ·)))).norm_le (A := .univ) (q := (·.elim q fun j i => -p j i))
    (by rintro (_ | j) -; exacts [o, (k j).neg]) n <| h.mono fun i h => by
      rintro _ ⟨_, ⟨_, ⟨f, m, rfl⟩, rfl⟩, rfl⟩; simpa [neg_mulVec, sub_eq_add_neg] using h f m
  simpa [Jets.app_id, sub_eq_add_neg] using this

theorem ordinary_monomials {A} (a : IsOper A) (z y : P) : Ordinary (Dim.jetMat J (fun i v => A i (monomialAt z (J.deg i v))) y) := by
  obtain ⟨𝕜, h, l⟩ := ((Coef.eventually_has z).and a.eventually_linear).exists
  obtain ⟨S, m⟩ := exists_region z
  refine Dim.ordinary_jetMat (𝕜 := 𝕜) (J := J) (fun R => ?_) y
  obtain ⟨R', t, b⟩ := a.bound R
  refine ⟨t + ((S ⊔ R') * Fintype.card (Var P) : ℕ), (l.and b).mono fun i ⟨l, b⟩ v => ⟨(l 𝕜 le_rfl).isFn (isFn_monomial h _), ?_⟩⟩
  rw [size_add]; refine b 𝕜 _ _ ⟨isFn_monomial h _, fun x k => ?_⟩
  refine (Dim.monomial_le (region_mono le_sup_left m) (region_mono le_sup_right k) _).trans ((Finset.prod_le_pow_card _ _ _ fun j _ =>
    pow_le_pow_right' (one_le_pow₀ one_lt_ell.le) (J.deg_lt i v j).le).trans_eq ?_)
  simp only [size_natCast, Finset.card_univ]; ring

theorem exists_matrix {g} (b : β ≤ 1) (k : IsMult g) (p : IsFn ⊥ φ) (y : P) : ∃ q, Ordinary q ∧
    (∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → q i *ᵥ trunc J β i *ᵥ J.jet i (φ y) f = trunc J β i *ᵥ J.jet i y fun z => g i z * f (φ z)) ∧
      ∀ s, ordOp K J.chart (trunc J β) * J.app (fun i f z => g i z * f (φ z)) s y = ordOp K J.chart q * (ordOp K J.chart (trunc J β) * s (φ y)) := by
  have a := p.isOper.mul_left k
  have o := (ordinary_trunc J β).mul (ordinary_monomials J a (φ y) y)
  refine ⟨_, o, (and_iff_left_of_imp fun h s => ?_).2 ?_⟩
  · obtain ⟨t, l⟩ := s.exists_bdd 1
    have := norm_app_sub_le (y := y) l a (fun _ : Unit => φ y) (ordinary_trunc J β) (fun _ => o.mul (ordinary_trunc J β)) le_rfl <|
      h.mono fun i h f m => by rw [Fintype.sum_unique, ← mulVec_mulVec, h ⊥ f m.1]; simp
    rwa [norm_le_zero_iff, sub_eq_zero, Fintype.sum_unique, SteinbergRankThree.ordOp_mul _ o (ordinary_trunc J β), mul_assoc] at this
  obtain ⟨𝕜₀, l⟩ := a.linear
  filter_upwards [l] with i l 𝕜₁ f h
  obtain ⟨𝕜, c, d, e, x⟩ := ((eventually_ge_atTop 𝕜₀).and ((eventually_ge_atTop 𝕜₁).and ((Coef.eventually_has (φ y)).and
    (eventually_isFn_poly J (φ y) (trunc J β i *ᵥ J.jet i (φ y) f))))).exists
  have k : IsFn 𝕜 (g i) := by simpa using (l 𝕜 c).isFn isFn_one
  rw [trunc_subst J b (h.mono d) x k (p.mono bot_le) (by simp), ← mulVec_mulVec, Dim.jetMat_mulVec, Dim.jet_eq (J := J) ((l 𝕜 c).isFn x)]
  congr 2; ext z; simp only [poly, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]

variable {J} in
theorem exists_shift (b : J.Bdd 1 0 s) (m : z ∈ region P 0) (p : 0 < t) (d : ‖coord y - coord z‖ ≤ (ℓ : ℝ) ^ (-t)) (e : η ≤ 1) :
    ∃ q, IsInt q ∧ ‖ordOp K J.chart (trunc J β) * s y - ordOp K J.chart q * (ordOp K J.chart (trunc J η) * s z)‖ ≤ (ℓ : ℝ) ^ (-(t * (η - β))) := by
  let r : ℝ≥0 := ℓ ^ (-t)
  have r1 : r < 1 := NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_ell (by simpa)
  have r0 : 0 < r := NNReal.rpow_pos (one_pos.trans one_lt_ell)
  have sm {z : P} (m : z ∈ region P 0) : r * height z < 1 := by grw [mem_region_iff_height.1 m]; simpa
  replace d : y ∈ disc z r := pi_nnnorm_le_iff.1 (show ‖coord y - coord z‖₊ ≤ r from d)
  have v := disc_subset_region m (sm m) d
  obtain ⟨𝕜, h, h'⟩ := ((Coef.eventually_has z).and (Coef.eventually_has y)).exists
  have int : IsInt (Dim.jetMat J (fun i v => monomialAt z (J.deg i v)) y) := ⟨𝕜, .of_forall fun i u w => by
    rw [Dim.jetMat, of_apply, ← Dim.jet_eq (J := J) (isFn_monomial h _)]
    exact ⟨(isFn_monomial h _).coeff_mem h' _, Lam.Lists.coeff_le_of_zero v ⟨isFn_monomial h _, fun _ k => monomial_le_one m k _⟩ _⟩⟩
  have o := (isInt_trunc J β).mul int
  refine ⟨_, o, ?_⟩
  convert norm_app_sub_le (y := y) b .id (fun _ : Unit => z) (ordinary_trunc J β) (fun _ => o.ordinary.mul (ordinary_trunc J η))
    (r := ℓ ^ (-(t * (η - β)))) (by positivity) (.of_forall fun i f k => ?_) using 2
  · rw [Fintype.sum_unique, SteinbergRankThree.ordOp_mul _ o.ordinary (ordinary_trunc J η), mul_assoc, Jets.app_id]; rfl
  simp only [size_zero] at k
  obtain ⟨𝕜', x⟩ := (eventually_isFn_poly J z (trunc J η i *ᵥ J.jet i z f)).exists
  set g := poly J z (trunc J η i *ᵥ J.jet i z f)
  have a : IsFn 𝕜' (f - g) := (k.1.mono bot_le).sub x
  have sub (y) : J.jet i y (f - g) = J.jet i y f - J.jet i y g := by rw [J.jet_eq a, J.jet_eq x, J.jet_eq k.1, map_sub]
  have one : f - g ∈ Sec 𝕜' (region P 0) fun _ => 1 := sub_mem ⟨k.1.mono bot_le, k.2⟩ ⟨x, fun w l => by
    simp only [g, poly, Finset.sum_apply]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun u _ => ?_
    grw [Pi.smul_apply, nnnorm_smul, monomial_le_one m l, mul_one, trunc_mulVec]; split_ifs; exacts [Lam.Lists.coeff_le_of_zero m k _, by simp]⟩
  have c := (a.cauchy (B := r ^ (η * σ.N i)) (sm m)).2 fun α => by
    obtain l | l := lt_or_ge (α.degree : ℝ) (η * σ.N i)
    · obtain ⟨u, rfl⟩ := J.exists_deg i (mod_cast l.trans_le (mul_le_of_le_one_left (by positivity) e))
      change ‖J.jet i z (f - g) u‖₊ * _ ≤ _; simp [sub, g, trunc_mulVec, l]
    · grw [Lam.Lists.coeff_le_of_zero m one, one_mul, ← NNReal.rpow_natCast]; exact NNReal.rpow_le_rpow_of_exponent_ge r0 r1.le l
  rw [← disc_eq d, a.cauchy (sm v)] at c
  rw [Fintype.sum_unique, ← mulVec_mulVec, ← mulVec_mulVec, Dim.jetMat_mulVec, ← poly, ← Dim.jet_eq (J := J) x, ← mulVec_sub, ← sub, ← size_eq_pow]
  refine pi_nnnorm_le_iff.2 fun u => ?_
  rw [trunc_mulVec]; split_ifs with l
  · refine ((le_div_iff₀ (by positivity)).2 (c _)).trans ?_
    rw [← NNReal.rpow_sub_natCast r0.ne', ← NNReal.rpow_mul]; exact NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le (by nlinarith)
  · simp

variable {Γ H : Type} [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

theorem norm_move_le (L : Label K P Γ H) (γ : Γ) (R) {q q'} (o : Ordinary q) (o' : Ordinary q') {r : ℝ} (p : 0 ≤ r)
    (h : ∀ᶠ i in σ.𝒰, ∀ v, ∃ 𝕜 g, IsFn 𝕜 g ∧ L.jet i z g = (q' i · v) ∧
      ∀ f ∈ Integral ⊥ (region P R), ‖q i *ᵥ L.jet i (γ • z) fun y => (f * g) (γ⁻¹ • y)‖ ≤ r ^ σ.N i) :
    ‖ordOp K L.chart q * (L.move γ z * ordOp K L.chart q')‖ ≤ r := by
  simpa using ((L.tame γ R).apply (fun _ : Unit => z) (Spanned.of_ordinary (K := K) (R := L.chart) (fun _ : Unit => o')
    (.of_forall fun i => Set.mem_range_self (f := fun w _ u => q' i u w)))).norm_le (A := .univ) (fun _ _ => o) p <| h.mono fun i h => by
      rintro _ ⟨m, ⟨f, a, e⟩, _, ⟨v, rfl⟩, rfl⟩
      obtain ⟨𝕜, g, b, c, d⟩ := h v
      rw [Fintype.sum_unique]; beta_reduce; rw [← c, e 𝕜 g b]; exact d f a

end SteinbergForms.Deform
