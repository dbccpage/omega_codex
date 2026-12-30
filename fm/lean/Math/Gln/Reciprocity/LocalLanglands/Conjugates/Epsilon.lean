import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory WithZero WeilDeligneTheory WeilDeligneTheory.F LocalCorrespondence.EpsilonAgreesDeligne
open scoped WithZeroTopology

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
variable {x : Pt} {γ : ℂ ≃+* ℂ} {ψ ψ' : AddChar x.K Circle} {dx : Measure x.K} {n : ℕ} {θ : CharactersWithLocalConditions.G → ℂ}

theorem locallyConstant {f : x.K → ℂ} {m : ℤ} (h : ∀ y z, Valued.v z ≤ exp m → f (y + z) = f y) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [((open_le x.v m).preimage (continuous_sub_right y)).mem_nhds (x := y) (by simp)] with z hz
    simpa using h y _ hz

theorem exists_conjAddChar (γ : ℂ ≃+* ℂ) (g : Continuous ψ) : ∃ ψ', IsConjAddChar γ ψ ψ' := by
  obtain ⟨m, hm⟩ := triv_of_cont g
  have c : Continuous fun y => γ (ψ y) := (locallyConstant (m := m) fun y z hz => by rw [AddChar.map_add_eq_mul, hm z hz, mul_one]).continuous
  have l (y) : ‖γ (ψ y)‖ ≤ 1 := not_lt.1 fun h => by
    obtain ⟨C, hC⟩ := (compact_O x.v).exists_bound_of_continuousOn (c.comp (continuous_mul_const y)).continuousOn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h
    refine hk.not_ge ?_
    simpa [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow] using hC k (int_le (isIntegral_natCast k))
  have e (y) : ‖γ (ψ y)‖ = 1 := (l y).antisymm (by
    have := l (-y)
    rwa [AddChar.map_neg_eq_inv, Circle.coe_inv, map_inv₀, norm_inv, inv_le_one₀ (by simp)] at this)
  exact ⟨⟨fun y => ⟨γ (ψ y), mem_sphere_zero_iff_norm.2 (e y)⟩, Circle.ext (by simp),
    fun a b => Circle.ext (by simp [AddChar.map_add_eq_mul])⟩, fun _ => rfl⟩

theorem IsConjAddChar.eq_one (h : IsConjAddChar γ ψ ψ') (y) : ψ' y = 1 ↔ ψ y = 1 := by
  rw [← Circle.coe_eq_one, h, EmbeddingLike.map_eq_one_iff, Circle.coe_eq_one]
theorem IsConjAddChar.level (h : IsConjAddChar γ ψ ψ') : nPsi x ψ' = nPsi x ψ := by simp only [nPsi, h.eq_one]
theorem IsConjAddChar.good (h : IsConjAddChar γ ψ ψ') (g : GoodPsi x ψ) : GoodPsi x ψ' :=
  ⟨cont_of_triv fun y hy => (h.eq_one y).2 ((trivial_iff_le_conductor x g _).2 le_rfl y hy),
    fun e => g.2 (DFunLike.ext _ _ fun y => (h.eq_one y).1 (by rw [e]; rfl))⟩

theorem psi_exists : St_psi := fun x γ => by
  obtain ⟨a, ha⟩ := x.v.valuedAdicCompletion_surjective x.k (exp (nPsi x (psi x)))
  have a0 : a ≠ 0 := by rintro rfl; exact exp_ne_zero (ha.symm.trans (map_zero _))
  have k (m : ℤ) : (∀ y : x.K, Valued.v y ≤ exp m → (psi x).mulShift a y = 1) ↔ m ≤ 0 := by
    rw [← add_le_iff_nonpos_right (nPsi x (psi x)), ← trivial_iff_le_conductor x (psi_good x), iff_comm, (mul_left_surjective₀ a0).forall]
    simp only [map_mul, ha, exp_add, mul_le_mul_iff_right₀ (exp_pos (a := nPsi x (psi x))), AddChar.mulShift_apply]
  have g : GoodPsi x ((psi x).mulShift a) := ⟨cont_of_triv ((k 0).2 le_rfl), fun e => absurd ((k 1).1 fun y _ => by rw [e]; rfl) (by decide)⟩
  have z : nPsi x ((psi x).mulShift a) = 0 := eq_of_forall_le_iff fun m => (trivial_iff_le_conductor x g m).symm.trans (k m)
  obtain ⟨ψ', h⟩ := exists_conjAddChar γ g.1
  exact ⟨_, ψ', g, h.good g, h, by simp [LocalCoefficients.Loc.selfDualVolume_eq g, z], (psi'.sd x _ g).1, by simp [(psi'.sd x _ g).2, z], by rw [sd, sd, h.level]⟩

theorem comp_ext0 {H : Subgroup CharactersWithLocalConditions.G} (f : H → ℂ) : γ ∘ subgroupExtendByZero₃ f = subgroupExtendByZero₃ fun g => γ (f g) :=
  funext fun g => by simp [subgroupExtendByZero₃, apply_dite γ]
theorem comp_indC (H H' : Subgroup CharactersWithLocalConditions.G) : γ ∘ induceCharacter H H' θ = induceCharacter H H' (γ ∘ θ) :=
  (comp_ext0 _).trans (congrArg subgroupExtendByZero₃ (funext fun _ => γ.toAddEquiv.map_finsum _))
theorem isCh_ringEquiv_comp (γ : ℂ ≃+* ℂ) : IsCh x.k x.P n θ → IsCh x.k x.P n (γ ∘ θ) := by
  rintro ⟨ρ, s, rfl⟩
  exact ⟨γ.toRingHom.mapMatrix.toMonoidHom.comp ρ, s.imp fun _ h => ⟨h.1, fun g a b => by simp [h.2 g a b]⟩,
    (comp_ext0 _).trans (congrArg subgroupExtendByZero₃ (funext fun g => AddMonoidHom.map_trace γ (ρ g)))⟩

theorem tate_comp (hI : St_integral) (g : GoodPsi x ψ) (h : IsConjAddChar γ ψ ψ') (hd : dx.IsAddHaarMeasure) (h1 : dx.real x.O = 1)
    {χ χ' : x.Kˣ →* ℂˣ} (hχ : ∀ u, (χ' u : ℂ) = γ (χ u)) : tate x χ' ψ' dx = γ (tate x χ ψ dx) := by
  have hc : WeilDeligneTheory.cond x χ' = WeilDeligneTheory.cond x χ := by simp only [WeilDeligneTheory.cond, ← Units.val_eq_one, hχ, EmbeddingLike.map_eq_one_iff]
  rw [tate, tate, hc, h.level]
  split_ifs with c
  · simp [hχ, h1]
  obtain ⟨a, ha⟩ := x.v.valuedAdicCompletion_surjective x.k (exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ))
  have ne {y : x.K} (hy : Valued.v y = exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ)) : y ≠ 0 := by
    rintro rfl; exact exp_ne_zero (hy.symm.trans (map_zero _))
  have m := (isClosed_eq (cont_val x.v) (continuous_const (y := exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ)))).measurableSet
  rw [← integral_indicator m, ← integral_indicator m, ← hI.2 x.K dx (Valued.v : Valuation x.K _).integer.toAddSubgroup (compact_O x.v)
    (open_le x.v 0) ((ENNReal.toReal_eq_one_iff _).1 h1) γ _ (locallyConstant (m := nPsi x ψ) fun y z hz => ?_)
    (.intro ((compact_O x.v).image (continuous_const_mul a)) fun y hy => Set.indicator_of_notMem (fun e => hy
      ⟨y / a, by rw [Set.mem_ofPred_eq, map_div₀, e, ha, div_self exp_ne_zero], mul_div_cancel₀ _ (ne ha)⟩) _)]
  · refine congrArg _ (funext fun y => ?_)
    simp [Set.indicator, apply_ite γ, apply_dite γ, hχ, h y]
  have l : Valued.v z < exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ) := hz.trans_lt (exp_lt_exp.2 (by omega))
  by_cases hy : Valued.v y = exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ)
  · have hs := (Valuation.map_add_eq_of_lt_left _ (hy ▸ l)).trans hy
    have u := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c)) (Units.mk0 _ (ne hs) / Units.mk0 _ (ne hy)) (by simp [hs, hy]) (by
      rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, div_sub_one (ne hy), add_sub_cancel_left, map_div₀, hy,
        div_le_iff₀ exp_pos, ← exp_add]
      exact hz.trans_eq (congrArg exp (neg_add_cancel_left _ _).symm))
    rw [map_div, div_eq_one] at u
    rw [Set.indicator_of_mem (by exact hs), Set.indicator_of_mem (by exact hy), dif_neg (ne hs), dif_neg (ne hy), u, AddChar.map_add_eq_mul,
      (trivial_iff_le_conductor x g _).2 le_rfl z hz, mul_one]
  · have hs (e : Valued.v (y + z) = exp (WeilDeligneTheory.cond x χ + nPsi x ψ : ℤ)) : False :=
      hy (by rw [← e, ← Valuation.map_sub_eq_of_lt_left _ (l.trans_eq e.symm), add_sub_cancel_right])
    rw [Set.indicator_of_notMem (by exact hs), Set.indicator_of_notMem (by exact hy)]

def unitMeasure (x : Pt) : Measure x.K := (exists_haar x one_pos).choose
theorem unitMeasure_spec (x : Pt) : (unitMeasure x).IsAddHaarMeasure ∧ (unitMeasure x).real x.O = 1 := (exists_haar x one_pos).choose_spec
theorem eps0_eq_vol_pow_mul_eps0_unitMeasure (g : GoodPsi x ψ) (hd : dx.IsAddHaarMeasure) (hθ : IsCh x.k x.P n θ) :
    deligneEpsilon x ψ dx θ = (dx.real x.O : ℂ) ^ n * deligneEpsilon x ψ (unitMeasure x) θ := by
  obtain ⟨H, e⟩ := unitMeasure_spec x
  conv_lhs => rw [haar_eq x dx (unitMeasure x), e, div_one]
  rw [LocalLanglandsCorrespondence.tr.isEps.meas x ψ _ n θ _ g H hθ (Real.toNNReal_pos.2 (O_pos x dx)).ne', Real.coe_toNNReal _ measureReal_nonneg]

def conjAddChar (γ : ℂ ≃+* ℂ) (ψ : AddChar x.K Circle) : AddChar x.K Circle := Classical.epsilon (IsConjAddChar γ ψ)
theorem conjAddChar_spec (g : GoodPsi x ψ) : IsConjAddChar γ ψ (conjAddChar γ ψ) := Classical.epsilon_spec (exists_conjAddChar γ g.1)
def conjEpsilon (γ : ℂ ≃+* ℂ) : EpsFun := fun x ψ dx θ =>
  (dx.real x.O : ℂ) ^ ⌊(θ 1).re⌋₊ * γ.symm (deligneEpsilon x (conjAddChar γ ψ) (unitMeasure x) (γ ∘ θ))

theorem isEps_conjEpsilon (hI : St_integral) (γ : ℂ ≃+* ℂ) : IsEps (conjEpsilon γ) where
  ne x ψ dx n θ g _ hθ := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (O_pos x dx).ne')) (EmbeddingLike.map_ne_zero_iff.2
    (LocalLanglandsCorrespondence.tr.isEps.ne x _ _ n _ ((conjAddChar_spec g).good g) (unitMeasure_spec x).1 (isCh_ringEquiv_comp γ hθ)))
  iso x P' hP' ho' ψ dx n θ s hs hP g _ hθ := by
    have e := LocalLanglandsCorrespondence.tr.isEps.iso x P' hP' ho' _ _ n _ s hs hP ((conjAddChar_spec (γ := γ) g).good g) (unitMeasure_spec x).1 (isCh_ringEquiv_comp γ hθ)
    rw [conjEpsilon, conjEpsilon, restrictConjCharacter_of_mem (H := WW x.k P') (one_mem _), mul_one, inv_mul_cancel, ← e, restrictConjCharacter, comp_ext0]
    rfl
  add x ψ dx n n' θ θ' g _ hθ hθ' := by
    rw [conjEpsilon, conjEpsilon, conjEpsilon, fl hθ, fl hθ', fl ((isWeilCharacter_iff.1 hθ).add (isWeilCharacter_iff.1 hθ')).isWeilCharacter₂, show γ ∘ (θ + θ') = γ ∘ θ + γ ∘ θ' from funext fun _ => map_add γ _ _,
      LocalLanglandsCorrespondence.tr.isEps.add x _ _ n n' _ _ ((conjAddChar_spec g).good g) (unitMeasure_spec x).1 (isCh_ringEquiv_comp γ hθ) (isCh_ringEquiv_comp γ hθ'), map_mul]
    ring
  meas x ψ dx n θ a _ _ hθ _ := by simp [conjEpsilon, fl hθ, mul_pow, mul_assoc]
  ind x y ψ ψ' dx dy n θ θ' h g ht _ _ hθ hθ' := by
    have e := congrArg γ.symm (LocalLanglandsCorrespondence.tr.isEps.ind x y _ (conjAddChar γ ψ') _ _ n _ _ h ((conjAddChar_spec (γ := γ) g).good g)
      (fun b => Circle.ext (by rw [conjAddChar_spec (ClassFieldsTheory.X.good_tr h g ht), conjAddChar_spec g, ht])) (unitMeasure_spec x).1 (unitMeasure_spec y).1
      (isCh_ringEquiv_comp γ hθ) (isCh_ringEquiv_comp γ hθ'))
    simp only [conjEpsilon, comp_indC, fl hθ, fl hθ', fl ((isWeilCharacter_iff.1 hθ).ind weil h).isWeilCharacter₂, fl ((isWeilCharacter_iff.1 hθ').ind weil h).isWeilCharacter₂]
    rw [mul_mul_mul_comm, ← map_mul, e, map_mul, mul_mul_mul_comm]
  one x ψ dx χ g hd hχ := by
    have R := rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil
    obtain ⟨H, e⟩ := unitMeasure_spec x
    have hc := (R.ch1 x _).2 ⟨χ, hχ, rfl⟩
    obtain ⟨χ', c, k⟩ := (R.ch1 x _).1 (isCh_ringEquiv_comp γ hc)
    rw [conjEpsilon, fl hc, k, LocalLanglandsCorrespondence.tr.isEps.one x _ _ χ' ((conjAddChar_spec g).good g) H c,
      tate_comp hI g (conjAddChar_spec g) H e (χ := χ) ((R.surj x).forall.2 fun w => by simpa [chQ] using (congrFun k w).symm), γ.symm_apply_apply,
      ← LocalLanglandsCorrespondence.tr.isEps.one x ψ _ χ g H hχ, ← LocalLanglandsCorrespondence.tr.isEps.one x ψ dx χ g hd hχ, eps0_eq_vol_pow_mul_eps0_unitMeasure g hd hc]

theorem epsilon : St_integral → St_epsilon := fun hI x γ ψ ψ' dx n θ g h hd h1 hθ => by
  obtain rfl : ψ' = conjAddChar γ ψ := DFunLike.ext _ _ fun y => Circle.ext ((h y).trans (conjAddChar_spec g y).symm)
  rw [← ClassFieldsTheory.deligne41.2 _ _ (isEps_conjEpsilon hI γ) LocalLanglandsCorrespondence.tr.isEps x ψ dx n θ g hd hθ, eps0_eq_vol_pow_mul_eps0_unitMeasure (h.good g) hd (isCh_ringEquiv_comp γ hθ)]
  simp [conjEpsilon, h1]

end LocalLanglandsTheory.ConjugatesUnderAutComplex
