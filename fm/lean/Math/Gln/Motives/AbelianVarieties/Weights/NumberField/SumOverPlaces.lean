import Gln.Motives.AbelianVarieties.Weights.NumberField.InductionToRationals
import Gln.Motives.AbelianVarieties.Weights.NumberField.TraceSystems
import Gln.Motives.AbelianVarieties.Weights.NumberField.AbelSummation
import Gln.Motives.AbelianVarieties.Weights.Defs.PrimeSum
import Gln.Motives.AbelianVarieties.Weights.Defs.ClassFunction

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter Motives.Galois Asymptotics

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem coeff_descend {k k' G : Type} [Field k] [Field k'] [Algebra k k'] [Group G] {ψ : G →* k} {f : G → k} {γ : k}
    (h : Coeff ((algebraMap k k').toMonoidHom.comp ψ) (fun g => algebraMap k k' (f g)) (algebraMap k k' γ)) :
    Coeff ψ f γ := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : k') ≠ 0)
  have hl' (c : k) : l (algebraMap k k' c) = c := by simp [Algebra.algebraMap_eq_smul_one, hl]
  have down (μ : MonoidAlgebra k' G) : ∃ ν, ∀ f : G → k, ev f ν = l (ev (fun g => algebraMap k k' (f g)) μ) := by
    induction μ using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy => exact ⟨hx.choose + hy.choose, by simp [hx.choose_spec, hy.choose_spec]⟩
    | single g c =>
      refine ⟨l c • MonoidAlgebra.of k G g, fun f => ?_⟩
      rw [← MonoidAlgebra.smul_of, map_smul, map_smul, ev_of, ev_of, smul_eq_mul, smul_eq_mul, mul_comm c,
        ← Algebra.smul_def, map_smul, mul_comm, smul_eq_mul]
  have shift {R : Type} [CommRing R] (f : G → R) (g μ) : ev f (MonoidAlgebra.of R G g * μ) = ev (fun x => f (g * x)) μ := by
    induction μ using ring_induction with
    | of x => rw [← map_mul, ev_of, ev_of]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, map_smul, hx]
  obtain ⟨μ, h1, h2⟩ := h
  obtain ⟨ν, hν⟩ := down μ
  refine ⟨ν, (hν ψ).trans ((congrArg l h1).trans hl), fun x => ?_⟩
  induction x using ring_induction with
  | of g =>
    rw [shift, hν, ← shift (fun g => algebraMap k k' (f g)), h2, ev_of, ev_of]
    exact (congrArg l (map_mul (algebraMap k k') γ (ψ g)).symm).trans (hl' _)
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]

theorem coeff_linear {G : Type} [Group G] {ψ : G →* ℚ_[ℓ]} {f : G → PadicAlgCl ℓ} {γ : PadicAlgCl ℓ}
    (comm : Rep.IsClassFun f) (h : Coeff ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom.comp ψ) f γ)
    (E₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E₀] (mem : ∀ g, f g ∈ E₀)
    (l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Coeff ψ (fun g => l (f g)) (l γ) := by
  obtain ⟨E, _, le, hγ⟩ := exists_larger E₀ fun _ : Unit => γ
  obtain ⟨c, hc⟩ := ((Algebra.traceForm ℚ_[ℓ] E).toDual (traceForm_nondegenerate ℚ_[ℓ] E)).surjective (l ∘ₗ E.val.toLinearMap)
  have key (x) (hx : x ∈ E) : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (l x) =
      ∑ τ : E →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ, τ c * (τ.liftNormal (PadicAlgCl ℓ)).toRingHom x := by
    have : Algebra.trace ℚ_[ℓ] E (c * ⟨x, hx⟩) = l x := congr($hc ⟨x, hx⟩)
    rw [← this, trace_eq_sum_embeddings (PadicAlgCl ℓ)]
    exact Finset.sum_congr rfl fun τ _ =>
      (map_mul τ _ _).trans (congrArg _ (τ.liftNormal_commutes (PadicAlgCl ℓ) ⟨x, hx⟩).symm)
  refine coeff_descend (k' := PadicAlgCl ℓ) ?_
  simp only [key _ (le (mem _)), key _ (hγ ())]
  refine Rep.coeff_sum _ _ (fun τ _ a b => congrArg _ (comm a b)) fun τ _ => ?_
  convert Rep.coeff_map (τ.liftNormal (PadicAlgCl ℓ)).toRingHom h using 1
  exact MonoidHom.ext fun g => ((τ.liftNormal (PadicAlgCl ℓ)).commutes (ψ g)).symm

theorem cancels_closure (CF : ClassFunctionTheorem ℓ) {U : Type} [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
    [FiniteDimensional (PadicAlgCl ℓ) U] {ρ : Representation (PadicAlgCl ℓ) AbsoluteGaloisGroupOfRationals U} (cont : IsContinuous ρ)
    (unr : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ρ σ = 1)
    (Φ : Module.End (PadicAlgCl ℓ) U →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) {F : AbsoluteGaloisGroupOfRationals → PadicAlgCl ℓ} (hF : ∀ σ, Φ (ρ σ) = F σ)
    (comm : Rep.IsClassFun F) {a : ℕ → ℤ} {θ : ℝ} {γ} (hθ : 0 ≤ θ)
    (eq : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → F σ = a p)
    (bound : (fun p => (a p : ℝ)) =O[atTop] fun p : ℕ => (p : ℝ) ^ θ) (hγ : Coeff (Rep.χHom ℓ ⌊θ⌋₊) F γ) :
    ∃ r : ℚ, γ = r ∧ Cancels a θ r := by
  obtain ⟨W, _, _, _, R, cont', one, -, -, form⟩ := exists_restriction cont
  obtain ⟨E, _, mem⟩ := exists_values cont Φ
  obtain ⟨B, -, hB⟩ := bound_of_isBigO_nat_atTop bound
  have key (l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (hl : l 1 = 1) : ∃ r : ℚ, l γ = r ∧ Cancels a θ r := by
    obtain ⟨f, hf⟩ := form Φ l
    refine CF W R f a θ _ ⟨cont', unr.mono fun p h hp σ hσ => one σ (h hp σ hσ)⟩ ?_ ⟨hθ, ?_, B, fun p hp => ?_⟩ ?_
    · simpa only [hf, hF] using fun a b => congrArg l (comm a b)
    · exact eq.mono fun p h hp σ hσ => by rw [hf, hF, h hp σ hσ, ← zsmul_one, map_zsmul, hl, zsmul_one]
    · have := hp.pos
      exact (hB (by positivity)).trans_eq (by rw [Real.norm_of_nonneg (by positivity)])
    · simp only [hf, hF] at mem ⊢
      refine coeff_linear comm ?_ E mem l
      convert hγ using 1
      exact MonoidHom.ext fun σ => (map_pow (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (χ ℓ σ) _).trans (zpow_natCast _ _).symm
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (one_ne_zero : (1 : PadicAlgCl ℓ) ≠ 0)
  obtain ⟨r, hr, can⟩ := key l hl
  refine ⟨r, ?_, can⟩
  by_contra ne
  obtain ⟨l', hl'⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (sub_ne_zero.2 ne)
  have e : l' γ - l' 1 * l γ = 1 := by
    rw [hr, mul_comm, ← smul_eq_mul, ← map_smul, ← map_sub, ← Algebra.algebraMap_eq_smul_one, map_ratCast, hl']
  have surj : Function.Surjective ((↑) : ℚ → ℚ_[ℓ]) := fun t =>
    (key (l + (t - r) • (l' - l' 1 • l)) (by simp [hl])).imp fun s hs => hs.1.symm.trans (by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      rw [e, hr]
      ring)
  have := surj.countable
  exact Cardinal.aleph0_lt_continuum.not_ge
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans Cardinal.mk_le_aleph0)

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]

theorem cancels_twisted (CF : ClassFunctionTheorem ℓ) {w : ℕ} {a : Place K → M} {V : (M →+* PadicAlgCl ℓ) → Type}
    [∀ ι, AddCommGroup (V ι)] [∀ ι, Module (PadicAlgCl ℓ) (V ι)] [∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V ι)]
    {ρ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)} (h : HasTraces w a ρ) {β : M} (hβ : IsIntegral ℤ β) :
    ∃ r : ℚ, ∑ ι, ι β * multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) = r ∧
      Cancels (fun p => ⌊Algebra.trace ℚ M (β * ∑ v ∈ ofNorm K p, a v)⌋) (w / 2) r := by
  classical
  obtain ⟨C, small⟩ := h.small
  replace small : ∀ᶠ p : ℕ in atTop, ∀ v ∈ ofNorm K p, IsIntegral ℤ (a v) ∧ ∀ e : M →+* ℂ, ‖e (a v)‖ ≤ |C| * (p : ℝ) ^ (w / 2 : ℝ) := by
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [((eventually_cofinite.1 small).image ResidueFieldSize).eventually_cofinite_notMem] with p hp v hv
    obtain rfl := mem_ofNorm.1 hv
    exact (not_not.1 fun n => hp ⟨v, n, rfl⟩).imp id fun le e => (le e).trans (by gcongr; exact le_abs_self C)
  have int := small.mono fun p hp => hβ.mul (IsIntegral.sum a fun v hv => (hp v hv).1)
  refine cancels_closure CF (isContinuous_product fun ι => isContinuous_ind (h.galois ι)) ?_
    (∑ ι : M →+* PadicAlgCl ℓ, ι β • LinearMap.trace _ _ ∘ₗ
      LinearMap.lcomp (PadicAlgCl ℓ) _ (LinearMap.single (PadicAlgCl ℓ) (fun ι => Cosets K → V ι) ι) ∘ₗ
        LinearMap.compRight (PadicAlgCl ℓ) (LinearMap.proj ι))
    (F := fun σ => ∑ ι, ι β * (ind (ρ ι)).character σ) (fun σ => ?_)
    (fun σ τ => by simp only [Representation.char_mul_comm _ σ τ]) (by positivity) ?_ ?_ ?_
  · filter_upwards [eventually_all.2 fun ι => unramified_ind (h.galois ι)] with p h1 hp σ hσ
    exact product_eq_one fun ι => h1 ι hp σ hσ
  · rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun ι _ =>
      congrArg (fun T => ι β * LinearMap.trace _ _ T) (product_block (fun ι => ind (ρ ι)) σ ι)
  · filter_upwards [eventually_below (eventually_all.2 h.trace), eventually_not_dvd_discr K, int] with p tr hd int hp σ hσ
    rw [floor_trace int]
    refine Finset.sum_congr rfl fun ι _ => ?_
    obtain ⟨s, hs, e⟩ := trace_ind (ρ ι) hp hd hσ
    rw [Representation.character, e, map_mul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun v hv => tr v (below_eq_of_placeNorm_eq hp (mem_ofNorm.1 hv)) ι _ (hs v (mem_ofNorm.1 hv)))
  · refine .of_bound (∑ e : M →+* ℂ, ‖e β‖ * Module.finrank ℚ K * |C|) ?_
    filter_upwards [small, int] with p hp int
    rw [Real.norm_of_nonneg (r := _ ^ _) (by positivity), Finset.sum_mul]
    refine (abs_floor_trace_le int).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [map_mul, map_sum, mul_assoc, mul_assoc]
    refine norm_mul_le_of_le le_rfl ((norm_sum_le_of_le _ fun v hv => (hp v hv).2 e).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact card_ofNorm p
  · rw [floor_half]
    refine Rep.coeff_sum _ _ (fun ι _ => Rep.isClassFun_character _) fun ι _ => coeff_induce toQ_injective (ρ ι) ?_
    rw [show (Rep.χHom ℓ (w / 2 : ℕ)).comp (toQ K) = Rep.χHom ℓ (w / 2 : ℕ) from
      MonoidHom.ext fun σ => by simp only [MonoidHom.comp_apply, Rep.coe_χHom, χPow, χ_toQ]]
    exact Rep.coeff_character _ _

theorem traceSumTheorem (CF : ClassFunctionTheorem ℓ) : TraceSumTheorem ℓ := by
  classical
  intro K M _ _ _ _ w a V _ _ _ ρ galois trace small
  let b := integralBasis M
  have hb (j) : IsIntegral ℤ (b j) := integralBasis_apply M j ▸ RingOfIntegers.isIntegral_coe _
  choose r hr can using fun j => cancels_twisted CF ⟨galois, trace, small⟩ (hb j)
  let b' := (Algebra.traceForm ℚ M).dualBasis (traceForm_nondegenerate ℚ M) b
  have repr (x j) : b'.repr x j = Algebra.trace ℚ M (b j * x) := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]
  have expand (e : M →+* ℂ) (x) : e x = ∑ j, e (b' j) * Algebra.trace ℚ M (b j * x) := by
    conv_lhs => rw [← b'.sum_repr x, map_sum]
    simp only [repr, Rat.smul_def, map_mul e, map_ratCast, mul_comm (e (b' _))]
  obtain ⟨x, hx⟩ : ∃ x, ∀ j, Algebra.trace ℚ M (b j * x) = r j :=
    ⟨b'.equivFun.symm r, fun j => (repr _ j).symm.trans (congrFun (b'.equivFun.apply_symm_apply r) j)⟩
  have mult (ι : M →+* PadicAlgCl ℓ) : ι x = multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) := by
    have li := (linearIndependent_monoidHom M (PadicAlgCl ℓ)).comp _ RingHom.coe_monoidHom_injective
    refine Fintype.linearIndependent_iffₛ.1 li (fun ι => ι x) (fun ι => multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)))
      (funext fun y => ?_) ι
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, MonoidHom.coe_coe, smul_eq_mul]
    rw [← b.sum_repr y]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (M →+* PadicAlgCl ℓ)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_rat_smul, mul_smul_comm, ← Finset.smul_sum, mul_comm _ ((_ : M →+* PadicAlgCl ℓ) (b j)), hr j,
      ← map_mul, sum_embeddings, hx]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m := by
    obtain ⟨ι⟩ : Nonempty (M →+* PadicAlgCl ℓ) := inferInstance
    exact ⟨_, ι.injective ((mult ι).trans (map_natCast ι _).symm)⟩
  simp only [map_natCast, Nat.cast_inj] at mult
  refine ⟨if Even w then m else 0, fun ι => by rw [← mult], fun e => ?_⟩
  obtain ⟨C, small⟩ := small
  refine sum_places (h := fun p => ∑ j, e (b' j) * (⌊Algebra.trace ℚ M (b j * ∑ v ∈ ofNorm K p, a v)⌋ *
    (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ))) (.of_bound C (small.mono fun v hv => ?_)) ?_
    ((root_sum Finset.univ fun j => (root_of_cancels (can j)).const_mul (e (b' j))).congr (.of_forall fun N => ?_))
  · have := two_pos.trans_le (two_le_norm_place v)
    rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg (r := _ ^ _) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hv.2 e) (by positivity)).trans_eq (by field_simp)
  · rw [← Nat.cofinite_eq_atTop]
    filter_upwards [((eventually_cofinite.1 small).image ResidueFieldSize).eventually_cofinite_notMem] with p hp
    have int : IsIntegral ℤ (∑ v ∈ ofNorm K p, a v) :=
      .sum a fun v hv => (not_not.1 fun n => hp ⟨v, n, mem_ofNorm.1 hv⟩).1
    rw [Finset.sum_congr rfl fun v hv => by rw [mem_ofNorm.1 hv], ← Finset.sum_mul, ← map_sum, expand, Finset.sum_mul]
    simp only [floor_trace ((hb _).mul int), sum_embeddings, mul_assoc]
  · simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => by push_cast; exact Finset.mul_sum ..) ?_
    split_ifs
    · rw [← map_natCast e m, expand e m, Finset.sum_mul]
      simp only [hx, mul_assoc, Complex.ofReal_ratCast]
    · simp

theorem primeSum_of_traceSum (T : TraceSumTheorem ℓ) : PrimeSumTheorem ℓ := by
  intro K M _ _ _ _ d w Q ρ S h hw
  let a (v) := -(Q v).nextCoeff / (Q v).leadingCoeff
  have ha : ∀ᶠ v in cofinite, a v = -(Q v).nextCoeff := (eventually_monic h).mono fun v hv => by simp [a, hv.1]
  have sum (e : M →+* ℂ) (v) : (rootsIn e (Q v)).sum = e (a v) := by
    by_cases h0 : Q v = 0
    · simp [rootsIn, a, h0]
    have := (IsAlgClosed.splits ((Q v).map e)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [Polynomial.nextCoeff_map e.injective, Polynomial.leadingCoeff_map] at this
    simp [a, this, rootsIn, h0]
  obtain ⟨galois, trace, C, small⟩ := hasTraces_system h hw
  simp only [sum]
  exact T K M w a _ ρ galois (fun ι => ((trace ι).and ha).mono fun v hv => hv.2 ▸ hv.1)
    ⟨C, (small.and ha).mono fun v hv => hv.2 ▸ hv.1⟩

theorem primeSumTheorem (CF : ClassFunctionTheorem ℓ) : PrimeSumTheorem ℓ := primeSum_of_traceSum (traceSumTheorem CF)

end Weights.Field
