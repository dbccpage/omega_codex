import Gln.GaussianModel.RankTwo.BaseField.Existence.Torus
import Gln.GaussianModel.RankTwo.Lattices.ArchimedeanRing
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace RayClassTheory
open GaussianFoundations Filter Topology NumberField NumberField.mixedEmbedding Module
open GaussianFoundations.Ideles hiding Class
open RankTwoForms (ArchOf)
open InfinitePlace (not_isReal_iff_isComplex)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {N : ℕ} {x : ArchOf F} {y : Idele F} {I : Ideal (𝓞 F)}

theorem dvd_of_norm_le {a b : 𝓞 F} (n : a ≠ 0) (h : ∀ v : Place F, ‖algebraMap F (v.adicCompletion F) b‖ ≤ ‖algebraMap F (v.adicCompletion F) a‖) : a ∣ b :=
  (exists_int_eq (a := (b / a : F)) fun v => by rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (h v) (norm_nonneg _)).imp fun c e =>
    RingOfIntegers.ext (show (b : F) = a * c by rw [e, mul_div_cancel₀]; simpa)

variable (F) in
def expIdele : AddChar (ArchOf F) (Idele F) := AddChar.toMonoidHomEquiv.symm <| archIdele.comp <|
  MonoidHom.toHomUnits ⟨⟨fun x => (fun w => (-(x.toAdd w).re).exp, fun w => (-x.toAdd w).exp), by ext <;> simp⟩,
    fun _ _ => by ext <;> simp [Complex.exp_add, Real.exp_add, mul_comm]⟩

@[simp] theorem arch_expIdele : arch (expIdele F x).1 = (fun w => (-(x w.1).re).exp, fun w => (-x w.1).exp) := arch_archIdele _
@[simp] theorem ev_expIdele (v) : ev v (expIdele F x).1 = 1 := rfl

@[fun_prop] theorem continuous_expIdele : Continuous (expIdele F) := by
  have : Continuous fun x => (expIdele F x).1 :=
    continuous_withArch (f := fun x : ArchOf F => (fun w => (-(x w.1).re).exp, fun w => (-x w.1).exp)) (by fun_prop) continuous_const
  exact Units.continuous_iff.2 ⟨this, by simpa [Function.comp_def, AddChar.map_neg_eq_inv] using this.comp continuous_neg⟩

theorem pos_expIdele : pos (expIdele F x : Ideles.Class F) = ∑ v : InfinitePlace F, v.mult * (x v).re := by
  have (w : InfinitePlace F) : normAtPlace w (arch (expIdele F x).1) = (-(x w).re).exp := by
    obtain r | c := w.isReal_or_isComplex
    exacts [by simp [normAtPlace_apply_of_isReal r], by simp [normAtPlace_apply_of_isComplex c, Complex.norm_exp]]
  simp [pos_mk, inorm_eq, mixedEmbedding.norm_apply, -arch_expIdele, this, Real.log_prod]

theorem expIdele_real (t : ℝ) : expIdele F (.ofReal fun _ => t / finrank ℚ F) = realIdele F t :=
  Units.ext (Adele.ext (by ext <;> simp [neg_div]) fun _ => rfl)

def logIdele (y : Idele F) : ArchOf F :=
  -.of (fun w => if r : w.IsReal then ((arch y.1).1 ⟨w, r⟩).log else ((arch y.1).2 ⟨w, not_isReal_iff_isComplex.1 r⟩).log) (by simp +contextual)

theorem tendsto_logIdele : Tendsto (logIdele (F := F)) (𝓝 1) (𝓝 0) := ArchOf.isClosedEmbedding_coe.tendsto_nhds_iff.2 <| tendsto_pi_nhds.2 fun w => by
  by_cases r : w.IsReal
  · simpa [logIdele, r] using ((Continuous.tendsto' (f := fun y : Idele F => (arch y.1).1 ⟨w, r⟩) (by fun_prop) 1 1 (by simp)).log (by simp)).ofReal.neg
  · simpa [logIdele, r] using ((Continuous.tendsto' (f := fun y : Idele F => (arch y.1).2 ⟨w, not_isReal_iff_isComplex.1 r⟩) (by fun_prop) 1 1 (by simp)).clog (by simp)).neg

theorem div_mem_level (p : ∀ w, 0 < (arch y.1).1 w) (h : ∀ v, ‖ev v y.1‖ = 1 ∧ ‖ev v y.1 - 1‖ ≤ ‖(N : v.adicCompletion F)‖) :
    y / expIdele F (logIdele y) ∈ level F N := by
  have a : arch (expIdele F (logIdele y)).1 = arch y.1 := by
    ext w
    · simpa [logIdele, w.2] using Real.exp_log (p w)
    · simpa [logIdele, not_isReal_iff_isComplex.2 w.2] using Complex.exp_log ((Prod.isUnit_iff.1 (y.isUnit.map arch)).2.apply w).ne_zero
  exact mem_level.2 ⟨by rw [div_eq_mul_inv, Units.val_mul, map_mul, ← a, ← map_mul]; simp, by simpa [div_eq_mul_inv] using h⟩

variable (F N) in
def spans : Submonoid (Idele F × Ideal (𝓞 F)) where
  carrier := {y | y.2 ≠ 0 ∧ arch y.1.1 = 1 ∧ ∀ v, ‖ev v y.1.1‖ = (pnorm v : ℝ)⁻¹ ^ multiplicity v.asIdeal y.2 ∧ (‖(N : v.adicCompletion F)‖ ≠ 1 → ev v y.1.1 = 1)}
  one_mem' := ⟨one_ne_zero, by simp, fun v => by rw [Prod.snd_one, multiplicity_one_right]; simp⟩
  mul_mem' := fun ⟨n, a, h⟩ ⟨m, b, k⟩ => ⟨mul_ne_zero n m, by simp [a, b], fun v => by
    simp +contextual [(h v).1, (h v).2, (k v).1, (k v).2, multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero n m)), pow_add]⟩

theorem mem_spans {p : Place F} (one : ‖(N : p.adicCompletion F)‖ = 1) : (primeIdele p, p.asIdeal) ∈ spans F N := ⟨p.ne_bot, arch_primeIdele p, fun v => by
  obtain rfl | n := eq_or_ne v p
  · simp [one, multiplicity_self, FiniteMultiplicity.of_prime_left v.prime v.ne_bot]
  · rw [multiplicity_eq_zero_of_not_dvd fun d => n (IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq v.prime p.prime).1 d))]
    simp [ev_primeIdele_ne n]⟩

theorem exists_generator (n : N ≠ 0) (s : (y, I) ∈ spans F N) (h : (expIdele F x / y : Ideles.Class F) ∈ U F N) :
    ∃ a : 𝓞 F, .span {a} = I ∧ ↑N ∣ a - 1 ∧ ∀ w, (x w).exp = w.embedding a := by
  obtain ⟨ne, (one : arch y.1 = 1), s⟩ := s
  obtain ⟨l, m, e⟩ := h
  obtain ⟨a, (e : diag a = (expIdele F x / y)⁻¹ * l)⟩ := QuotientGroup.eq.1 e.symm
  rw [inv_div, div_mul_eq_mul_div, eq_div_iff_mul_eq'] at e
  obtain ⟨l1, m⟩ := mem_level.1 m
  have f v : algebraMap F _ a = ev v y.1 * ev v l.1 := by simpa only [Units.val_mul, map_mul, ev_expIdele, mul_one] using! congr(ev v ($e).1)
  have k v : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ)⁻¹ ^ multiplicity v.asIdeal I := by rw [f, norm_mul, (m v).1, mul_one, (s v).1]
  obtain ⟨b, eq⟩ := exists_int_eq fun v => (k v).trans_le (pow_le_one₀ (by positivity) (Nat.cast_inv_le_one _))
  have z : b ≠ 0 := fun z => a.ne_zero (by simp [← eq, z])
  refine ⟨b, ?_, dvd_of_norm_le (mod_cast n) fun v => ?_, fun w => ?_⟩
  · refine (Ideal.finprod_heightOneSpectrum_pow_multiplicity (by simpa)).symm.trans (.trans (finprod_congr fun v => congrArg _ ?_) (Ideal.finprod_heightOneSpectrum_pow_multiplicity ne))
    have := k v
    rw [← eq, norm_eq_zpow ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap b).trans (v.intValuation_eq_exp_neg_multiplicity z)))] at this
    exact Nat.pow_right_injective (one_lt_pnorm v) (Nat.cast_injective (R := ℝ) (by simpa using this))
  · rw [show algebraMap F (v.adicCompletion F) (N : 𝓞 F) = N from map_natCast _ N]
    by_cases o : ‖(N : v.adicCompletion F)‖ = 1
    · exact o ▸ norm_int_le _ _
    · rw [show ((b - 1 : 𝓞 F) : F) = b - 1 from rfl, eq, map_sub, map_one, f, (s v).2 o, one_mul]; exact (m v).2
  rw [eq, eq_comm]
  obtain r | c := w.isReal_or_isComplex
  · have : InfinitePlace.embedding_of_isReal r a = (x w).re.exp := by simpa [one, l1, Real.exp_neg, mul_inv_eq_one₀] using congr((arch ($e).1).1 ⟨w, r⟩)
    rw [← InfinitePlace.embedding_of_isReal_apply r, this, Complex.ofReal_exp]
    exact congrArg _ (Complex.ext rfl (x.im_eq_zero r).symm)
  · simpa [one, l1, Complex.exp_neg, mul_inv_eq_one₀] using congr((arch ($e).1).2 ⟨w, c⟩)

theorem exists_unit (n : N ≠ 0) (h : (expIdele F x : Ideles.Class F) ∈ U F N) : ∃ u : (𝓞 F)ˣ, ↑N ∣ (u - 1 : 𝓞 F) ∧ ∀ w, (x w).exp = w.embedding u := by
  obtain ⟨a, s, e⟩ := exists_generator (x := x) (y := 1) (I := 1) n (one_mem _) (by simpa)
  lift a to (𝓞 F)ˣ using by simpa using s
  exact ⟨a, e⟩

theorem exists_chart {Y : Flow} (q : Onto F Y) (lie : Y.Lie) (n : N ≠ 0) (ker : ∀ c, q.map c = 1 → c ∈ U F N) :
    ∃ (d : ℕ) (log : (ℝ × (Fin d → ℝ)) ≃L[ℝ] ArchOf F) (j : AddChar (ℝ × (Fin d → UnitAddCircle)) Y), IsOpenEmbedding j ∧
      (∀ t, log (t, 0) = .ofReal fun _ => t / finrank ℚ F) ∧ (∀ x, ∑ v : InfinitePlace F, v.mult * (log x v).re = x.1) ∧
        ∀ x, j (x.1, fun i => x.2 i) = q.map (expIdele F (log x)) := by
  let f := q.map.toMonoidHom.comp (QuotientGroup.mk' _)
  have o : IsOpenMap f := (q.map.toMonoidHom.isOpenMap_of_sigmaCompact q.surjective q.map.continuous).comp QuotientGroup.isOpenMap_coe
  have r (t : ℝ) : (t • .ofReal fun _ => (finrank ℚ F : ℝ)⁻¹ : ArchOf F) = .ofReal fun _ => t / finrank ℚ F := by ext; simp [div_eq_mul_inv]
  have := exists_torus (f.compAddChar (expIdele F)) (q.map.continuous.comp (QuotientGroup.continuous_mk.comp continuous_expIdele)) ?_ ?_
    ⟨⟨fun x => ∑ v : InfinitePlace F, v.mult * (x v).re, by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.mul_sum, mul_left_comm]⟩
    (fun _ => (q.pos_map _).trans pos_expIdele) fun t => (congrArg f ((congrArg _ (r t)).trans (expIdele_real t))).trans (q.map_real t)
  · simpa only [r] using! this
  · obtain ⟨M, m, h⟩ := q.exists_level lie
    refine .of_nhds_le fun x => ?_
    have t : Tendsto (x + logIdele ·) (𝓝 1) (𝓝 x) := by simpa using tendsto_logIdele.const_add x
    rw [← map_mul_left_nhds_one, ← f.map_one]
    refine (map_mono (o.nhds_le 1)).trans (le_of_eq_of_le ?_ (map_mono t))
    rw [map_map, map_map]
    refine Filter.map_congr ?_
    filter_upwards [units_nhds, (Units.continuous_val.sub continuous_const).tendsto' (1 : Idele F) 0 (sub_self 1) ((isOpen_multiples m).mem_nhds (zero_mem _)),
      eventually_all.2 fun w => (Continuous.tendsto' (f := fun y : Idele F => (arch y.1).1 w) (by fun_prop) 1 1 (by simp)).eventually_const_lt one_pos] with y u k p
    have : f (y / expIdele F (logIdele y)) = 1 := h _ ⟨_, div_mem_level p fun v => by simpa [fin_eq_ev] using And.intro (u v) (k v), rfl⟩
    simpa [AddChar.map_add_eq_mul, div_eq_one] using this
  have c : Tendsto (fun x => arch (expIdele F (-x)).1) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by simp only [arch_expIdele, ArchOf.neg_apply]; fun_prop) _ _ (by simp)
  filter_upwards [c (Metric.ball_mem_nhds 1 one_pos), Metric.ball_mem_nhds 0 Real.pi_pos] with x l s e
  obtain ⟨u, -, e⟩ := exists_unit n (ker _ e)
  have a : arch (expIdele F (-x)).1 = mixedEmbedding F u := by
    ext w
    · exact Complex.ofReal_injective (by simp [show ((x w).re : ℂ) = x w from Complex.ext rfl (x.im_eq_zero w.2).symm, e])
    · simp [e]
  have one : (u : F) = 1 := sub_eq_zero.1 (eq_zero_of_mem_cube (r := dist (mixedEmbedding F u) 1)
    ⟨by simp [dist_eq_norm], algebraMap_mem_integral (u - 1 : 𝓞 F)⟩ (a ▸ l))
  ext w
  have := abs_lt.1 (((Complex.abs_im_le_norm _).trans (x.norm_apply_le w)).trans_lt (mem_ball_zero_iff.1 s))
  rw [← Complex.log_exp this.1 this.2.le, e, one]; simp

end RayClassTheory
