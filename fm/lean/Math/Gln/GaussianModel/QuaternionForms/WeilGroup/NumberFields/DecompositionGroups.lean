import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations.Motives NumberField Filter Topology Set Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_prime_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

section
variable {K : Type} [Field K] [CharZero K] (τ : K →ₐ[ℚ] PadicAlgCl p)

theorem norm_le_one (x : 𝓞 K) : ‖τ x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral (map_isIntegral_int τ x.2).tower_top

def place : Ideal (𝓞 K) where
  carrier := {x | ‖τ x‖ < 1}
  zero_mem' := by simp
  add_mem' a b := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a.out b.out)
  smul_mem' c x l := by simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one τ c)).trans_lt l.out

variable {τ} in
theorem mem_place {x} : x ∈ place τ ↔ ‖τ x‖ < 1 := .rfl

variable {τ} in
theorem norm_eq_one {x} (n : x ∉ place τ) : ‖τ x‖ = 1 := (norm_le_one τ x).antisymm (not_lt.1 n)

theorem prime_mem : (p : 𝓞 K) ∈ place τ := by simpa [mem_place] using norm_prime_lt

instance : (place τ).IsMaximal := by
  have : (place τ).IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem_place], fun m => or_iff_not_imp_left.2 fun n => by
    simpa [mem_place, norm_eq_one n] using m⟩
  have := Arithmetic.liesOver hp.out (prime_mem τ)
  exact .of_liesOver_isMaximal _ (.span {(p : ℤ)})

theorem place_ne_bot : place τ ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨p, prime_mem τ, by simp [hp.out.ne_zero]⟩

variable [Algebra.IsAlgebraic ℚ K] {τ} {x : K}

theorem exists_frac (l : ‖τ x‖ ≤ 1) : ∃ m ∈ place τ, ∃ a : 𝓞 K, x * (1 - m) = a := by
  suffices h : ∀ (F : Type) [Field F] [NumberField F] (τ : F →ₐ[ℚ] PadicAlgCl p) (x : F), ‖τ x‖ ≤ 1 →
      ∃ m ∈ place τ, ∃ a : 𝓞 F, x * (1 - m) = a by
    let F := IntermediateField.adjoin ℚ {x}
    have : NumberField F := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
    obtain ⟨m, k, a, e⟩ := h F (τ.comp F.val) (IntermediateField.AdjoinSimple.gen ℚ x) l
    exact ⟨algebraMap _ _ m, k, algebraMap _ _ a, congrArg Subtype.val e⟩
  intro F _ _ τ x l
  obtain ⟨b, n, a, e⟩ : ∃ b ∉ place τ, ∃ a : 𝓞 F, x * b = a := by
    obtain ⟨a, b, e | e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨place τ, inferInstance, place_ne_bot τ⟩ x
    · exact ⟨b, b.2, a, e⟩
    refine ⟨a, fun m => b.2 (mem_place.2 ?_), b, e⟩
    simpa [← e] using (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt (mem_place.1 m)
  obtain ⟨c, m, k, f⟩ := Ideal.IsMaximal.exists_inv inferInstance n
  replace f : (c * b + m : F) = 1 := congrArg Subtype.val f
  exact ⟨m, k, a * c, by push_cast; linear_combination c * e - x * f⟩

theorem mem_closure_int {y} (m : y ∈ closure (range τ)) (l : ‖y‖ ≤ 1) : y ∈ closure (range fun a : 𝓞 K => τ a) := by
  refine closure_minimal ?_ isClosed_closure ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).inter_closure ⟨by simpa, m⟩)
  rintro _ ⟨l, x, rfl⟩
  obtain ⟨m, k, a, e⟩ := exists_frac (mem_closedBall_zero_iff.1 l)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => τ x * (1 - τ m ^ n))
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_place.1 k)).const_sub 1).const_mul (τ x))
    (.of_forall fun n => ⟨a * ∑ i ∈ .range n, m ^ i, ?_⟩)
  simp [← e, mul_assoc, mul_neg_geom_sum]

end

variable (ι : Qbar →ₐ[ℚ] PadicAlgCl p)

theorem exists_root {f : Qbar[X]} {d : ℕ} (m : IsMonicOfDegree f d) {y} {ε : ℝ} (pos : 0 < ε) (l : ‖f.eval₂ ι.toRingHom y‖ < ε ^ d) :
    ∃ x ∈ f.roots, ‖y - ι x‖ < ε := by
  contrapose! l
  have s := IsAlgClosed.splits f
  rw [s.eq_prod_roots_of_monic m.monic, eval₂_multiset_prod, ← normHom_apply, map_multiset_prod, ← m.natDegree_eq, s.natDegree_eq_card_roots]
  simpa using Multiset.prod_map_le_prod_map₀ (fun _ => ε) _ (fun _ _ => pos.le) l

theorem denseRange : DenseRange ι := Metric.denseRange_iff.2 fun y ε pos => by
  have z := minpoly.aeval ℚ_[p] y
  rw [(minpoly.monic (Algebra.IsIntegral.isIntegral y)).as_sum, Finset.sum_range] at z
  generalize (minpoly ℚ_[p] y).natDegree = d at z
  obtain ⟨c, l⟩ := (DenseRange.piMap fun _ : Fin d => Padic.denseRange_ratCast p).exists_mem_open
    (s := {c | ‖y ^ d + ∑ i : Fin d, c i • y ^ i.1‖ < ε ^ d}) (isOpen_lt (by fun_prop) continuous_const)
    ⟨fun i => (minpoly ℚ_[p] y).coeff i, by simp_all [Algebra.smul_def]⟩
  have small := degree_sum_fin_lt fun i => (c i : Qbar)
  obtain ⟨x, -, k⟩ := exists_root ι (d := d) ⟨(natDegree_add_eq_left_of_degree_lt (by simpa using small)).trans (natDegree_X_pow d), monic_X_pow_add small⟩
    (y := y) pos (by simpa [eval₂_finsetSum, Algebra.smul_def] using l)
  exact ⟨x, by rwa [dist_eq_norm]⟩

theorem _root_.QuaternionForms.Weil.restrict_injective : Function.Injective (PadicAbsoluteGaloisGroup.restrict ι) := fun σ τ e =>
  have c (σ : PadicAbsoluteGaloisGroup p) := (AddMonoidHomClass.isometry_of_norm σ σ.norm_apply).continuous
  DFunLike.coe_injective ((denseRange ι).equalizer (c σ) (c τ) (funext fun x => by simpa using congr(ι ($e x))))

theorem _root_.QuaternionForms.Weil.continuous_restrict : Continuous (PadicAbsoluteGaloisGroup.restrict ι) := by
  let _ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have c : Continuous fun σ : GalQ => ⇑σ := continuous_pi fun x => continuous_discrete_rng.2 (GalQ.isOpen_apply x)
  refine continuous_of_continuousAt_one _ ((c.isClosedEmbedding DFunLike.coe_injective).continuousAt_iff.2 (continuousAt_pi.2 fun x => ?_))
  refine tendsto_const_nhds.congr' (((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (ι x)).eventually_mem (one_mem _)).mono fun σ e => ι.injective ?_)
  simpa using e.symm

variable {ι} in
theorem mem_range {g : GalQ} (h : ∀ x ∈ place ι, ‖ι (g x)‖ < 1) : g ∈ (PadicAbsoluteGaloisGroup.restrict ι).range := by
  let v (τ : Qbar →ₐ[ℚ] PadicAlgCl p) := (NormedField.toAbsoluteValue _).comp τ.injective
  obtain ⟨c, -, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 <| AbsoluteValue.isEquiv_of_lt_one_imp (v := v ι) (w := v (ι.comp g))
    ⟨p, by simp [hp.out.ne_zero], (prime_mem ι).ne⟩ fun x (l : ‖ι x‖ < 1) => by
      obtain ⟨m, k, a, e⟩ := exists_frac l.le
      have one {y : PadicAlgCl p} (l : ‖y‖ < 1) : ‖1 - y‖ = 1 := by
        simpa [sub_eq_add_neg, l.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := 1) (y := -y) (by simp [l.ne'])
      change ‖ι (g x)‖ < 1
      simpa [← e, one (h m k)] using h a (by simpa [mem_place, ← e, one k])
  replace e x : ‖ι x‖ ^ c = ‖ι (g x)‖ := congrFun e x
  obtain rfl : c = 1 := (Real.rpow_right_inj (by simp [hp.out.ne_zero]) (norm_prime_lt (p := p)).ne).1 (by simpa using e p)
  let _ := NormedField.induced _ _ ι ι.injective
  have u := (AddMonoidHomClass.isometry_of_norm ι fun _ => rfl).isUniformInducing
  let f := (algebraMap _ ℂ_[p]).comp (ι.comp g.toAlgHom).toRingHom
  have k := (AddMonoidHomClass.isometry_of_norm f fun x => show _ = ‖ι x‖ by simp [f, ← e]).uniformContinuous
  let s := IsDenseInducing.extendRingHom (i := ι.toRingHom) u (denseRange ι) k
  have ext x : s (ι x) = f x := uniformly_extend_of_ind u (denseRange ι) k x
  have c : Continuous s := (uniformContinuous_uniformly_extend u (denseRange ι) k).continuous
  let σ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := ⟨s, congrFun ((Padic.denseRange_ratCast p).equalizer (c.comp (continuous_algebraMap ..))
    (continuous_algebraMap ..) (by ext; simp))⟩
  refine ⟨σ.restrictNormal' _, AlgEquiv.ext fun x => ι.injective ((algebraMap _ ℂ_[p]).injective ?_)⟩
  exact (congrArg _ (PadicAbsoluteGaloisGroup.restrict_apply ..)).trans ((σ.restrictNormal_commutes _ _).trans (ext x))

def res : WeilGroup p →* GalQ := (PadicAbsoluteGaloisGroup.restrict ι).comp WeilGroup.gal

@[simp] theorem res_apply (w x) : ι (res ι w x) = WeilGroup.gal w (ι x) := PadicAbsoluteGaloisGroup.restrict_apply ..

@[fun_prop] theorem continuous_res : Continuous (res ι) := (continuous_restrict ι).comp continuous_subtype_val.fst

theorem restrict_comp (g : GalQ) (σ) : PadicAbsoluteGaloisGroup.restrict (ι.comp g) σ = g⁻¹ * PadicAbsoluteGaloisGroup.restrict ι σ * g := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact AlgEquiv.ext fun x => ι.injective ((PadicAbsoluteGaloisGroup.restrict_apply (ι.comp g) σ x).trans (PadicAbsoluteGaloisGroup.restrict_apply ι ..).symm)

@[simp] theorem coe_smul (g : GalQ) (x : 𝓞 Qbar) : algebraMap _ Qbar (g • x) = g x := rfl

theorem res_smul {w} {j : ℕ} (d : WeilGroup.deg w = j) (x) : res ι w • x - x ^ p ^ j ∈ place ι := by
  obtain ⟨a, b, e, l⟩ := w.2
  obtain rfl : a = j + b := by have := d.symm.trans e; omega
  have : CharP (𝓞 Qbar ⧸ place ι) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (prime_mem ι))
  refine Ideal.Quotient.eq.1 (iterateFrobenius_inj _ p b ?_)
  simp only [iterateFrobenius_def, ← map_pow, Ideal.Quotient.eq]
  simpa [mem_place, pow_add, pow_mul, show w.1.1 = WeilGroup.gal w from rfl] using l _ (norm_le_one ι x)

theorem exists_res_iff {g : GalQ} {j : ℕ} : (∃ w, WeilGroup.deg w = j ∧ res ι w = g) ↔ ∀ x, g • x - x ^ p ^ j ∈ place ι := by
  refine ⟨fun ⟨w, d, e⟩ => e ▸ res_smul ι d, fun h => ?_⟩
  obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.1 <| mem_range (ι := ι) (g := g) fun x m => by
    simpa using mem_place.1 ((Submodule.sub_mem_iff_left _ (Ideal.pow_mem_of_mem _ m _ (pow_pos hp.out.pos j))).1 (h x))
  suffices (σ, .ofAdd (j : ℤ)) ∈ WeilGroup p from ⟨⟨_, this⟩, rfl, rfl⟩
  have c : IsClosed {y | ‖σ y - y ^ p ^ j‖ < 1} := by
    simpa [preimage] using (IsUltrametricDist.isClosed_ball 0 1).preimage
      ((AddMonoidHomClass.isometry_of_norm σ σ.norm_apply).continuous.sub (continuous_pow (p ^ j)))
  have := closure_minimal (s := range fun a : 𝓞 Qbar => ι a) (range_subset_iff.2 fun x => by simpa [mem_place] using h x) c
  exact ⟨j, 0, by simp, fun y l => by simpa using this (mem_closure_int (τ := ι) (denseRange ι y) l)⟩

end QuaternionForms.Weil.Numbers
