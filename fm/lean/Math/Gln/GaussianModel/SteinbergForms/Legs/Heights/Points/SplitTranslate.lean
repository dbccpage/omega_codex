import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.Basic

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Topology Theta Maass
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place Idele Adele pnorm primeIdele integral ev uniformiser)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem div_prime_mem {v : Place K} {x : 𝓞 K} (h : x ∈ v.asIdeal) : algebraMap K _ x * (primeIdele v)⁻¹.1 ∈ integral K := fun w => by
  rw [map_mul, map_units_inv, norm_mul, norm_inv]
  refine mul_inv_le_one_of_le₀ ?_ (norm_nonneg _)
  obtain rfl | n := eq_or_ne w v
  swap; · rw [GaussianFoundations.Ideles.ev_primeIdele_ne n, norm_one]; exact GaussianFoundations.Ideles.algebraMap_mem_integral x w
  rw [GaussianFoundations.Ideles.norm_ev_primeIdele]; exact norm_le_of_mem h

theorem mul_prime_mem {v : Place K} {x : K} (h : ∀ y ∈ v.asIdeal, ∃ z : 𝓞 K, x * y = z) : algebraMap K _ x * (primeIdele v).1 ∈ integral K := fun w => by
  have key {y} (m : y ∈ v.asIdeal) : ‖ev w (algebraMap K _ x) * algebraMap K _ y‖ ≤ 1 := by
    obtain ⟨z, e⟩ := h y m
    rw [← GaussianFoundations.Ideles.ev_algebraMap, ← map_mul, ← map_mul, e]; exact GaussianFoundations.Ideles.algebraMap_mem_integral z w
  rw [map_mul]
  obtain rfl | n := eq_or_ne w v
  · rw [GaussianFoundations.Ideles.ev_primeIdele]; exact key ((w.intValuation_lt_one_iff_mem _).1 (by rw [GaussianFoundations.Ideles.intValuation_uniformiser]; decide))
  obtain ⟨y, m, z⟩ := SetLike.not_le_iff_exists.1 fun l => n (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l).symm)
  have one : ‖algebraMap K (w.adicCompletion K) y‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem K w y).2 z
  simpa only [GaussianFoundations.Ideles.ev_primeIdele_ne n, norm_mul, one, mul_one] using key m

variable [Datum] {α : Type} [Finite α] {s : Set Col} {w δ : ℝ} {x : CM.Special} {σ : x.K →+* Qbar} {B : Matrix Ix Ix Qbar} {χ : Col → x.K →+* Qbar}

theorem Eigenframe.eventually_splits (E : Eigenframe s x σ B χ) (g) (a : α → D × ℝ) : ∀ᶠ P in Prime.large, pnorm (P.under σ) = P.p → ∀ Q, P.Has Q →
    ∀ t u X, At s (x.idele t * g) a w u δ X → X.frame = B → ∃ Y, At s (x.idele (t / primeIdele (P.under σ)) * g) a w u δ Y ∧ Problem.Splits Q long Y X := by
  obtain ⟨N, fine⟩ := exists_fine g a
  obtain ⟨l, l0, den⟩ := exists_smul_adele x.incl
  have den {z} (m : z ∈ integral x.K) : (N * l) • adele x.incl.toRingHom z ∈ Adelic.multiples D ∅ N := by
    simpa only [mul_one, mul_smul] using (smul_mem_multiples fine.pos.ne').2 (den z m)
  filter_upwards [eventually_lt N, eventually_lt (N * l), eventually_under_inj σ, eventually_idempotent σ] with P lt lt' inj idem deg Q has t u X A frame
  have cop := (Nat.coprime_of_lt_prime (mul_ne_zero fine.pos.ne' l0) lt' P.p.2).symm
  have mem : (P.p.1 : 𝓞 x.K) ∈ (P.under σ).asIdeal := by simpa using P.mem
  rw [← has.p_eq] at lt cop deg idem mem
  have val (t : Idele x.K) : (x.idele t).1 = adele x.incl.toRingHom t.1 := rfl
  obtain ⟨Y, e, A', h⟩ := A.exists_neighbour (k := x.idele (primeIdele (P.under σ))⁻¹) fine lt (by
    have z : ((N * l : ℕ) : x.K) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero fine.pos.ne' l0)
    generalize N * l = j at den cop z
    convert den (z := algebraMap x.K _ (j : x.K)⁻¹ * ((primeIdele (P.under σ)).1 - 1)) fun v => ?_ using 1
    · rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap x.K _), ← map_mul, mul_inv_cancel₀ z, map_inv, inv_inv, val]; simp only [map_one, one_mul, map_sub]
    obtain rfl | n := eq_or_ne v (P.under σ)
    swap; · simp [GaussianFoundations.Ideles.ev_primeIdele_ne n]
    have one : ‖algebraMap x.K ((P.under σ).adicCompletion x.K) (j : 𝓞 x.K)‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem _ _ _).2 fun m =>
      (P.under σ).isPrime.notMem_of_isCoprime_of_mem cop.cast m mem
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast (algebraMap (𝓞 x.K) _)] at one
    rw [map_mul, norm_mul, GaussianFoundations.Ideles.ev_algebraMap, map_inv₀, norm_inv, one, inv_one, one_mul, sub_eq_add_neg, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp [Nat.cast_inv_le_one]))
    (by rw [val, realMat_adele_congr x.incl (z := 1), map_one, map_one]; rw [map_one]; exact GaussianFoundations.Ideles.arch_eq_one_iff.2 (by simp)) (by simp [deg]) X.injective
  rw [← map_mul, ← div_eq_mul_inv] at A'
  have limit (t t' : Idele x.K) (c d : ℚ) (h : ∀ e : 𝓞 x.K, 1 - e ∈ (P.under σ).asIdeal → (∀ y ∈ (P.under σ).asIdeal, (Q.p : 𝓞 x.K) ∣ e * y) →
      algebraMap x.K _ (c * e + d * (1 - e)) * (t' / t).1 ∈ integral x.K) : IsLimit Q X.A (lattice (x.idele t * g)) (lattice (x.idele t' * g)) (X.diag long c d) := fun k => by
    obtain ⟨j, j0, small⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun i : Ix × Ix × Ix => ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one Q.v_lt).const_mul
      (Q.v (B i.1 i.2.1 * (c - d) * B⁻¹ i.2.1 i.2.2))).eventually_le_const (u := Q.v Q.p ^ k) (by simp [pos_iff_ne_zero, Q.prime.ne_zero]))).exists
    obtain ⟨e, one, ⟨r, dvd⟩, two⟩ := idem j
    obtain ⟨φ, map, mat⟩ := E.hom (c * e + d * (1 - e))
    rw [A.torus]
    refine ⟨φ, fine.leAt cop map ?_, fun i i' => ?_⟩
    · convert den (h e one two) using 2
      rw [← map_inv, val, val, div_eq_mul_inv, Units.val_mul, ← mul_assoc, mul_comm _ t⁻¹.1, map_mul, map_mul, adele_algebraMap, mul_assoc]; rfl
    have near (τ : x.K →+* Qbar) : Q.v (τ e - if τ = σ then 1 else 0) ≤ Q.v Q.p ^ j := by
      have le : Q.v (τ e) * Q.v (1 - τ e) ≤ Q.v Q.p ^ j := by
        have := mul_le_of_le_one_right' (a := Q.v Q.p ^ j) (Q.v_le_of_isIntegral (Ordinary.isIntegral_map τ r))
        refine le_of_eq_of_le ?_ this; simpa using congr(Q.v (τ $dvd))
      split_ifs with q
      · have := Q.v.map_one_sub_of_lt (Ordinary.mem_under.1 (has.under_eq σ ▸ one))
        simp at this; rwa [q, this, one_mul, Q.v.map_sub_swap, ← q] at le
      obtain ⟨y, m, z⟩ := SetLike.not_le_iff_exists.1 fun l => q (inj (deg.trans has.p_eq) τ
        (IsDedekindDomain.HeightOneSpectrum.ext ((P.under σ).isMaximal.eq_of_le (P.under τ).isPrime.ne_top l).symm))
      have := ((P.under τ).isPrime.mem_or_mem (Ideal.mem_of_dvd _ (two y m) (by simpa [has.p_eq] using P.mem))).resolve_right z
      rwa [Q.v.map_one_sub_of_lt (Ordinary.mem_under.1 (has.under_eq τ ▸ this)), mul_one, ← sub_zero (τ e)] at le
    rw [← Matrix.sub_apply, ← mul_nonsing_inv_cancel_right B φ.mat ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (frame ▸ X.injective))), mat,
      Problem.diag, frame, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, mul_apply]
    refine Q.v.map_sum_le fun l _ => le_trans ?_ (small (i, l, i'))
    grw [← near (χ l.1), ← map_mul]
    refine (congrArg Q.v ?_).le
    by_cases q : l.1 = column <;> simp only [mul_diagonal, E.eq_iff, mem_long, q] <;> simp <;> ring
  refine ⟨Y, A', h, e, ?_, ?_, ?_⟩ <;> simp only [A.lattice, A'.lattice]
  · simpa using limit t t 1 0 fun e _ _ => by simpa using GaussianFoundations.Ideles.algebraMap_mem_integral e
  · simpa only [Rat.cast_natCast, Rat.cast_one] using
      limit t (t / primeIdele (P.under σ)) Q.p 1 fun e m _ => by simpa using div_prime_mem (add_mem (Ideal.mul_mem_right e _ mem) m)
  convert limit (t / primeIdele (P.under σ)) t (Q.p : ℚ)⁻¹ 1 fun e _ h => ?_ <;> try simp; done
  rw [div_div_cancel]
  refine mul_prime_mem fun y m => (h y m).elim fun z q => ⟨z + (1 - e) * y, ?_⟩
  have q : (e * y : x.K) = Q.p * z := by simpa using congrArg (algebraMap _ x.K) q
  simp [add_mul, mul_assoc, q, Q.prime.ne_zero]

theorem Eigenframe.exists_specialises (E : Eigenframe s x σ B χ) (g) (a : α → D × ℝ) (m : δ ∈ Set.Ioo 0 1) :
    ∃ h > 0, ∀ᶠ P in Prime.large, pnorm (P.under σ) = P.p → ∀ Q, P.Has Q → ∀ t u X, At s (x.idele t * g) a w u δ X → X.frame = B →
      ∃ Y, At s (x.idele (t / primeIdele (P.under σ)) * g) a w u δ Y ∧ Y.frame = B ∧ Problem.Specialises Q (.id _) Y X (h * modulus (x.idele t * g) / u) δ := by
  obtain ⟨h, small, h0⟩ := ((eventually_all.2 fun j => eventually_imp_distrib_left.2 fun p : 0 < (a j).2 =>
    (Ioo_mem_nhdsGT (mul_pos m.1 p) : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo 0 _)).and self_mem_nhdsWithin).exists
  refine ⟨h, h0, (E.eventually_splits g a).mono fun P k deg Q has t u X A e => (k deg Q has t u X A e).imp fun Y ⟨A', k⟩ => ⟨A', k.frame.trans e, ?_⟩⟩
  have p := modulus_pos (x.idele t * g)
  have := A.u_pos
  refine k.specialises m.1 m.2.le (inv_pos.2 p) (fun i m => by rw [A.weight, ite_eq_left (mem_long.1 m)]) fun j o => ?_
  rw [A.order] at o ⊢
  rw [div_inv_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]; gcongr; exact (small j ((div_pos_iff_of_pos_right this).1 o)).2

theorem precedes_mixed {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (a : α → D × ℝ) {g} (p : 0 < w) (f : g ∈ fits s) :
    Precedes W (conf W w a s g 1) (fun 𝔭 => conf W w a s ((Special.std.idele (primeIdele 𝔭))⁻¹ * g) 1) fun P 𝔭 => P.under (type s column) = 𝔭 ∧ pnorm 𝔭 = P.p := by
  obtain ⟨C, b⟩ := exists_bounded (polarised s 1 1) p (a · |>.2)
  refine precedes W b fun δ m => ?_
  obtain ⟨u, X, A, e⟩ := exists_at f 1 a p m.1
  obtain ⟨h, h0, k⟩ := (eigenframe_std s).exists_specialises (w := w) g a m
  refine ⟨u, X, A, e, _, div_pos (mul_pos h0 (modulus_pos g)) A.u_pos, k.mono ?_⟩
  rintro P k _ ⟨rfl, deg⟩
  obtain ⟨Q, has⟩ := P.exists_has
  obtain ⟨Y, A', e, k⟩ := k deg Q has 1 u X (by rwa [map_one, one_mul]) e
  rw [one_div, map_inv, ← one_mul u] at A'
  exact ⟨Q, Y, 1, has, A'.gives W b (B := 1) (.inl e), by rwa [map_one, one_mul] at k⟩

end SteinbergForms.Legs.Heights
