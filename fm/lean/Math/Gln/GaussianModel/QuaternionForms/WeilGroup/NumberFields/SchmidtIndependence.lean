import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations.Motives NumberField Filter Topology Set Polynomial
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {ι : Qbar →ₐ[ℚ] PadicAlgCl p} {σ τ τ' : GalQ} {t : Qbar}

abbrev decomp (ι : Qbar →ₐ[ℚ] PadicAlgCl p) : Subgroup GalQ := (PadicAbsoluteGaloisGroup.restrict ι).range

theorem norm_decomp (m : σ ∈ decomp ι) (x) : ‖ι (σ x)‖ = ‖ι x‖ := by obtain ⟨σ, rfl⟩ := m; simp

theorem res_mem (w) : res ι w ∈ decomp ι := ⟨_, rfl⟩

theorem mem_decomp_comp {g : GalQ} : σ ∈ decomp (ι.comp g) ↔ g * σ * g⁻¹ ∈ decomp ι := by
  simp [restrict_comp, mul_assoc g⁻¹, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

theorem exists_split (m : τ ∈ decomp ι) (d : ℕ) : ∃ ε > 0, ∀ f : Qbar[X], IsMonicOfDegree f d → (∀ x ∈ f.roots, τ x ∈ f.roots) →
    (∀ i : Fin d, ∃ x ∈ f.roots, ‖ι i.1 - ι x‖ < ε) → ∀ x ∈ f.roots, τ x = x := by
  classical
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j : Fin d, i ≠ j → ε < ‖ι i.1 - ι j.1‖ := by
    simp only [eventually_all]; exact fun i j n => eventually_lt_nhds (by simpa [sub_eq_zero, Fin.val_inj])
  obtain ⟨ε, pos, far⟩ := this.exists_gt
  refine ⟨ε, pos, fun f monic stable near => ?_⟩
  have eq {i j : Fin d} {y} (a : ‖ι i.1 - y‖ < ε) (b : ‖ι j.1 - y‖ < ε) : i = j := by_contra fun n => (far i j n).not_gt (by
    rw [← dist_eq_norm] at a b ⊢; exact (dist_triangle_max _ y _).trans_lt (max_lt a (by rwa [dist_comm])))
  choose β root near using near
  have onto : Finset.univ.image β = f.roots.toFinset := Finset.eq_of_subset_of_card_le (by simpa only [Finset.image_subset_iff, Multiset.mem_toFinset] using fun i _ => root i) (by
    rw [Finset.card_image_of_injective (f := β) _ fun i j e => eq (near i) (e ▸ near j)]
    simpa [monic.natDegree_eq] using f.roots.toFinset_card_le.trans f.card_roots')
  replace onto x (k : x ∈ f.roots) : ∃ i, β i = x := by simpa using onto.ge (Multiset.mem_toFinset.2 k)
  intro x k
  obtain ⟨j, e⟩ := onto _ (stable x k)
  obtain ⟨i, rfl⟩ := onto x k
  rw [← e, eq (near j) (j := i) (lt_of_eq_of_lt (by simpa [e] using norm_decomp m (i.1 - β i)) (near i))]

theorem exists_far (l : ‖ι t‖ < 1) (q : ℕ) : ∃ n : ℕ, ‖ι (t ^ n / q)‖ < 1 := by
  simpa using (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).div_const (q : PadicAlgCl p)).norm.eventually_lt_const (u := 1) (by simp)).exists

theorem one_lt_far (l : 1 ≤ ‖ι t‖) (n : ℕ) : 1 < ‖ι (t ^ n / p)‖ := by
  simpa using (one_lt_div (by simp [hp.out.ne_zero])).2 ((norm_prime_lt (p := p)).trans_le (one_le_pow₀ (n := n) l))

theorem eq_one_of_three {κ κ' : Qbar →ₐ[ℚ] PadicAlgCl q} (m : σ ∈ decomp ι) (m₁ : τ ∈ decomp κ) (m₂ : τ' ∈ decomp κ') (l : ‖ι t‖ < 1)
    (l₁ : 1 ≤ ‖κ t‖) (l₂ : 1 ≤ ‖κ' t‖) (e₁ : τ t = t) (e₂ : τ' t = t) (fix : ∀ x, τ x = x → τ' x = x → σ x = x) : σ = 1 := by
  obtain ⟨t, l, l₁, l₂, e₁, e₂⟩ : ∃ t, ‖ι t‖ < 1 ∧ 1 < ‖κ t‖ ∧ 1 < ‖κ' t‖ ∧ τ t = t ∧ τ' t = t :=
    let ⟨n, l⟩ := exists_far l q; ⟨_, l, one_lt_far l₁ n, one_lt_far l₂ n, by simp [e₁], by simp [e₂]⟩
  refine AlgEquiv.ext fun α => by_contra fun ne => ?_
  let f := (minpoly ℚ α).map (algebraMap ℚ Qbar)
  obtain ⟨d, hf⟩ : ∃ d, IsMonicOfDegree f d := ⟨_, rfl, (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _⟩
  let g : Qbar[X] := ∏ i : Fin d, (X - C (i.1 : Qbar))
  have hg : IsMonicOfDegree g d := ⟨(natDegree_finsetProd_X_sub_C_eq_card ..).trans (by simp), monic_prod_X_sub_C ..⟩
  let P (n : ℕ) := g + C (1 + t ^ n)⁻¹ * (f - g)
  have monic n : IsMonicOfDegree (P n) d := hg.add_right ((natDegree_C_mul_le ..).trans_lt (hf.natDegree_sub_lt
    (by simpa [← hf.natDegree_eq, f] using (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) α)).ne') hg))
  have near {r} [Fact r.Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl r) (a x : Qbar) (T : Tendsto (fun n : ℕ => (1 + ι t ^ n)⁻¹) atTop (𝓝 (ι a)))
      (z : g.eval x + a * (f.eval x - g.eval x) = 0) {ε} (pos : 0 < ε) : ∀ᶠ n in atTop, ∃ y ∈ (P n).roots, ‖ι x - ι y‖ < ε :=
    (((T.mul_const (ι (f.eval x - g.eval x))).const_add (ι (g.eval x))).norm.eventually_lt_const (u := ε ^ d)
      (by rw [← map_mul, ← map_add, z]; simp [pos])).mono fun n l => exists_root ι (monic n) pos (by
        erw [eval₂_at_apply]; simpa [P] using l)
  have split {κ : Qbar →ₐ[ℚ] PadicAlgCl q} {τ} (m : τ ∈ decomp κ) (l : 1 < ‖κ t‖) (e : τ t = t) : ∀ᶠ n in atTop, ∀ x ∈ (P n).roots, τ x = x := by
    obtain ⟨ε, pos, h⟩ := exists_split m d
    have T := tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded 1).comp (tendsto_norm_atTop_iff_cobounded (f := (κ t ^ ·)).1
      (by simpa using tendsto_pow_atTop_atTop_of_one_lt l)))
    refine (eventually_all.2 fun i : Fin d => near κ 0 i.1 (by simpa using! T)
      (by simp [g, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]) pos).mono fun n => h _ (monic n) fun x => ?_
    simp only [mem_roots (monic n).ne_zero]
    exact fun z => by simpa [P, f, g, eval_prod, e, aeval_algHom_apply] using congrArg τ z
  obtain ⟨n, ⟨β, root, l⟩, a, b⟩ := ((near ι 1 α (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).const_add 1).inv₀ (by simp))
    (by simp [f]) (dist_pos.2 (ι.injective.ne ne))).and ((split m₁ l₁ e₁).and (split m₂ l₂ e₂))).exists
  refine (dist_triangle_max (ι (σ α)) (ι β) (ι α)).not_gt (max_lt (lt_of_eq_of_lt ?_ l) (by rwa [dist_eq_norm']))
  simpa [fix β (a β root) (b β root), dist_eq_norm] using norm_decomp m (α - β)

theorem exists_pow_fix (σ : GalQ) (t : Qbar) : ∃ n > 0, ∀ k, n ∣ k → (σ ^ k) t = t := by
  have := Subgroup.quotient_finite_of_isOpen (MulAction.stabilizer GalQ t) (GalQ.isOpen_apply t t)
  obtain ⟨n, pos, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (MulAction.stabilizer GalQ t).index_ne_zero_of_finite σ
  exact ⟨n, pos, fun _ ⟨k, e⟩ => by rw [e, pow_mul]; exact pow_mem m k⟩

theorem eq_one_of_ne {κ : Qbar →ₐ[ℚ] PadicAlgCl q} (ne : q ≠ p) (m : σ ∈ decomp ι) (k : σ ∈ decomp κ) : σ = 1 := by
  have : 1 ≤ ‖κ p‖ := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[q] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq.out hp.out).2 ne)]
  exact eq_one_of_three m k k (prime_mem ι) this this (by simp) (by simp) fun _ _ => id

theorem mem_of_conj {g : GalQ} (ne : σ ≠ 1) (m : σ ∈ decomp ι) (k : g * σ * g⁻¹ ∈ decomp ι) : g ∈ decomp ι := by
  refine mem_range fun t l => not_le.1 fun r => ne ?_
  rw [← mem_decomp_comp] at k
  obtain ⟨n, pos, e⟩ := exists_pow_fix σ t
  have norm {ι : Qbar →ₐ[ℚ] PadicAlgCl p} (m : σ ∈ decomp ι) : ‖ι (∏ i ∈ .range n, (σ ^ i) t)‖ = ‖ι t‖ ^ n := by
    simp only [map_prod, norm_prod, norm_decomp (pow_mem m _)]; simp
  have big := (one_le_pow₀ (n := n) r).trans_eq (norm k).symm
  have fix : σ (∏ i ∈ .range n, (σ ^ i) t) = ∏ i ∈ .range n, (σ ^ i) t := mul_right_cancel₀ (b := (t : Qbar)) (fun z => by norm_num [z] at r) (by
    have := Finset.prod_range_succ' (fun i => (σ ^ i) t) n
    rw [Finset.prod_range_succ, e n dvd_rfl] at this
    simpa [pow_succ'] using this.symm)
  exact eq_one_of_three m k k ((norm m).trans_lt (pow_lt_one₀ (norm_nonneg _) l pos.ne')) big big fix fix fun _ _ => id

theorem mem_of_products {g : GalQ} (m : σ ∈ decomp ι) (k : τ ∈ decomp (ι.comp g))
    (h : ∀ n > 0, σ ^ n ≠ 1 ∧ τ ^ n ≠ 1 ∧ ∃ κ : Qbar →ₐ[ℚ] PadicAlgCl p, σ ^ n * τ ^ n ∈ decomp κ) : g ∈ decomp ι := by
  refine mem_range fun t l => not_le.1 fun r => ?_
  obtain ⟨t, l, r⟩ : ∃ t, ‖ι t‖ < 1 ∧ 1 < ‖ι.comp g t‖ := let ⟨n, l⟩ := exists_far l p; ⟨_, l, one_lt_far (ι := ι.comp g) r n⟩
  obtain ⟨a, a₀, e₁⟩ := exists_pow_fix σ t
  obtain ⟨b, b₀, e₂⟩ := exists_pow_fix τ t
  obtain ⟨n₁, n₂, κ, c⟩ := h _ (mul_pos a₀ b₀)
  replace e₁ := e₁ (a * b) (by simp); replace e₂ := e₂ (a * b) (by simp)
  replace m := pow_mem m (a * b); replace k := pow_mem k (a * b)
  generalize σ ^ (a * b) = σ, τ ^ (a * b) = τ at *
  obtain u | u := le_total 1 ‖κ t‖
  · exact n₁ (eq_one_of_three m k c l r.le u e₂ (by simp [e₁, e₂]) (by simp +contextual))
  have ne : t ≠ 0 := by rintro rfl; norm_num at r
  have inv {ι : Qbar →ₐ[ℚ] PadicAlgCl p} (l : ‖ι t‖ ≤ 1) : 1 ≤ ‖ι t⁻¹‖ := by simpa [one_le_inv_iff₀, ne]
  exact n₂ (eq_one_of_three k m c (by simpa using inv_lt_one_of_one_lt₀ r) (inv l.le) (inv u) (by simp [e₁]) (by simp [e₁, e₂])
    fun x a b => σ.injective (b.trans a.symm))

end QuaternionForms.Weil.Numbers
