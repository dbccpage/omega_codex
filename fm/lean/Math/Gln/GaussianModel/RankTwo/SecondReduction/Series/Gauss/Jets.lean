import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToFibres
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Basic

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Polynomial Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] {κ κ' α : Type} [Finite κ] [Finite κ'] {a t : τ → Qbar}

theorem hasMap_raise {L : Lin} (𝒜 : Acts Q R L) (P : Class L) (n : ℕ) : P.HasMap (𝒜.raise κ κ' n) := 𝒜.hasMap_op _ _ fun k' k => by
  have e : Space.part (.monomials Q κ) (.monomials Q κ') (operMatrix _ _ fun i p => X ^ Q.len n i * p) k' k =
      fun _ => if Finite.equivFin κ' k' = n + Finite.equivFin κ k then 1 else 0 := funext fun i => Matrix.ext fun u v => by
    have r {κ : Type} [Finite κ] (p w) : p = (Space.monomials Q κ).emb i w ↔ w = finProdFinEquiv (Finite.equivFin κ p.1, p.2) :=
      eq_comm.trans (Equiv.eq_symm_apply (finProdFinEquiv.symm.trans ((Finite.equivFin κ).symm.prodCongr (.refl _)))).symm
    have d (j l : ℕ) : u + Q i * j = n * Q i + (v + Q i * l) ↔ j = n + l ∧ u = v := ⟨fun h => by
      obtain rfl : j = n + l := by have := u.2; have := v.2; apply le_antisymm <;> by_contra! <;> nlinarith
      exact ⟨rfl, Fin.ext (by linarith)⟩, by grind⟩
    simp only [Space.part, r]; simp [ite_and, operMatrix, ← pow_add, Q.len_nat, d]; split <;> simp [Matrix.one_apply]
  rw [e]; split_ifs <;> simp [𝒜.act_one]

variable [Q.Linear] {K : Lin} [Tensor K] [ValuedField K] (𝒜 : Ordinary Q R K) {E : SubField K}

theorem isPart_adjoin (f : 𝒜.sites.Finite) (h : IsPart E) (i : t ∈ integralFunctions₂ R) : IsPart (adjoin 𝒜.toActs E t) := by
  have m (k : ℤ) : (fun j => k * t j) ∈ integralFunctions₂ R := mul_mem (intCast_mem _ k) i
  convert h.sup (.gen fun p : ℕ × ℤ × ℚ => ⟨_, f, on_kernelAt (κ := Fin p.1) 𝒜 (m p.2.1) p.2.2⟩)
  exact le_antisymm (sInf_le ⟨le_sup_left, fun κ _ k => kernelAt_mem (m k) (SubField.closed _) fun n ε =>
    SubField.sup_right (SubField.gen_le.1 le_rfl ((n, k, ε) : ℕ × ℤ × ℚ))⟩) (sup_le (le_adjoin _ _ _) (SubField.gen_le.2 fun _ => kernelAt_adjoin _ _ _ _ _))

theorem cond_eq {m s} (h : IsMonic R Q m s) {Y} (o : On 𝒜.sitesᶜ Y) : 𝒜.cond κ m Y = (𝒜.rem κ m).ker ⊔ Y.pow κ :=
  le_antisymm (fun x w => Lin.Sub.mem_sup.2 ⟨_, by simp [𝒜.rem_rem h h (.of_forall fun _ => dvd_rfl)], _, Lin.Map.mem_preimage.1 w, sub_add_cancel x _⟩)
    (sup_le (Lin.Map.preimage_mono _ bot_le) fun _ w => Lin.Map.mem_preimage.2 (𝒜.oper_mem h.rem (𝒜.stable o) w))

theorem red_kernelAt (h : a ∈ integralFunctions₂ R) (ε) : ValuedField.red (kernelAt κ 𝒜.toActs a ε) = kernelAt κ 𝒜.res a ε :=
  eq_of_le_of_rk_le (by simpa [kernelAt, Acts.rem] using red_le_preimage (𝒜.red_oper (κ := κ) (κ' := κ) (isMonic_at (Q := Q) h ε).rem) (Z := ⊥) le_rfl)
    (by rw [Spec.rk_eq, rk_kernelAt h, rk_kernelAt h])

variable {𝒜}

theorem jets_mem [Infinite α] {x : Row α 𝒜} (e : ∀ k, ∃ n : ℤ, x.pt k = fun i => n * t i) {A σ} (h : x.HasJets A σ) (a : ∀ k, E (A k)) {m : ℝ}
    (z : 0 ≤ m) (fit : m ≤ Nat.card κ) : (adjoin 𝒜.toActs E t).fibres (x.jets κ A m) := by
  have f : ∃ᶠ D in heavy α, ∃ n : ℕ, mass D / 2 = n := frequently_bind.2 <| frequently_atTop.2 fun M =>
    ⟨2 * ⌈M⌉₊, by linarith [Nat.le_ceil M, Nat.cast_nonneg (α := ℝ) ⌈M⌉₊], have := fine_neBot (α := α) (M := 2 * ⌈M⌉₊) (by positivity)
      Eventually.frequently (eventually_bind.2 (.of_forall fun _ => eventually_principal.2 fun _ h => ⟨⌈M⌉₊, by simp [h.2]⟩))⟩
  refine ((adjoin 𝒜.toActs E t).fibres.closed κ).mem_of_frequently_of_tendsto (f.mono fun D ⟨n, r⟩ => ?_) (h.tendsto z fit)
  rw [r]
  refine (hasMap_raise _ _ n).preimage (Class.sup _ (SubField.fibres_red (Class.finsetInf _ fun k _ => ?_)) ?_)
  · obtain ⟨n, e⟩ := e k
    erw [cond_eq 𝒜 (isMonic_at (mem_integers_iff_forall_short_pow.2 fun _ => x.powers k) _) (h.on k), e]
    exact Class.sup _ (kernelAt_adjoin _ E t n _) (Class.pow _ (le_adjoin _ _ _ (a k)))
  · have := SubField.fibres_red (kernelAt_adjoin (κ := Fin ⌈mass D⌉₊) 𝒜.toActs E t 0 (n + m))
    simp only [Int.cast_zero, zero_mul] at this
    rw [red_kernelAt 𝒜 (a := fun _ => 0) (zero_mem _)] at this
    simpa [kernelAt, Acts.deep, Acts.cut_eq] using this

end RankTwoForms.Integers.Gauss
