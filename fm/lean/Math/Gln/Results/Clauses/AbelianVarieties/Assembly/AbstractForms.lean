import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry NumberField Filter Matrix Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

structure Forms {F : Type} (α : F → System K) (n : F → ℕ) : Prop where
  pos (π) : 0 < n π
  card (π) : ∀ᶠ v in cofinite, (α π v).card = n π
  weight (π) : IsWeil (α π) 1 ∧ IsCompatible (α π) (n π) 1
  split (β : System K) (m : ℕ) : IsWeil β 1 → IsCompatible β m 1 → ∃ (r : ℕ) (π : Fin r → F), ∀ᶠ v in cofinite, β v = ∑ i, α (π i) v
  free (r r' : ℕ) (π : Fin r → F) (π' : Fin r' → F) : (∀ᶠ v in cofinite, ∑ i, α (π i) v = ∑ i, α (π' i) v) → r = r'

structure FormClauses {F : Type} (α : F → System K) (n : F → ℕ) : Prop where
  bijection : ∃ e : Quot (Pair.Isogenous (K := K) (k := ℂ)) ≃ Quot fun π π' : F => α π =ᶠ[cofinite] α π',
    ∀ P π, e (Quot.mk _ P) = Quot.mk _ π ↔ MatchesSystem P (α π)
  rank (P : Pair K ℂ) (π d) : MatchesSystem P (α π) → P.Index d → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (m d' : ℕ) (t : Rep K ℓ m),
    Constituent P.A (fun e => ψ (P.toImageField e)) d' t → m = n π ∧ d' = d
  dimension (P : Pair K ℂ) (π d) : MatchesSystem P (α π) → P.Index d →
    d ∣ n π ∧ ∃ g : ℕ, topologicalKrullDim P.A.X.left = g ∧ 2 * g = n π * d * Module.finrank ℚ P.E

variable {F : Type} {α : F → System K} {n : F → ℕ}

theorem Forms.terms_pos (hF : Forms α n) (π : F) {r : ℕ} (β : Fin r → System K) (h : ∀ᶠ v in cofinite, α π v = ∑ i, β i v) : 0 < r := by
  have := (MainClauses.IntegralRep.places K).infinite
  obtain ⟨v, h₁, h₂⟩ := (h.and (hF.card π)).exists
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := hF.pos π
    rw [← h₂, h₁] at this
    simp at this
  · exact hr

theorem Forms.form_of_pair (hF : Forms α n) (hC : CoreOver K) (P : Pair K ℂ) : ∃ π, MatchesSystem P (α π) := by
  obtain ⟨β, m, hβ, hw, hc⟩ := hC.system P
  obtain ⟨r, π, hπ⟩ := hF.split β m hw hc
  choose a Q γ hQ hγ using fun i => hC.generation (α (π i)) (n (π i)) (hF.weight (π i)).1 (hF.weight (π i)).2
  have hs : ∀ᶠ v in cofinite, ∑ _i : Fin 1, β v = ∑ j : Fin (∑ i, a i), γ (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 v := by
    filter_upwards [hπ, eventually_all.2 hγ] with v h₁ h₂
    rw [Fin.sum_univ_one, h₁, Equiv.sum_comp finSigmaFinEquiv.symm fun x : Σ i, Fin (a i) => γ x.1 x.2 v, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => h₂ i
  obtain ⟨e, -⟩ := hC.free 1 (∑ i, a i) (fun _ => P) (fun j => Q (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) (fun _ => β)
    (fun j => γ (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) (fun _ => hβ) (fun j => hQ _ _) hs
  have h1 : 1 = ∑ i, a i := Fin.equiv_iff_eq.1 ⟨e⟩
  have hle : r ≤ ∑ i, a i := by
    simpa using Finset.card_nsmul_le_sum Finset.univ a 1 fun i _ => hF.terms_pos (π i) (γ i) (hγ i)
  obtain rfl : r = 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp at h1
    · omega
  exact ⟨π 0, (hC.unique P β _ hβ).2 (hπ.mono fun v hv => by rw [hv, Fin.sum_univ_one])⟩

theorem Forms.pair_of_form (hF : Forms α n) (hC : CoreOver K) (π : F) : ∃ P, MatchesSystem P (α π) := by
  obtain ⟨r, P, β, hP, hβ⟩ := hC.generation (α π) (n π) (hF.weight π).1 (hF.weight π).2
  choose π' hπ' using fun i => hF.form_of_pair hC (P i)
  have he (i) : β i =ᶠ[cofinite] α (π' i) := (hC.unique (P i) _ _ (hP i)).1 (hπ' i)
  obtain rfl : 1 = r := hF.free 1 r (fun _ => π) π' <| by
    filter_upwards [hβ, eventually_all.2 he] with v h₁ h₂
    rw [Fin.sum_univ_one, h₁]
    exact Finset.sum_congr rfl fun i _ => h₂ i
  exact ⟨P 0, (hC.unique (P 0) _ _ (hP 0)).2 (hβ.mono fun v hv => by rw [hv, Fin.sum_univ_one])⟩

theorem Forms.clauses (hF : Forms α n) (hC : CoreOver K) : FormClauses α n where
  bijection := by
    choose f hf using hF.form_of_pair hC
    have hE : Equivalence fun π π' : F => α π =ᶠ[cofinite] α π' := ⟨fun _ => .rfl, .symm, .trans⟩
    have key (P π) : Quot.mk (fun π π' : F => α π =ᶠ[cofinite] α π') (f P) = Quot.mk _ π ↔ MatchesSystem P (α π) := by
      rw [Quot.eq, hE.eqvGen_iff, hC.unique P _ _ (hf P)]
    let g : Quot (Pair.Isogenous (K := K) (k := ℂ)) → Quot fun π π' : F => α π =ᶠ[cofinite] α π' :=
      Quot.lift (fun P => Quot.mk _ (f P)) fun P P' h => ((key P' (f P)).2 (hC.isogenous P P' _ h (hf P))).symm
    refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, key⟩
    · rintro ⟨P⟩ ⟨P'⟩ h
      obtain ⟨e, he⟩ := hC.free 1 1 (fun _ => P) (fun _ => P') (fun _ => α (f P')) (fun _ => α (f P')) (fun _ => (key P _).1 h) (fun _ => hf P')
        (.of_forall fun _ => rfl)
      exact Quot.sound (he 0)
    · rintro ⟨π⟩
      obtain ⟨P, hP⟩ := hF.pair_of_form hC π
      exact ⟨Quot.mk _ P, (key P π).2 hP⟩
  rank P π d h hd := hC.rank P _ _ d h (hF.weight π).2 hd
  dimension P π d h hd := hC.dimension P _ _ d h (hF.weight π).2 hd

theorem sum_map_mul_zero {r : ℕ} (q : ℝ) (x : Fin r → ℝ) (hx : ∀ i, x i = 0) (b : Fin r → Multiset ℂ) :
    ∑ i, (b i).map (fun z : ℂ => z * (q ^ (-x i) : ℝ)) = ∑ i, b i := by simp [hx]

theorem sum_map_add_zero {r : ℕ} (x : Fin r → ℝ) (hx : ∀ i, x i = 0) (b : Fin r → Multiset ℂ) :
    ∑ i, (b i).map (fun z : ℂ => z + x i) = ∑ i, b i := by simp [hx]

theorem weight_one_iff (z : ℂ) : (∃ h : ℕ, h ≤ 1 ∧ z = (h : ℂ) - ((1 : ℕ) : ℂ) / 2) ↔ z = 1 / 2 ∨ z = -1 / 2 := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    interval_cases h
    · right; norm_num
    · left; norm_num
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, by norm_num⟩
    · exact ⟨0, zero_le_one, by norm_num⟩

theorem weight_of_sums (h : ∀ (r : ℕ) (π : Fin r → F), IsWeil (fun v => ∑ i, α (π i) v) 1 ∧ IsCompatible (fun v => ∑ i, α (π i) v) (∑ i, n (π i)) 1) (π : F) :
    IsWeil (α π) 1 ∧ IsCompatible (α π) (n π) 1 := by
  simpa only [Fin.sum_univ_one] using h 1 fun _ => π

theorem choose_eventually {I A : Type} [Nonempty A] {p : I → A → Prop} (h : ∀ᶠ v in cofinite, ∃ a, p v a) : ∃ f : I → A, ∀ᶠ v in cofinite, p v (f v) :=
  ⟨fun v => Classical.epsilon (p v), h.mono fun _ hv => Classical.epsilon_spec hv⟩

theorem choose_terms {I T : Type} {r : ℕ} (q : I → ℝ) (x : Fin r → ℝ) (hx : ∀ i, x i = 0) (S : I → Fin r → Multiset ℂ → Prop) (N : T → Fin r → Multiset ℂ → Prop)
    (W : ℂ → Prop) (β : I → Multiset ℂ)
    (hS : ∀ᶠ v in cofinite, ∃ b : Fin r → Multiset ℂ, (∀ i, S v i (b i)) ∧ β v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-x i) : ℝ))
    (hN : ∀ τ, ∃ l : Multiset ℂ, (∃ b : Fin r → Multiset ℂ, (∀ i, N τ i (b i)) ∧ l = ∑ i, (b i).map fun z : ℂ => z + x i) ∧ ∀ z ∈ l, W z) :
    ∃ (a : Fin r → I → Multiset ℂ) (l : Fin r → T → Multiset ℂ), (∀ i, ∀ᶠ v in cofinite, S v i (a i v)) ∧ (∀ i τ, N τ i (l i τ) ∧ ∀ z ∈ l i τ, W z) ∧
      ∀ᶠ v in cofinite, β v = ∑ i, a i v := by
  obtain ⟨b, hb⟩ := choose_eventually hS
  choose l hl hW using hN
  choose c hc hl using hl
  refine ⟨fun i v => b v i, fun i τ => c τ i, fun i => hb.mono fun v hv => hv.1 i, fun i τ => ⟨hc τ i, fun z hz => hW τ z ?_⟩,
    hb.mono fun v hv => hv.2.trans (sum_map_mul_zero _ x hx _)⟩
  rw [hl, sum_map_add_zero x hx]
  exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩

theorem eq_of_esymm {a b : Multiset ℂ} {m : ℕ} (ha : a.card = m) (hb : b.card = m) (h : ∀ i ≤ m, a.esymm i = b.esymm i) : a = b := by
  have e : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [← roots_multiset_prod_X_sub_C a, e, roots_multiset_prod_X_sub_C]

theorem eq_of_eigen {H : Type} {φ : H → ℂ} (hφ : φ ≠ 0) {q : ℝ} (hq : 0 < q) {m : ℕ} (T : ℕ → H → ℂ) {a b : Multiset ℂ} (ha : a.card = m) (hb : b.card = m)
    (h : ∀ i ≤ m, ∀ g, T i g = √q ^ (i * (m - i)) * a.esymm i * φ g) (h' : ∀ i ≤ m, ∀ g, T i g = √q ^ (i * (m - i)) * b.esymm i * φ g) : a = b := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ
  refine eq_of_esymm ha hb fun i hi => ?_
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne')) (mul_right_cancel₀ hg ((h i hi g).symm.trans (h' i hi g)))

theorem exists_uniformiser (v : Place K) : ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have h : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  exact ⟨Units.mk0 (π : v.adicCompletion K) (fun h0 => by rw [h0, map_zero] at h; exact WithZero.exp_ne_zero h.symm), h⟩

theorem norm_pos (v : Place K) : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
  have : 2 ≤ Ideal.absNorm v.asIdeal := (MainClauses.IntegralRep.places K).two_le v
  exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem dense (hs : MainClauses.IntegralRep.NumberFieldArithmeticProperties) (hp : MainClauses.IntegralRep.St_places) : FrobeniusDense := fun K _ _ S hS =>
  ((hs K).chebotarev Sᶜ ((hp K).cofinite (by rwa [compl_compl]))).mono (by rintro _ ⟨v, hv, -, 𝔓, ⟨h₁, h₂⟩, h₃⟩; exact ⟨v, hv, 𝔓, h₁, h₂, h₃⟩)

theorem Equivalent.isomorphic {G k : Type} [Field k] {d : ℕ} {r r' : G → GL (Fin d) k} (h : Equivalent r r') : Isomorphic r r' := by
  obtain ⟨j, hj⟩ := h
  refine ⟨⟨LinearMap.toMatrix' j.toLinearMap, LinearMap.toMatrix' j.symm.toLinearMap, ?_, ?_⟩, fun g => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    simp [Matrix.toLin'_mul, hj]

theorem IsBlockSum.equivalent {G k I J : Type} [Field k] {m m' : ℕ} {d : I → ℕ} {d' : J → ℕ} {r : G → GL (Fin m) k} {r' : G → GL (Fin m') k}
    {s : ∀ i, G → GL (Fin (d i)) k} {s' : ∀ j, G → GL (Fin (d' j)) k} (h : IsBlockSum r s) (h' : IsBlockSum r' s') (e : I ≃ J)
    (he : ∀ i, Equivalent (s i) (s' (e i))) : Equivalent r r' := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j', hj'⟩ := h'
  choose φ hφ using he
  let J' : (Fin m' → k) ≃ₗ[k] ∀ i, Fin (d' (e i)) → k := j'.trans (LinearEquiv.piCongrLeft k (fun j => Fin (d' j) → k) e).symm
  have hJ (x i) : J' x i = j' x (e i) := rfl
  let u := (j.trans (LinearEquiv.piCongrRight φ)).trans J'.symm
  have hu (x i) : J' (u x) i = φ i (j x i) := congrFun (J'.apply_symm_apply _) i
  refine ⟨u, fun g x => J'.injective (funext fun i => ?_)⟩
  rw [hu, hj, hφ, hJ, hj', ← hJ, hu]

theorem determines (hd : FrobeniusDense) (h₁ : St_decompose) (h₂ : St_block_sum) (h₃ : MainClauses.IntegralRep.St_split_unique) : FrobeniusDetermines := by
  intro K _ _ ℓ _ d r r' hr hr' h
  have ht : (fun σ => (r σ).val.trace) = fun σ => (r' σ).val.trace := by
    refine Continuous.ext_on (hd K _ h) (Units.continuous_val.comp r.continuous).matrix_trace (Units.continuous_val.comp r'.continuous).matrix_trace ?_
    rintro σ ⟨v, hv, 𝔓, p₁, p₂, hσ⟩
    obtain ⟨P, hP, hP'⟩ := not_not.1 hv
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, (hP 𝔓 p₁ p₂ σ).2 hσ, (hP' 𝔓 p₁ p₂ σ).2 hσ]
  obtain ⟨a, c, s, hs, hb⟩ := (h₁ _ _ d r hr).1
  obtain ⟨a', c', s', hs', hb'⟩ := (h₁ _ _ d r' hr').1
  obtain ⟨e, he⟩ := h₃ (GaloisGroup K) (PadicAlgCl ℓ) (Fin a) (Fin a') c c' (fun i => (Units.coeHom _).comp (s i).toMonoidHom)
    (fun i => (Units.coeHom _).comp (s' i).toMonoidHom) hs hs' fun g =>
      (((h₂ _ _ _ c).2 d r _ hb).2.2.2 g).2.1.symm.trans ((congrFun ht g).trans (((h₂ _ _ _ c').2 d r' _ hb').2.2.2 g).2.1)
  exact (hb.equivalent hb' e he).isomorphic

end MainClauses.AbelianCuspForms
