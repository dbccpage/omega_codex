import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedCompositionPairing

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)
open DirectSum (lof)

namespace MainClauses.ArithmeticGeometry.Chow

namespace GradedCompositionPairing

attribute [local instance] Cycle.fin
attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct totalPushPull pairing integral push trace primeTrace

section linear

variable {K A B C N : Type} [Field K] [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] [AddCommMonoid C] [Module K C]
  [AddCommMonoid N] [Module K N] {I : Type} [Fintype I]

theorem val (ω : B →ₗ[K] K) {g : A →ₗ[K] B} {x : A} {v : B} {c : K} (h : ω v = 1) (e : g x = c • v) : (ω ∘ₗ g) x = c := by
  simp [e, h]

theorem sum_left (τ : N →ₗ[K] K) (c : A →ₗ[K] B →ₗ[K] N) (F : I → A) (w : B) : τ (c (∑ k, F k) w) = ∑ k, τ (c (F k) w) := by
  simp only [map_sum, LinearMap.sum_apply]

theorem smul_sum_left (τ : N →ₗ[K] K) (c : A →ₗ[K] B →ₗ[K] N) (ε : K) (F : I → A) (w : B) : τ (c (ε • ∑ p, F p) w) = ∑ p, ε * τ (c (F p) w) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem basis_sum (τ : N →ₗ[K] K) (c : A →ₗ[K] B →ₗ[K] N) (g : C →ₗ[K] A) (y : B) (r : K) {κ : I → K} {e : I → C} {v : C} (h : v = ∑ p, κ p • e p) :
    ∑ p, r * (κ p * τ (c (g (e p)) y)) = r * τ (c (g v) y) := by
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem both_zero (τ : N →ₗ[K] K) (π : C →ₗ[K] K) (f : B →ₗ[K] C) (g : A →ₗ[K] B) (r : K) {v : N} {x : A} (hv : v = 0) (e : g x = 0) :
    τ v = r * π ((f ∘ₗ g) x) := by
  simp [hv, e]

theorem solve [CharZero K] {J : Bool → Type} [∀ k, Fintype (J k)] {τ : N →ₗ[K] K} {c : A →ₗ[K] B →ₗ[K] N} {z : K} {a a' : A} {w : B} {r s s' : ℚ}
    (hr : r ≠ 0) (q : ∀ k, J k → ℚ) (S : ∀ k, J k → K) (key : τ (c ((s : K) • a + (s' : K) • a') w) = r * z) (e₁ : τ (c a w) = ∑ m, q true m * S true m)
    (e₂ : τ (c a' w) = ∑ m, q false m * S false m) : z = ∑ k, ∑ m, ((r⁻¹ * (bif k then s else s') * q k m : ℚ) : K) * S k m := by
  have hr' : (r : K) ≠ 0 := Rat.cast_ne_zero.2 hr
  refine mul_left_cancel₀ hr' (key.symm.trans ?_)
  simp only [e₁, e₂, LinearMap.add_apply, LinearMap.smul_apply, Fintype.sum_bool, map_add, map_smul, smul_eq_mul, Bool.cond_true, Bool.cond_false,
    Rat.cast_mul, Rat.cast_inv, mul_add, Finset.mul_sum, mul_assoc, mul_inv_cancel_left₀ hr']

end linear

variable {ℓ : ℕ} [Fact ℓ.Prime] {d d' e e₁ e₂ : ℕ} {T X Y W Z Z₁ Z₂ : Scheme.{0}}

section diag

variable (S : St_cup ℓ) {t : H ℓ Y (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (b : Z₁ ⟶ Y) (a : Z₂ ⟶ Y) (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂) {n i j s : ℕ}
  (hn : 2 * e₁ + 2 * e₂ = n) (hs : 2 * d + s = n) (h : i + j = s)
  (v₁ : ∀ i, 2 * e₁ < i → Subsingleton (H ℓ Z₁ i)) (v₂ : ∀ i, 2 * e₂ < i → Subsingleton (H ℓ Z₂ i)) (x : H ℓ Z₁ i) (y : H ℓ Z₂ j)

include S hn v₁ v₂

set_option maxHeartbeats 800000 in
theorem diag_cup (t₁ : H ℓ Z₁ (2 * e₁) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (t₂ : H ℓ Z₂ (2 * e₂) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (τ : H ℓ T n →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (r : ℚ_[ℓ])
    (hτ : ∀ x x', τ (adicCupProduct _ hn (pull p₁ _ x) (pull p₂ _ x')) = r * t₁ x * t₂ x') {k : ℕ} (hk : k ≤ 2 * d) (h₁ : i + (2 * d - k) = 2 * e₁)
    (h₂ : k + j = 2 * e₂) (v : H ℓ Y k) (hv : ∀ y', t (adicCupProduct _ (Nat.add_sub_cancel' hk) v y') = t₁ (adicCupProduct _ h₁ x (pull b _ y'))) :
    τ (adicCupProduct _ hs (D.diag (p₂ ≫ a) (p₁ ≫ b)) (adicCupProduct _ h (pull p₁ i x) (pull p₂ j y))) = r * t₂ (adicCupProduct _ h₂ (pull a k v) y) := by
  obtain ⟨k, rfl⟩ : ∃ k' : Fin (2 * d + 1), k'.1 = k := ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  have h₁' : 2 * d - k + i = 2 * e₁ := by omega
  have key (α : H ℓ Z₂ k) (β : H ℓ Z₁ (2 * d - k)) : (-1 : ℚ_[ℓ]) ^ k.1 * τ (adicCupProduct _ hs (adicCupProduct _ (Nat.add_sub_cancel' hk) (pull p₂ _ α) (pull p₁ _ β))
      (adicCupProduct _ h (pull p₁ i x) (pull p₂ j y))) = r * (t₁ (adicCupProduct _ h₁ x β) * t₂ (adicCupProduct _ h₂ α y)) := by
    rw [shuffle S _ _ _ h₁' h₂ hn, ← S.pull_cup, ← S.pull_cup, map_smul, hτ, S.comm h₁' h₁ β x, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (r * (t₁ (adicCupProduct _ h₁ x β) * t₂ (adicCupProduct _ h₂ α y))) * sign (ℓ := ℓ) (Nat.add_sub_cancel' hk) h₁'
  have move (α : H ℓ Y k) (β : H ℓ Y (2 * d - k)) : adicCupProduct _ (Nat.add_sub_cancel' hk) (pull (p₂ ≫ a) _ α) (pull (p₁ ≫ b) _ β) =
      adicCupProduct _ (Nat.add_sub_cancel' hk) (pull p₂ _ (pull a _ α)) (pull p₁ _ (pull b _ β)) :=
    congrArg₂ (fun A B => adicCupProduct _ (Nat.add_sub_cancel' hk) A B) (pull_pull p₂ a _ α).symm (pull_pull p₁ b _ β).symm
  rw [Dual.diag]
  refine (sum_left τ (adicCupProduct _ hs) _ _).trans ((Fintype.sum_eq_single k fun k' ne => ?_).trans ?_)
  · exact (congrArg τ (term_zero S D b a p₁ p₂ hn hs h v₁ v₂ x y k' (Nat.le_of_lt_succ k'.2) fun e => ne (Fin.ext (by omega)))).trans (map_zero τ)
  · refine (smul_sum_left τ (adicCupProduct _ hs) _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (basis_sum t₂ (adicCupProduct _ h₂) (pull a k) y r (expand D hk v)))
    exact (congrArg (fun A => (-1 : ℚ_[ℓ]) ^ k.1 * τ (adicCupProduct _ hs A (adicCupProduct _ h (pull p₁ i x) (pull p₂ j y)))) (move (D.e k p) (D.e' k p))).trans
      ((key _ _).trans (congrArg (fun c => r * (c * t₂ (adicCupProduct _ h₂ (pull a k (D.e k p)) y))) (hv (D.e' k p)).symm))

end diag

variable (h : Hyper ℓ Qb) {f : X ⟶ Sp Qb} {y : Y ⟶ Sp Qb} {w : W ⟶ Sp Qb}

set_option maxHeartbeats 800000 in
theorem composite (S : St_cup ℓ) (duality : St_duality) (P : St_push) (hy : IsVariety d y) (hw : IsVariety d' w) {t : H ℓ Y (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]}
    (D : Dual d t) (ht : ∀ v, t v = integral h d y v) (a₁ : Z₁ ⟶ X) (b₁ : Z₁ ⟶ Y) (a₂ : Z₂ ⟶ Y) (b₂ : Z₂ ⟶ W) (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂) {n i i' j s : ℕ}
    (hn : 2 * e₁ + 2 * e₂ = n) (hs : 2 * d + s = n) (c₁ : i' + j = 2 * d') (c₂ : i + j = s) (v₁ : ∀ i, 2 * e₁ < i → Subsingleton (H ℓ Z₁ i))
    (v₂ : ∀ i, 2 * e₂ < i → Subsingleton (H ℓ Z₂ i)) (τ : H ℓ T n →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (r : ℚ_[ℓ])
    (hτ : ∀ x x', τ (adicCupProduct _ hn (pull p₁ _ x) (pull p₂ _ x')) = r * integral h e₁ (b₁ ≫ y) x * integral h e₂ (b₂ ≫ w) x') (x : H ℓ X i) (z : H ℓ W j) :
    τ (adicCupProduct _ hs (D.diag (p₂ ≫ a₂) (p₁ ≫ b₁)) (adicCupProduct _ c₂ (pull p₁ i (pull a₁ i x)) (pull p₂ j (pull b₂ j z)))) =
      r * pairing h w c₁ z ((totalPushPull h e₂ d' w a₂ b₂ ∘ₗ totalPushPull h e₁ d y a₁ b₁) (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) := by
  by_cases c : i + 2 * d < 2 * e₁
  · exact both_zero τ (pairing h w c₁ z) (totalPushPull h e₂ d' w a₂ b₂) (totalPushPull h e₁ d y a₁ b₁) r
      (diag_zero S D b₁ a₂ p₁ p₂ hn hs c₂ v₁ v₂ _ _ fun k _ => by omega) (roof_lof_eq_zero_of_lt h a₁ b₁ c x)
  obtain ⟨k, hk⟩ : ∃ k, i + 2 * d = k + 2 * e₁ := ⟨i + 2 * d - 2 * e₁, by omega⟩
  have e := pushPull_lof h (y := y) a₁ b₁ hk x
  by_cases c' : 2 * d < k
  · exact both_zero τ (pairing h w c₁ z) (totalPushPull h e₂ d' w a₂ b₂) (totalPushPull h e₁ d y a₁ b₁) r (diag_zero S D b₁ a₂ p₁ p₂ hn hs c₂ v₁ v₂ _ _ fun k _ => by omega)
      (e.trans ((congrArg (lof ℚ_[ℓ] ℕ (H ℓ Y) k) (vanish duality hy c' _)).trans (LinearMap.map_zero _)))
  have c₃ : k + j = 2 * e₂ := by omega
  have c₄ : i + (2 * d - k) = 2 * e₁ := by omega
  have e' := (congrArg (pairing h w c₁ z) ((app (totalPushPull h e₂ d' w a₂ b₂) (totalPushPull h e₁ d y a₁ b₁) _).trans (congrArg (totalPushPull h e₂ d' w a₂ b₂) e))).trans
    (pairing_eq h P hw a₂ b₂ c₁ c₃ _ z)
  exact (diag_cup S D b₁ a₂ p₁ p₂ hn hs c₂ v₁ v₂ (pull a₁ i x) (pull b₂ j z) (integral h e₁ (b₁ ≫ y)) (integral h e₂ (b₂ ≫ w)) τ r hτ (not_lt.1 c') c₄ c₃
    (push h e₁ d y b₁ i k (pull a₁ i x)) fun y' => (ht _).trans (push_spec h P hy b₁ _ c₄ _ y')).trans (congrArg (HMul.hMul r) e'.symm)

set_option maxHeartbeats 800000 in
theorem two (ring : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (duality : St_duality) (split : St_split)
    (product : St_product) (cap : St_cap) (P : St_push) (hy : IsVariety d y) (hw : IsVariety d' w) (a₁ : Z₁ ⟶ X) (b₁ : Z₁ ⟶ Y) (a₂ : Z₂ ⟶ Y) (b₂ : Z₂ ⟶ W)
    (h₁ : a₁ ≫ f = b₁ ≫ y) (h₂ : a₂ ≫ y = b₂ ≫ w) (q₁ : IsPrime e₁ (b₁ ≫ y)) (q₂ : IsPrime e₂ (b₂ ≫ w)) (he : e₁ + e₂ = d + e) :
    IsRationalCorrespondence e d' f w fun _ _ h => totalPushPull h e₂ d' w a₂ b₂ ∘ₗ totalPushPull h e₁ d y a₁ b₁ := by
  obtain ⟨Q, p₁, p₂, r, sq, pP, hr, hP⟩ := product_integral sheets prime product P q₁ q₂ he
  obtain ⟨-, _, -, v₁⟩ := product Qb _ _ Z₁ Z₂ _ _ q₁ q₂
  obtain ⟨-, _, -, v₂⟩ := product Qb _ _ Z₂ Z₁ _ _ q₂ q₁
  rw [← Category.assoc p₁ b₁ y] at pP hP
  obtain ⟨C₀, hC₀⟩ := exists_cycle sheets (isPure hy)
  obtain ⟨T, ρ, A, A', s, s', pT, bir, hT⟩ := split Qb d (d + e) Y _ y hy (p₂ ≫ a₂) (p₁ ≫ b₁) (by simp only [Category.assoc, h₂, sq]) pP C₀
  choose C q hC using fun k : Bool => cap Qb d e T _ pT (bif k then A else A')
  refine of_cycles ring duality P hw ((ρ ≫ p₁) ≫ a₁) ((ρ ≫ p₂) ≫ b₂) (by simp only [Category.assoc, h₁]) (by simp only [Category.assoc, sq]) C
    (fun k m => r⁻¹ * (bif k then s else s') * q k m) _ (fun ℓ _ h i i' j c₁ ne x z => comp_ne h _ _ _ _ c₁ (by omega) x z) fun ℓ _ h i i' j c₁ c₂ x z => ?_
  obtain ⟨ω, inj, ω₁, -⟩ := exists_coord h d
  obtain ⟨ω', -, ω₁', -⟩ := exists_coord h (d + e)
  obtain ⟨D⟩ : Nonempty (Dual d (ω ∘ₗ C₀.trace ℓ)) := by
    rw [hC₀]
    exact ((duality ℓ d Y y hy).2.2.2 ω inj).nonempty
  have hn : 2 * e₁ + 2 * e₂ = 2 * (d + e) := by omega
  have hs : 2 * d + 2 * e = 2 * (d + e) := by omega
  have inv (u) := (app _ _ u).symm.trans (LinearMap.congr_fun (((prime Qb ℓ cast_ne (d + e) _).1 _ pP).2.2.2 T ρ pT bir) u)
  have up (u : H ℓ Z₁ (2 * e₁)) (u' : H ℓ Z₂ (2 * e₂)) : adicCupProduct _ hn (pull (ρ ≫ p₁) _ u) (pull (ρ ≫ p₂) _ u') = pull ρ _ (adicCupProduct _ hn (pull p₁ _ u) (pull p₂ _ u')) :=
    (((ring ℓ).pull_cup ρ hn _ _).trans (congrArg₂ (fun A B => adicCupProduct _ hn A B) (pull_pull ρ p₁ _ u) (pull_pull ρ p₂ _ u'))).symm
  have key := composite h (ring ℓ) duality P hy hw D (fun v => val ω ω₁ ((LinearMap.congr_fun (hC₀ ℓ) v).trans ((P ℓ h).1 d Y y v))) a₁ b₁ a₂ b₂
    (ρ ≫ p₁) (ρ ≫ p₂) hn hs c₁ c₂ (v₁ ℓ cast_ne).1 (v₂ ℓ cast_ne).1 (ω' ∘ₗ primeTrace ℓ (d + e) (ρ ≫ (p₁ ≫ b₁) ≫ y)) r
    (fun u u' => val ω' ω₁' ((congrArg (primeTrace ℓ (d + e) (ρ ≫ (p₁ ≫ b₁) ≫ y)) (up u u')).trans ((inv _).trans (hP ℓ h hn u u')))) x z
  have eD := (congrArg₂ D.diag (Category.assoc ρ p₂ a₂) (Category.assoc ρ p₁ b₁)).trans (hT ℓ cast_ne h ω D ω₁)
  have eW := congrArg₂ (fun A B => adicCupProduct _ c₂ A B) (pull_pull (ρ ≫ p₁) a₁ i x) (pull_pull (ρ ≫ p₂) b₂ j z)
  have key' := (congrArg₂ (fun A B => (ω' ∘ₗ primeTrace ℓ (d + e) (ρ ≫ (p₁ ≫ b₁) ≫ y)) (adicCupProduct _ hs A B)) eD eW).symm.trans key
  beta_reduce at key'
  have eC (k : Bool) := val ω' ω₁' (hC k ℓ cast_ne h (adicCupProduct _ c₂ (pull ((ρ ≫ p₁) ≫ a₁) i x) (pull ((ρ ≫ p₂) ≫ b₂) j z)) _
    fun m => prime_eq h sheets prime P ((C k).prime m) _)
  have e₁ := eC true
  have e₂ := eC false
  rw [Bool.cond_true] at e₁
  rw [Bool.cond_false] at e₂
  exact solve (J := fun k => (C k).I) hr q (fun k m => integral h e ((C k).ι m ≫ ρ ≫ (p₁ ≫ b₁) ≫ y)
    (pull ((C k).ι m) _ (adicCupProduct _ c₂ (pull ((ρ ≫ p₁) ≫ a₁) i x) (pull ((ρ ≫ p₂) ≫ b₂) j z)))) key' e₁ e₂

end GradedCompositionPairing

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct totalPushPull GradedCompositionPairing.pairing integral push

set_option maxHeartbeats 800000 in
open GradedCompositionPairing in
theorem st_composeM (cup : Cup) (sheets : SheetsOfFiniteMap) (_hyper : St_hyper) (prime : St_prime) (_natural : St_natural) (duality : St_duality)
    (split : St_split) (product : St_product) (cap : St_cap) (push : St_push) : GradedCorrespondenceComposition := by
  intro X Y f y d r hy
  refine ⟨fun e Z a b hab pure hr => IsRationalCorrespondence.algebraic ?_ hr, ?_⟩
  · obtain ⟨C, hC⟩ := exists_cycle sheets pure
    refine of_cycles cup duality push hy a b hab rfl (fun _ : Unit => C) (fun _ _ => 1) _ (fun ℓ _ h i i' j h₁ ne x z => pairing_ne h a b h₁ ne x z)
      fun ℓ _ h i i' j h₁ h₂ x z => smul_left_injective ℚ_[ℓ] (h.top e).1 ?_
    beta_reduce
    rw [pairing_eq h push hy a b h₁ h₂, ← (push ℓ h).1, ← hC, Fintype.sum_unique, Cycle.trace, LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ => by rw [Rat.cast_one, one_mul, LinearMap.comp_apply, prime_eq h sheets prime push (C.prime m)]
  · rintro W w d' s hw u u' ⟨e, C, a, q, ha, he, hu⟩ ⟨e', C', a', q', ha', he', hu'⟩
    let _ := C.fin
    let _ := C'.fin
    have sum (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) : u' ℓ h ∘ₗ u ℓ h =
        ∑ m : C.I × C'.I, ((q m.1 * q' m.2 : ℚ) : ℚ_[ℓ]) • (totalPushPull h e' d' w (a' m.2) (C'.ι m.2) ∘ₗ totalPushPull h e d y (a m.1) (C.ι m.1)) := by
      rw [hu, hu', sum_comp_sum]
      simp only [Rat.cast_mul]
    by_cases c : Nonempty C.I ∧ Nonempty C'.I ∧ d ≤ e + e'
    · have h₁ := he c.1
      have h₂ := he' c.2.1
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le c.2.2
      exact (of_sum _ _ (fun m : C.I × C'.I => two cup sheets prime duality split product cap push hy hw (a m.1) _ (a' m.2) _ (ha _) (ha' _)
        (C.prime _) (C'.prime _) hn) _ sum).algebraic (by omega)
    · refine ⟨0, { I := Empty, Z := fun m => m.elim, ι := fun m => m.elim, prime := fun m => m.elim }, fun m => Empty.elim m, fun _ => 0,
        fun m => Empty.elim m, fun ⟨m⟩ => Empty.elim m, fun ℓ _ h => ?_⟩
      refine ((sum ℓ h).trans (Finset.sum_eq_zero fun m _ => ?_)).trans (Finset.sum_eq_zero fun m _ => Empty.elim m).symm
      have lt : ¬d ≤ e + e' := fun le => c ⟨⟨m.1⟩, ⟨m.2⟩, le⟩
      rw [ext h duality push hw (totalPushPull h e' d' w (a' m.2) (C'.ι m.2) ∘ₗ totalPushPull h e d y (a m.1) (C.ι m.1)) 0 fun i i' j h₁ x z => by
        rw [comp_ne h _ _ _ _ h₁ (by omega), LinearMap.zero_apply, map_zero], smul_zero]

end MainClauses.ArithmeticGeometry.Chow
