import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Defs
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Complexity

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.SpecialDimensionCount
open SiegelZilberPink Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem act_mul_apply (hL2 : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) ∧ act δ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : toQ (γ * δ).1 = toQ γ.1 * toQ δ.1 := by
    ext i j
    simp [toQ, Matrix.mul_apply]
  obtain ⟨hδs, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hδs⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem act_one_apply (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  have hone : toQ (1 : Sp g).1 = 1 := by
    ext i j
    simp [toQ, Matrix.one_apply]
  rw [(hL2 g).1, hone, ((hL2 g).2.2.1 τ).1]

theorem act_inv_act (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ⁻¹.1 (act γ.1 τ) = τ := by
  rw [← (act_mul_apply hL2 _ _ hτ).1, inv_mul_cancel, act_one_apply hL2]

theorem image_act_mul_of_mem_stab (hL2 : L2) {M : ℕ} {V : Set (Pt g)} (hV : Closed (thForms M) V)
    (hinv : orb (stab g M) V = V) (γ h : Sp g) (hh : h ∈ stab g M) :
    act (γ * h).1 '' V = act γ.1 '' V := by
  have hVs : V ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ stab g M, ∀ τ ∈ V, act k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨act h.1 τ, hmem h hh τ hτ, ((act_mul_apply hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨act h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (act_mul_apply hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem exists_adm_act (hL2 : L2) (lieTransportOfStructure₃ : LieTransportOfStructure) (γ : Sp g) {p : Pt g} (hp : p ∈ siegel g)
    {𝔥 : Lie g} {N : ℕ} (hA : Adm 𝔥 p) (hmd : md 𝔥 p = sd p) (hD : Den (𝔥 : Set (Mat g ℚ)) N) :
    ∃ 𝔥' : Lie g, Adm 𝔥' (act γ.1 p) ∧ md 𝔥' (act γ.1 p) = sd (act γ.1 p) ∧ Den (𝔥' : Set (Mat g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hpt, hrest⟩ := lieTransportOfStructure₃ g _ hα
  obtain ⟨𝔥', h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrest 𝔥 𝔥' h'
  obtain ⟨-, -, hadm, -, hmd'⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨𝔥', hadm hA, by rw [hmd', hmd, (hpt p hp).2.1], hden γ rfl N hD⟩

theorem sd_act (hL2 : L2) (lieTransportOfStructure₃ : LieTransportOfStructure) (γ : Sp g) {p : Pt g} (hp : p ∈ siegel g) :
    sd (act γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((lieTransportOfStructure₃ g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem adm_of_keeps (hL9 : L9) (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (hL13 : FiltrationPreservingCriterion) {𝔥 : Lie g} {N : ℕ} {v : MatrixTensorSquare₂ g ℤ}
    {p q : Pt g} (hA : Adm 𝔥 p) (hmd : md 𝔥 p = sd p) (hv : IsProj 𝔥 N v) (hq : q ∈ siegel g)
    (hk : Keeps (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : Adm 𝔥 q ∧ md 𝔥 q = sd q := by
  obtain ⟨hnor, hdom, hdn, hda, -⟩ := (specialDomainsAdmissible₃ g p).2.1 𝔥 hA
  have hnq : Nor 𝔥 q := (hL13 g 𝔥 N v p hnor hv q hq).1 hk
  have hdq : q ∈ domain 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hdq, ?_⟩
  rw [((hL9 g 𝔥 p hnor).2.1 q (hdom ▸ hdq)).2.2, hmd, hs]

theorem exists_proj (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (hL13 : FiltrationPreservingCriterion) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, Reduced c τ → Nor 𝔩 τ →
      Den (𝔩 : Set (Mat g ℚ)) N → ∃ v : MatrixTensorSquare₂ g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : Pt g} (hτ : Reduced c τ) {𝔥 : Lie g} {N : ℕ} (hNT : N ≤ T)
    (hA : Adm 𝔥 τ) (hD : Den (𝔥 : Set (Mat g ℚ)) N) :
    ∃ v : MatrixTensorSquare₂ g ℤ, IsProj 𝔥 N v ∧ Keeps (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hnor : Nor 𝔥 τ := ((specialDomainsAdmissible₃ g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hv⟩ := hC 𝔥 τ N hτ hnor hD
  have hp : IsProj 𝔥 N v := ⟨hD.1, hv⟩
  refine ⟨v, hp, (hL13 g 𝔥 N v τ hnor hp τ hA.1).2 hnor, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast hNT
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by
  simpa [toQ] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem act_one_eq (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(hL2 g).1, show toQ ((1 : Sp g) : Mat g ℤ) = 1 by simp [toQ]]
  exact ((hL2 g).2.2.1 τ).1

theorem act_mem (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hsp γ).1).2 τ hτ).1

theorem act_mul_eq (hL2 : L2) (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, toQ_mul]
  exact ((hα _ (hsp γ).1).2 τ hτ).2.2 _ (hsp δ).1

theorem act_neg_eq (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (-γ.1) τ = act γ.1 τ := by
  obtain ⟨hq, hsp, h1, hα⟩ := hL2 g
  have hm : (-1 : Mat g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : toQ (-γ.1) = -1 * toQ γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hsp γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem orb_orb_stab (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hl : Lvl g M 𝒯)
    {Γ : Subgroup (Sp g)} (hΓ : Over Γ M) {D : Set (Pt g)} (hD : D ⊆ siegel g) :
    orb Γ (orb (stab g M) D) = orb Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.cong s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (act_mul_eq hL2 γ s (hD hτ')).symm
    · let t : Sp g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [act_mul_eq hL2 γ t (hD hτ')]
      exact congrArg (act γ.1) (act_neg_eq hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (stab g M).one_mem, τ', hτ', (act_one_eq hL2 τ').symm⟩, rfl⟩

theorem finite_translates (hL2 : L2) {M : ℕ} (hst : (stab g M).FiniteIndex)
    (hinv : ∀ W, Closed (thForms M) W → orb (stab g M) W = W) (Γ : Subgroup (Sp g))
    {W : Set (Pt g)} (hW : Closed (thForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act s.1 (act (s⁻¹).1 τ) = τ
    rw [← act_mul_eq hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, act_one_eq hL2]
  have := hst
  refine (Set.finite_range fun q : Sp g ⧸ stab g M => (fun τ => act q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
  refine ⟨(γ : Sp g ⧸ stab g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => act_mul_eq hL2 γ s (hWs hτ)

theorem special_iff_sat (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} (hΓ : Over Γ M) (S' : Set (Pt g)) :
    Special Γ S' ↔ ∃ S, Special (stab g M) S ∧ S' = F.sat (fun (γ : Sp g) τ => act γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain 𝔥 ⊆ siegel g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hne, rfl⟩
    exact ⟨orb (stab g M) (domain 𝔥), ⟨𝔥, hne, rfl⟩, (orb_orb_stab hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hne, rfl⟩, rfl⟩
    exact ⟨𝔥, hne, orb_orb_stab hL2 hl hΓ (hdom 𝔥)⟩

theorem mono_par (hA2 : A2) (hL2 : L2) {M : ℕ} {𝒯} (hl : Lvl g M 𝒯) (γ : Sp g) : ∃ (π : LevelCharacteristic g M → LevelCharacteristic g M) (ζ : LevelCharacteristic g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ siegel g, Par (fun i => ζ i * thetaNull₂ M τ (π i)) (thetaNull₂ M (act γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : thetaNull₂ M (act γ.1 τ) = s • fun i => ζ (π.symm i) * thetaNull₂ M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (act_mem hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem index_le (hA2 : A2) (hL2 : L2) {M : ℕ} {𝒯} (hl : Lvl g M 𝒯) :
    (stab g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using mono_par hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (LevelCharacteristic g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := LevelCharacteristic g M → LevelCharacteristic g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : Sp g ⧸ stab g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (act_mem hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (act_mem hL2 q.out⁻¹ hτ)
      rw [← act_mul_eq hL2 _ _ hτ, mul_inv_cancel, act_one_eq hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [act_mul_eq hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem eval_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : Par x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, LeastSpecialComplexity.eval_mul_of_isHomogeneous hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem cut_act (hA2 : A2) (hL2 : L2) {M δ : ℕ} {𝒯} (hl : Lvl g M 𝒯) (γ : Sp g) {V : Set (Pt g)}
    (hV : CutBy Set.univ M δ V) : CutBy Set.univ M δ (act γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := mono_par hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ siegel g, ∀ P ∈ 𝒢, eval (thetaNull₂ M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (thetaNull₂ M (act γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [eval_smul hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨act_mem hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (act_mem hL2 γ hτ.1) P hP, act_inv_act hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨act_mem hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← act_mul_eq hL2 _ _ hτ.1, mul_inv_cancel, act_one_eq hL2]⟩

theorem orbit (f : SiegelBackgroundResults) {M : ℕ} {𝒯} {𝔉 : Pt g → Prop} {c K B ε : ℝ} (hl : Lvl g M 𝒯) (hAS : ASat g M)
    (hred : ∀ τ ∈ siegel g, ∃ γ : Sp g, 𝔉 (act γ.1 τ)) (h𝔉 : ∀ τ, 𝔉 τ → Reduced c τ) (hCS : LemSat g c K) (hK1 : 1 ≤ K)
    {V : Set (Pt g)} (hV : Closed (thForms M) V)
    (hC : ∀ (γ : Sp g) (T : ℝ) (S : Finset (Pt g)) (v : Pt g → MatrixTensorSquare₂ g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ act γ.1 '' V ∧ 𝔉 p ∧ Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
        Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ act γ.1 '' V ∧ Keeps (w t) (τ t))
    (r T : ℕ) (S : Finset (Pt g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (siegel g) (F.fm (thetaNull₂ M)) (spA M p) = r ∧ ∃ N ≤ T, SpecialOrbitOfComplexity M (spA M p) N)
    (hpar : ∀ p ∈ S, ∀ q ∈ S, Par (thetaNull₂ M p) (thetaNull₂ M q) → p = q)
    (hcard : ((stab g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.Jump (siegel g) (thetaNull₂ M) (spA M) V p := by
  classical
  have hL2 := f.fL2
  have hL9 := f.fL9
  have specialDomainsAdmissible₃ := f.specialDomainsAdmissible₂
  have lieTransportOfStructure₃ := f.lieTransportOfStructure₂
  have hL13 := f.filtrationPreservingCriterion₂
  have hT0s := f.secondAuxiliaryFact
  have hT2 := f.fT2
  have hT3 := f.fT3
  obtain ⟨hstab, -, hfin, -, hclosed, horb, -, -⟩ := f.fA2 g M 𝒯 hl
  have hVs : V ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := Sp g ⧸ stab g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hCx := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (stab g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : Sp g, τ ∈ siegel g → 𝔉 (act γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ siegel g
    · obtain ⟨γ, hγ⟩ := hred τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose γf hγf using hγ
  let cls : Pt g → Q := fun p => (γf p : Q)
  have hout : ∀ p, act (Quotient.out (cls p)).1 '' V = act (γf p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab g M) (γf p)
    change act (Quotient.out (QuotientGroup.mk (γf p) : Q)).1 '' V = _
    rw [hh]
    exact image_act_mul_of_mem_stab hL2 hV (horb V hV) _ _ h.2
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpow : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set Sx := S.filter fun p => cls p = x with hSx
  have hSxS : ∀ p ∈ Sx, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hdat : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, Adm 𝔥 (act (γf p).1 p) ∧
      md 𝔥 (act (γf p).1 p) = sd (act (γf p).1 p) ∧ Den (𝔥 : Set (Mat g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, hNT, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hT0s g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hmd, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨𝔥', h'⟩ := exists_adm_act hL2 lieTransportOfStructure₃ (γf p) hps hA hmd hD
    exact ⟨𝔥', N, hNT, h'⟩
  have hv : ∀ τ : Pt g, ∃ v : MatrixTensorSquare₂ g ℤ, (∃ p ∈ S, τ = act (γf p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      Adm 𝔥 τ ∧ md 𝔥 τ = sd τ ∧ IsProj 𝔥 N v ∧ Keeps (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = act (γf p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, hNT, hA, hmd, hD⟩ := hdat p hp
      obtain ⟨v, hv1, hv2, hv3⟩ := exists_proj specialDomainsAdmissible₃ hL13 hCS le_rfl hK0
        (h𝔉 _ (hγf p (hVs (hS p hp).1))) hNT hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hmd, hv1, hv2, hv3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose vf hvf using hv
  set S' := Sx.image fun p => act (γf p).1 p with hS'
  have hinj : Set.InjOn (fun p => act (γf p).1 p) Sx := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hSxS p hp
    obtain ⟨hqS, hqx⟩ := hSxS q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hqS).1
    have hcl : ((γf p)⁻¹ * γf q) ∈ stab g M := QuotientGroup.eq.1 (hpx.trans hqx.symm)
    have hpq' : p = act ((γf p)⁻¹ * γf q).1 q := by
      rw [(act_mul_apply hL2 _ _ hqs).1, ← show act (γf p).1 p = act (γf q).1 q from hpq,
        act_inv_act hL2 _ hps]
    have := (hstab _).1 hcl q hqs
    rw [← hpq'] at this
    exact (hpar q hqS p hpS this).symm
  have hcardS' : S'.card = Sx.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, hArc, hHol, hτ0, hw0, hrk, hτV⟩ := hCx x (K * (T : ℝ) ^ 2) S' vf
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hSxS p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hγf p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hcardS']
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hpow]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hqS, hqx⟩ := hSxS q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hq'S, -⟩ := hSxS q' hq'
  have hqs := hVs (hS q hqS).1
  obtain ⟨𝔥, N, hA, hmd, hproj, -, -⟩ := hvf _ ⟨q', hq'S, rfl⟩
  have hk0 : Keeps ((vf (act (γf q').1 q')).map (Int.cast : ℤ → ℂ)) (act (γf q).1 q) := by
    have := (hτV 0 (Metric.mem_ball_self one_pos)).2
    rwa [hτ0, hw0] at this
  have hsd : sd (act (γf q).1 q) = sd (act (γf q').1 q') := by
    rw [sd_act hL2 lieTransportOfStructure₃ _ hqs, sd_act hL2 lieTransportOfStructure₃ _ (hVs (hS q' hq'S).1), (hdat q hqS).1,
      (hdat q' hq'S).1]
  obtain ⟨hA₁, hmd₁⟩ := adm_of_keeps hL9 specialDomainsAdmissible₃ hL13 hA hmd hproj
    (act_mul_apply hL2 1 (γf q) hqs).2 hk0 hsd
  have hA₀ : Adm 𝔥 (τ 0) := by rw [hτ0]; exact hA₁
  have hmd₀ : md 𝔥 (τ 0) = sd (τ 0) := by rw [hτ0]; exact hmd₁
  have hJ := hT2 g M 𝒯 hl hAS (act (Quotient.out x).1 '' V) 𝔥 N (vf (act (γf q').1 q')) τ w
    (hclosed _ V hV) hArc hHol hrk hw0 hproj hA₀ hmd₀ hτV
  have hVx : act (Quotient.out x).1 '' V = act (γf q).1 '' V := by rw [← hqx]; exact hout q
  rw [hτ0, hVx] at hJ
  exact ⟨q, hqS, hT3 g M 𝒯 hl (γf q) V q hVs hqs hJ⟩

theorem specialDimensionCountBound_siegel (f : SiegelBackgroundResults) {M b δ n : ℕ} {𝒯} {𝔉 : Pt g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : Lvl g M 𝒯) (hAS : ASat g M)
    (hred : ∀ τ ∈ siegel g, ∃ γ : Sp g, 𝔉 (act γ.1 τ)) (h𝔉 : ∀ τ, 𝔉 τ → Reduced c τ) (hCS : LemSat g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : CountBoundOn g M 𝔉 C) :
    SpecialDimensionCountBound (siegel g) (thetaNull₂ M) (spA M) (SpecialOrbitOfComplexity M) δ n ((stab g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS hpar hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := orbit f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl hAS hred h𝔉 hCS hb' (hV.closed subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (cut_act f.fA2 f.fL2 hl γ hV)) r T S hT hS hpar h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((stab g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end SiegelEffective.SpecialDimensionCount
