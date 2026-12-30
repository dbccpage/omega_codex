import Gln.Results.Clauses.Motives.ChowCohomology.ProjectiveSpaceProducts

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

namespace HyperAux

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}} {κ : Type} [Field κ]

def Gen {i : ℕ} (g : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : Prop := ∀ n y, ∃ c : ZMod (ℓ ^ (n + 1)), y = c • level g n

theorem Gen.span (cup : St_cup ℓ) {i : ℕ} {g : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i} (hg : Gen g) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : ∃ c : ℤ_[ℓ], x = c • g := by
  have : ∀ n, NeZero (ℓ ^ n) := fun n => ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨s, hs, hc⟩ := EtaleCohomologyTheory.exists_compatible_of_finite_inverse_system (H := fun n => ZMod (ℓ ^ n)) (fun {n m} h c => ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) c)
    (fun n c => by obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c; simp only [map_intCast])
    (fun h h' c => by obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c; simp only [map_intCast])
    (fun n c => ∃ k : ℤ, (k : ZMod (ℓ ^ n)) = c ∧ x.1 n = (k : ℤ_[ℓ]) • g.1 n) (fun n => inferInstance)
    (fun n => by
      rcases n with _ | n
      · have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
        exact ⟨_, 0, rfl, Subsingleton.elim _ _⟩
      · obtain ⟨c, hc⟩ := hg n (level x n)
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
        refine ⟨_, k, rfl, (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).injective ?_⟩
        have := cup.level_smul (k : ℤ_[ℓ]) g n
        rw [map_intCast, ← hc] at this
        exact this.symm)
    (fun {n m} h c ⟨k, hk, hx⟩ => ⟨k, by rw [← hk, map_intCast], by rw [← x.2 n m h, hx, map_smul, g.2 n m h]⟩)
  obtain ⟨z, hz⟩ := EtaleCohomologyTheory.exists_padicInt_of_compatible_zmod s hc
  refine ⟨z, Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨k, hk, hx⟩ := hs n
  exact hx.trans (EtaleCohomologyTheory.torsionCohomology_smul_eq_of_toZModPow_eq n i _ _ (by rw [map_intCast, hk, hz]) _)

theorem exists_gen (i : ℕ) (e : ∀ n, Nonempty (EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) i ≃ₗ[ZMod (ℓ ^ (n + 1))] ZMod (ℓ ^ (n + 1))))
    (h : ∀ n, Subsingleton (EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) ((i + 1 : ℕ) : ℤ))) : ∃ g : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i, Gen g := by
  have : ∀ n, NeZero (ℓ ^ n) := fun n => ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have h' : ∀ n, Subsingleton (EtaleCohomologyTheory.TorsionEtaleCohomology ℓ X n (i + 1)) := fun n => by
    rcases n with _ | n
    · exact EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero _
    · exact (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) (i + 1)).toEquiv.subsingleton
  have fin : ∀ n, Finite (EtaleCohomologyTheory.TorsionEtaleCohomology ℓ X n i) := fun n => by
    rcases n with _ | n
    · have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
      infer_instance
    · exact Finite.of_equiv _ ((EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).toEquiv.trans (e n).some.toEquiv).symm
  obtain ⟨s, hs, hc⟩ := EtaleCohomologyTheory.exists_compatible_of_finite_inverse_system (H := fun n => EtaleCohomologyTheory.TorsionEtaleCohomology ℓ X n i) (fun {n m} h c => EtaleCohomologyTheory.red X h i c)
    (fun n c => EtaleCohomologyTheory.torsionCohomology_red_refl n i c) (fun h h' c => EtaleCohomologyTheory.torsionCohomology_red_red h h' i c)
    (fun n y => ∀ z, ∃ k : ℤ, z = k • y) (fun n => inferInstance)
    (fun n => by
      rcases n with _ | n
      · have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
        exact ⟨0, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
      · let f := (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).trans (e n).some.toAddEquiv
        refine ⟨f.symm 1, fun z => ?_⟩
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (f z)
        exact ⟨k, f.injective (by rw [map_zsmul, f.apply_symm_apply, ← hk, zsmul_one])⟩)
    (fun {n m} hm y hy z => by
      obtain ⟨z', rfl⟩ := EtaleCohomologyTheory.red_surj i h' hm z
      obtain ⟨k, rfl⟩ := hy z'
      exact ⟨k, map_zsmul _ _ _⟩)
  refine ⟨⟨s, hc⟩, fun n y => ?_⟩
  obtain ⟨k, hk⟩ := hs (n + 1) ((EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).symm y)
  refine ⟨k, ?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact ((EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).symm_apply_eq.1 hk).trans (map_zsmul _ _ _)

theorem Gen.top (cup : St_cup ℓ) {i : ℕ} {g : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i} (hg : Gen g)
    (e : ∀ n, Nonempty (EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) i ≃ₗ[ZMod (ℓ ^ (n + 1))] ZMod (ℓ ^ (n + 1)))) : rat g ≠ 0 ∧ ∀ x, ∃ c : ℚ_[ℓ], x = c • rat g := by
  have hl : ℓ.Prime := Fact.out
  refine ⟨fun h => ?_, fun v => ?_⟩
  · obtain ⟨m, hm⟩ := cup.rat_eq g ((0 : ℤ_[ℓ]) • g) (by rw [cup.rat_smul, h, smul_zero])
    have h₁ := congrArg (fun x => level x m) hm
    simp only [cup.level_smul, zero_smul, smul_zero, map_pow, map_natCast] at h₁
    obtain ⟨f⟩ := e m
    obtain ⟨c, hc⟩ := hg m (f.symm 1)
    have h₀ : level (0 : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) m = 0 := map_zero (EtaleCohomologyTheory.levelCohomologyEquiv X (m + 1) i)
    have h₂ : ((ℓ ^ m : ℕ) : ZMod (ℓ ^ (m + 1))) = 0 := by
      have : (ℓ : ZMod (ℓ ^ (m + 1))) ^ m • f.symm 1 = 0 := by rw [hc, smul_comm, h₁]; simp [h₀]
      simpa using congrArg f this
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hl.one_lt] at h₂
    omega
  · obtain ⟨m, x, hx⟩ := cup.rat_surj v
    obtain ⟨c, rfl⟩ := hg.span cup x
    have : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.ne_zero)
    exact ⟨((ℓ : ℚ_[ℓ]) ^ m)⁻¹ * c, by rw [mul_smul, ← cup.rat_smul, ← hx, inv_smul_smul₀ this]⟩

theorem separated (n : ℕ) : (Space κ n).IsSeparated := (qs n).sep

variable (cup : St_cup ℓ) (sp : ∀ m, SpaceLevel (ZMod (ℓ ^ (m + 1))) κ)
include cup sp

theorem step {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (hι : IsStandard ι) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ n) 2) (hx : Gen x) :
    ∃ x' : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ (n + 1)) 2, Gen x' ∧ pullInt ι 2 x' = x := by
  obtain ⟨g, hg⟩ := exists_gen (ℓ := ℓ) (X := Space κ (n + 1)) 2 (fun m => line (sp m) (i := 1) (by omega) _ (by simp))
    fun m => (sp m (n + 1)).2.1 _ (Or.inl (by decide))
  rcases n with _ | n
  · refine ⟨g, hg, cup.ext _ _ fun m => ?_⟩
    have := (sp m 0).2.1 ((2 : ℕ) : ℤ) (Or.inr (Or.inr (by simp)))
    exact Subsingleton.elim _ _
  have bij := fun m => (sp m (n + 1)).2.2.2.1 ι hι ((2 : ℕ) : ℤ) (by omega)
  have hg' : Gen (pullInt ι 2 g) := fun m y => by
    obtain ⟨y', rfl⟩ := (bij m).2 y
    obtain ⟨c, rfl⟩ := hg m y'
    exact ⟨c, by rw [map_smul, cup.level_pull]⟩
  obtain ⟨c, hc⟩ := hg'.span cup x
  rw [← map_smul] at hc
  refine ⟨c • g, fun m y => ?_, hc.symm⟩
  obtain ⟨a, ha⟩ := hx m (puL _ ι _ y)
  exact ⟨a, (bij m).1 (by rw [ha, map_smul, ← cup.level_pull, ← hc])⟩

theorem powers {d : ℕ} (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ d) 2) (hx : Gen x) :
    ∀ i ≤ d, ∃ g : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ d) (2 * i), Gen g ∧ prod i (fun _ => rat x) = rat g
  | 0, _ => ⟨oneInt ℓ _, fun m y => by
      have := finite_coef (Λ := ZMod (ℓ ^ (m + 1))) ℓ (m + 1)
      obtain ⟨c, hc⟩ := h0 (sp m) d y
      exact ⟨c, hc.trans (congrArg (c • ·) (cup.level_one _ m).symm)⟩, rfl⟩
  | i + 1, hi => by
    obtain ⟨g, hg, e⟩ := powers x hx i (by omega)
    refine ⟨cupInt (2 * (i + 1)) (by omega) g x, fun m y => ?_, ?_⟩
    · obtain ⟨y', rfl⟩ := ((sp m d).2.2.2.2 (level x m) (hx m) i hi ((2 * i : ℕ) : ℤ) ((2 * (i + 1) : ℕ) : ℤ) (by omega) (by omega)).2 y
      obtain ⟨c, rfl⟩ := hg m y'
      exact ⟨c, by rw [cup.level_cup]; exact DerivedArrowOver.comp_smul _ _ _ _ _⟩
    · rw [← cup.rat_cup, ← e]; rfl

theorem family (maps : St_maps) (vanish : St_vanish) : ∃ x : ∀ n, EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ n) 2, (∀ n, Gen (x n)) ∧
    ∀ m n (ι : Space κ n ⟶ Space κ (n + 1)), IsStandard ι → puL _ ι _ (level (x (n + 1)) m) = level (x n) m := by
  choose ι hι using (maps κ).2.2.2
  choose F hF hF' using fun n => step cup sp (hι n)
  let x : ∀ n, {x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ n) 2 // Gen x} := fun n => Nat.rec (motive := fun n => {x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ n) 2 // Gen x})
    ⟨0, fun m y => by
      have := (sp m 0).2.1 ((2 : ℕ) : ℤ) (Or.inr (Or.inr (by simp)))
      exact ⟨0, Subsingleton.elim _ _⟩⟩ (fun n y => ⟨F n y.1 y.2, hF n y.1 y.2⟩) n
  refine ⟨fun n => (x n).1, fun n => (x n).2, fun m n ι' h' => ?_⟩
  have := separated (κ := κ) (n + 1)
  rw [(vanish.2 _ _ ι' (ι n) fun L _ s => ?_).1, ← cup.level_pull]
  · exact congrArg (level · m) (hF' n (x n).1 (x n).2)
  · obtain ⟨a, ha⟩ := exists_coords_field s
    exact (h'.2 _ s a ha).ext ((hι n).2 _ s a ha) (by rw [Category.assoc, Category.assoc, h'.1, (hι n).1])

end HyperAux

namespace HyperAux

variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ]

theorem linear_of {n N : ℕ} (τ : Fin (N + 1) → Fin (n + 1)) {k : Space κ n ⟶ Space κ N} (hk : k ≫ Space.π κ N = Space.π κ n)
    (h : ∀ (L : Type) [Field L] (ρ : κ →+* L) (s : Sp L ⟶ Space κ n) (a : Fin (n + 1) → L), s ≫ Space.π κ n = spectrumMap₂ ρ → HasCoords (B := .of L) s a →
      HasCoords (B := .of L) (s ≫ k) fun l => a (τ l)) : IsLinear (𝟙 _) k := by
  refine ⟨by rw [hk, Category.id_comp], Matrix.of fun l j => if τ l = j then 1 else 0, fun L _ ρ s a hs ha => ?_⟩
  rw [Category.id_comp] at hs
  rw [Category.comp_id] at ha
  convert h L ρ s a hs ha using 1
  funext l
  simp [Matrix.mulVec, dotProduct, apply_ite ρ]

theorem segre (maps : St_maps) (vanish : St_vanish) (sp : SpaceLevel Λ κ) (axes : ProjectiveProductAxesAndTopClasses Λ κ) (x : ∀ n, EtaleHypercohomology (done Λ (Space κ n)) 2)
    (lin : ∀ (T : Scheme.{0}) (n N : ℕ) (f : T ⟶ Space κ n) (k : T ⟶ Space κ N), IsLinear f k → puL Λ k 2 (x N) = puL Λ f 2 (x n))
    {T : Scheme.{0}} {n n' N : ℕ} {σ} {f : T ⟶ Space κ n} {g : T ⟶ Space κ n'} {k : T ⟶ Space κ N} (h : IsSegre σ f g k) :
    puL Λ k 2 (x N) = puL Λ f 2 (x n) + puL Λ g 2 (x n') := by
  obtain ⟨k₀, h₀, -⟩ := (maps κ).2.1 _ n n' (pullback.fst (Space.π κ n) (Space.π κ n')) (pullback.snd _ _) pullback.condition N σ
  obtain ⟨p, cp, hp⟩ := exists_pt κ n
  obtain ⟨p', cp', hp'⟩ := exists_pt κ n'
  let i : Space κ n ⟶ pullback (Space.π κ n) (Space.π κ n') := pullback.lift (𝟙 _) (Space.π κ n ≫ p') (by rw [Category.assoc, hp', Category.id_comp, Category.comp_id])
  let i' : Space κ n' ⟶ pullback (Space.π κ n) (Space.π κ n') := pullback.lift (Space.π κ n' ≫ p) (𝟙 _) (by rw [Category.assoc, hp, Category.id_comp, Category.comp_id])
  have e₁ : i ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have e₂ : i ≫ pullback.snd _ _ = Space.π κ n ≫ p' := pullback.lift_snd _ _ _
  have e₃ : i' ≫ pullback.fst _ _ = Space.π κ n' ≫ p := pullback.lift_fst _ _ _
  have e₄ : i' ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have l₁ : IsLinear (𝟙 _) (i ≫ k₀) := linear_of (fun l => (σ l).1) (by rw [Category.assoc, h₀.1, ← Category.assoc, e₁, Category.id_comp]) fun L _ ρ s a hs ha => by
    have := h₀.2.2 (.of L) (s ≫ i) a _ (by rwa [Category.assoc, e₁, Category.comp_id])
      (by rw [Category.assoc, e₂, ← Category.assoc, hs]; exact cp'.comp (CommRingCat.ofHom ρ))
    simpa only [map_one, mul_one, Category.assoc] using this
  have l₂ : IsLinear (𝟙 _) (i' ≫ k₀) := linear_of (fun l => (σ l).2) (by rw [Category.assoc, h₀.1, ← h₀.2.1, ← Category.assoc, e₄, Category.id_comp]) fun L _ ρ s a hs ha => by
    have := h₀.2.2 (.of L) (s ≫ i') _ a (by rw [Category.assoc, e₃, ← Category.assoc, hs]; exact cp.comp (CommRingCat.ofHom ρ))
      (by rwa [Category.assoc, e₄, Category.comp_id])
    simpa only [map_one, one_mul, Category.assoc] using this
  have U := axes.1 n n' i i' p p' e₁ e₂ e₃ e₄ (puL Λ k₀ 2 (x N) - (puL Λ (pullback.fst _ _) 2 (x n) + puL Λ (pullback.snd _ _) 2 (x n')))
    (by rw [map_sub, map_add, ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp', lin _ _ _ _ _ l₁, e₁, e₂, const_zero sp _ _ (by norm_num), add_zero, sub_self])
    (by rw [map_sub, map_add, ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp', lin _ _ _ _ _ l₂, e₃, e₄, const_zero sp _ _ (by norm_num), zero_add, sub_self])
  have := separated (κ := κ) N
  rw [(vanish.2 _ _ k (pullback.lift f g h.2.1.symm ≫ k₀) fun L _ s => ?_).1, EtaleCohomologyTheory.puL_comp', sub_eq_zero.1 U, map_add, ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp',
    pullback.lift_fst, pullback.lift_snd]
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
  obtain ⟨b, hb⟩ := exists_coords_field (s ≫ g)
  rw [← Category.assoc]
  exact (h.2.2 _ s a b ha hb).ext (h₀.2.2 _ (s ≫ pullback.lift f g h.2.1.symm) a b (by rwa [Category.assoc, pullback.lift_fst]) (by rwa [Category.assoc, pullback.lift_snd]))
    (by rw [Category.assoc, Category.assoc, Category.assoc, h₀.1, pullback.lift_fst_assoc, h.1])

end HyperAux

open HyperAux in
theorem st_hyper (cup : Cup) (maps : St_maps) (vanish : St_vanish) (space : All SpaceLevel) (axes : All ProjectiveProductAxesAndTopClasses) (join : All LinearMapsPreserveStableClasses) : St_hyper := by
  intro κ _ _ ℓ _ hl
  have cu := cup ℓ
  have sp := fun m => space (ZMod (ℓ ^ (m + 1))) ℓ (m + 1) κ hl
  obtain ⟨x, gen, std⟩ := family cu sp maps vanish
  have lin := fun m => (join (ZMod (ℓ ^ (m + 1))) ℓ (m + 1) κ hl).1 _ (fun n => level (x n) m) (std m)
  refine ⟨⟨fun n => rat (x n), fun h => ?_, fun h => ?_, fun d => ?_⟩⟩
  · rw [cu.rat_pull, cu.rat_pull]
    exact congrArg rat (cu.ext _ _ fun m => by rw [cu.level_pull, cu.level_pull]; exact lin m _ _ _ _ _ h)
  · rw [cu.rat_pull, cu.rat_pull, cu.rat_pull, ← cu.rat_add]
    refine congrArg rat (cu.ext _ _ fun m => ?_)
    rw [cu.level_add, cu.level_pull, cu.level_pull, cu.level_pull]
    exact segre maps vanish (sp m) (axes _ ℓ (m + 1) κ hl) (fun n => level (x n) m) (lin m) h
  · obtain ⟨g, hg, e⟩ := powers cu sp (x d) (gen d) d le_rfl
    rw [e]
    exact hg.top cu fun m => line (sp m) le_rfl _ (by omega)

end MainClauses.ArithmeticGeometry.Chow
