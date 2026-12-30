import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.UnramifiedImpliesGood
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.FrobeniusSemisimple

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms
open Matrix Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {v : Place K}

theorem specialise_holds : St_specialise := specialise place_above torsion_rigid base_hom

open GoodReductionLemmas in
theorem GoodReductionAt.reduction (h : GoodReductionAt A v) : ∃ g, Nonempty (Reduction A v g) := by
  obtain ⟨𝒜, pr, generic⟩ := h
  have := PModel.isDiscreteValuationRing v
  obtain ⟨g, hsm⟩ := (law 𝒜.X).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have hg : SmoothOfRelativeDimension g A.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback generic.isPullback hsm
  have hc := PModel.isCommMonObj 𝒜
  have hext := fun φ hφ => PModel.existsUnique_extension (K := K) base_hom 𝒜 generic φ hφ
  have h₂ := specialise_holds
  have h₃ := frobenius_end
  have h₄ := MainClauses.AbelianCuspForms.count
  refine ⟨g, ?_⟩
  have := finite_residue v
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  obtain ⟨A₀, pr₀, special, hs₀⟩ := base_change.1 _ _ (IsLocalRing.residue (ringAt v)) 𝒜.X
  obtain ⟨B, pr₁, geometric, hs₁⟩ := base_change.1 _ _ (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))) A₀.X
  obtain ⟨F, -, -, hF⟩ := h₃ _ A₀
  obtain ⟨power, -, hcomm⟩ := hF 1
  rw [pow_one, card_residue] at power
  obtain ⟨u₀, a₀, b₀, c₀, d₀, e₀⟩ := exists_up special
  obtain ⟨u₁, a₁, b₁, c₁, d₁, e₁⟩ := exists_up geometric
  have hex : ∀ φ : A.X ⟶ A.X, ∃ Φ : 𝒜.X ⟶ 𝒜.X, IsMonHom φ → (IsMonHom Φ ∧ φ.left ≫ pr = pr ≫ Φ.left) ∧
      ∀ Ψ : 𝒜.X ⟶ 𝒜.X, IsMonHom Ψ ∧ φ.left ≫ pr = pr ≫ Ψ.left → Ψ = Φ := fun φ => by
    by_cases h : IsMonHom φ
    · obtain ⟨Φ, hΦ⟩ := hext φ h
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨𝟙 _, fun h' => absurd h' h⟩
  choose ext hE using hex
  have hbar : ∀ Φ : 𝒜.X ⟶ 𝒜.X, (u₁ (u₀ Φ)).left ≫ pr₁ ≫ pr₀ = pr₁ ≫ pr₀ ≫ Φ.left := fun Φ => by
    rw [← Category.assoc, a₁, Category.assoc, a₀]
  refine ⟨{
    𝒜 := 𝒜, pr := pr, generic := generic, smooth := hsm, A₀ := A₀, pr₀ := pr₀, special := special, card := card_residue v, cast_zero := cast_zero v
    B := B, pr₁ := pr₁, geometric := geometric, smoothB := hs₁ g (hs₀ g hsm), π₀ := F 1, power := power, π := u₁ (F 1), lifts := ⟨b₁ _ power.1, a₁ _⟩
    ext := ext, bar := fun φ => u₁ (u₀ (ext φ)), ext_spec := fun φ h => (hE φ h).1
    bar_spec := fun φ h => ⟨b₁ _ (b₀ _ (hE φ h).1.1), hbar _, by rw [← d₁, ← d₁, hcomm]⟩
    bar_ring := fun φ ψ h h' => ?_, bar_one := ?_, tate := fun ℓ _ T σ hℓ => ⟨inertia h₂ generic hc ℓ T σ hℓ, fun hσ => ?_⟩ }⟩
  · obtain ⟨⟨m, p⟩, -⟩ := hE φ h
    obtain ⟨⟨m', p'⟩, -⟩ := hE ψ h'
    constructor
    · rw [← (hE (φ * ψ) (isMonHom_mul φ ψ)).2 (ext φ * ext ψ) ⟨isMonHom_mul _ _,
        (generic.mul_left A.X 𝒜.X pr generic.isPullback.w φ ψ _ _ p.symm p'.symm).symm⟩, c₀, c₁]
    · rw [← (hE (φ ≫ ψ) inferInstance).2 (ext φ ≫ ext ψ) ⟨inferInstance, by
        rw [Over.comp_left, Over.comp_left, Category.assoc, p', ← Category.assoc, p, Category.assoc]⟩, d₀, d₁]
  · rw [← (hE (𝟙 A.X) inferInstance).2 (𝟙 _) ⟨inferInstance, by rw [Over.id_left, Over.id_left, Category.comp_id, Category.id_comp]⟩, e₀, e₁]
  · obtain ⟨S, h4, h5⟩ := frobenius h₂ h₄ hg generic hc special geometric (hs₁ g (hs₀ g hsm)) power (a₁ _) ℓ T σ hℓ hσ
    exact ⟨S, h4, fun φ M h h6 => h5 φ _ _ M (hE φ h).1.2 (hbar _) h6⟩

open WeilPolynomial in
theorem GoodReductionAt.weil (h : GoodReductionAt A v) : WeilAt A v := by
  obtain ⟨g, ⟨R⟩⟩ := h.reduction
  have h₂ := charpoly_holds
  have h₃ := (tree_of fromFermatFiles).weil_bound
  have h₄ := coordinates
  have hfin : Finite (IsLocalRing.ResidueField (ringAt v)) := Nat.finite_of_card_ne_zero (R.card ▸ residueFieldCard_place_ne_zero v)
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField (ringAt v))
  have : Fact p.Prime := ⟨CharP.char_is_prime (IsLocalRing.ResidueField (ringAt v)) p⟩
  have hc := fun α hα => h₂ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) p R.B g α R.smoothB hα
  choose! Pol hPol using hc
  refine ⟨Pol R.π, fun φ j => -(Pol (endIterate R.π j ≫ R.bar φ)).nextCoeff, ?_, ?_⟩
  · intro z hz
    have := h₃ _ R.A₀ R.B R.pr₁ R.π₀ R.π _ R.geometric (R.card ▸ R.power) R.lifts.2 (hPol _ R.lifts.1).2.2 z hz
    rw [this, R.card]
  intro ℓ _ n ρ S hℓ
  obtain ⟨T, e, hpt, hρ⟩ := (h₄ K ℓ A).2 _ ρ S
  have hℓ' : (ℓ : AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) ≠ 0 := fun h => hℓ ((R.cast_zero ℓ).1 h)
  have hconj : ∀ σ, e.conj (ρ σ) = Matrix.toLin' (T.ρ σ).val := fun σ => by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, hρ, e.apply_symm_apply, Matrix.toLin'_apply]
  intro σ hσ
  obtain ⟨C, hπ, hbar⟩ := (R.tate ℓ T σ hℓ).2 hσ
  refine ⟨?_, fun φ f j hφ hf => ?_⟩
  · rw [← e.charpoly_conj, hconj, Matrix.charpoly_toLin']
    exact ((hPol _ R.lifts.1).2.2 ℓ _ C _ hℓ' hπ).1
  have hM : T.Induces T φ (LinearMap.toMatrix' (e.conj f)) := fun x => by
    have := hf (e.symm x)
    rw [hpt, hpt, e.apply_symm_apply] at this
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearEquiv.conj_apply_apply]
    exact this.symm
  have hmon : IsMonHom (endIterate R.π j ≫ R.bar φ) := by
    have := isMonHom_iter R.B R.π R.lifts.1 j
    have := (R.bar_spec φ hφ).1
    infer_instance
  have hch := ((hPol _ hmon).2.2 ℓ _ C _ hℓ' (induces_comp R.B C _ _ _ _ (induces_iter R.B C _ _ hπ j) (hbar φ _ hφ hM))).1
  have he : e.conj (f * ρ σ ^ j) = Matrix.toLin' (LinearMap.toMatrix' (e.conj f) * (T.ρ σ).val ^ j) := by
    have h := map_mul (e.conjRingEquiv) f (ρ σ ^ j)
    rw [map_pow] at h
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_pow, ← hconj]
    exact h
  rw [← LinearMap.trace_conj' _ e, he, Matrix.trace_toLin'_eq, Matrix.trace_eq_neg_charpoly_nextCoeff, hch,
    Polynomial.nextCoeff_map (RingHom.injective_int _)]
  simp

theorem GoodReductionAt.torsion (h : GoodReductionAt A v) (m : ℕ) (hm : ↑m ∉ v.asIdeal) : TorsionUnramifiedAt A m v := by
  obtain ⟨𝒜, pr, generic⟩ := h
  rintro σ ⟨𝔓, h1, h2, h3⟩ y hy
  obtain ⟨red, -, hi, hg⟩ := specialise_holds K A v 𝒜 pr (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) 𝔓 generic
    (PModel.isCommMonObj 𝒜) h1 h2
  have e := hg σ 1 (RingHom.id _) one_pos (fun x => by rw [pow_one]; exact h3 x) (fun x => (pow_one x).symm) y (specAut σ ≫ y) rfl
  rw [CommRingCat.ofHom_id, Spec.map_id] at e
  have e' : red (specAut σ ≫ y) = red y := Over.OverMorphism.ext (e.trans (Category.id_comp _))
  refine mul_inv_eq_one.1 (hi m _ hm ?_ (by rw [map_mul, map_inv, e', mul_inv_cancel]))
  rw [Commute.mul_pow (GoodReductionLemmas.comm_points A _ _ _), inv_pow, ← MonObj.comp_pow, hy, MonObj.comp_one, inv_one, _root_.mul_one]

section tate
variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V}

theorem unramified_iff (S : TateModule A ρ) : (∀ σ, IsInertiaAt v σ → ρ σ = 1) ↔ ∀ j, TorsionUnramifiedAt A (ℓ ^ j) v := by
  refine ⟨fun h j σ hσ y hy => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨a, rfl⟩ := (S.range y).2 ⟨j, hy⟩
    rw [← S.galois, h σ hσ, Module.End.one_apply]
  · obtain ⟨T, e, hpt, hρ⟩ := (coordinates K ℓ A).2 _ ρ S
    have : (T.ρ σ).val = 1 := GoodReductionLemmas.eq_one_of_bounded _ fun x => (T.ker _).1 (by
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨j, hj⟩ := (S.range _).1 ⟨a, rfl⟩
      rw [ofAdd_sub, _root_.map_div, ← hρ, ← hpt, ← hpt, S.galois, h j σ hσ _ hj, div_self'])
    refine LinearMap.ext fun a => e.injective ?_
    rw [hρ, this, Matrix.one_mulVec, Module.End.one_apply]

omit [NumberField K] in
theorem infinite_of_pow {n : ℕ} (h1 : 1 < n) (hn : ↑n ∉ v.asIdeal) (h : ∀ j, TorsionUnramifiedAt A (n ^ j) v) :
    {m : ℕ | ↑m ∉ v.asIdeal ∧ TorsionUnramifiedAt A m v}.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective h1) fun j => ⟨GoodReductionLemmas.pow_notMem v hn j, h j⟩

theorem good_iff (hard : Hard) (S : TateModule A ρ) (hℓ : ↑ℓ ∉ v.asIdeal) : GoodReductionAt A v ↔ ∀ σ, IsInertiaAt v σ → ρ σ = 1 :=
  ⟨fun h => (unramified_iff S).2 fun j => h.torsion _ (GoodReductionLemmas.pow_notMem v hℓ j),
    fun h => hard K A v (infinite_of_pow (Fact.out : ℓ.Prime).one_lt hℓ ((unramified_iff S).1 h))⟩
end tate

omit [NumberField K] in
theorem exists_prime (v : Place K) (c : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ c < ℓ ∧ ↑ℓ ∉ v.asIdeal := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (c + 1)
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (p + 1)
  by_contra! h
  have co : IsCoprime (p : 𝓞 K) q := Nat.Coprime.cast ((Nat.coprime_primes pp qp).2 (by omega))
  obtain ⟨a, b, e⟩ := co
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ (h p pp hp)) (Ideal.mul_mem_left _ _ (h q qp (by omega)))))

theorem GoodReductionAt.factor (hard : Hard) (h : GoodReductionAt A v) {B : AbelianVariety K} (ψ : B.X ⟶ A.X) (φ : A.X ⟶ B.X) [IsMonHom ψ] {m : ℕ}
    (hm : 0 < m) (e : ψ ≫ φ = 𝟙 B.X ^ m) : GoodReductionAt B v := by
  obtain ⟨ℓ, p, lt, hℓ⟩ := exists_prime v m
  refine hard K B v (infinite_of_pow p.one_lt hℓ fun j σ hσ y hy => ?_)
  have h1 := h.torsion _ (GoodReductionLemmas.pow_notMem v hℓ j) σ hσ (y ≫ ψ) (by rw [← MonObj.pow_comp, hy, MonObj.one_comp])
  have h2 : (specAut σ ≫ y) ^ m = y ^ m := by
    have := congrArg (· ≫ φ) h1
    simpa only [Category.assoc, e, MonObj.comp_pow, Category.comp_id] using this
  have h3 : (specAut σ ≫ y) ^ ℓ ^ j = y ^ ℓ ^ j := by rw [← MonObj.comp_pow, hy, MonObj.comp_one]
  have co : m.Coprime (ℓ ^ j) := (Nat.coprime_of_lt_prime hm.ne' lt p).symm.pow_right j
  have cm := GoodReductionLemmas.comm_points B _ (specAut σ ≫ y) y⁻¹
  refine mul_inv_eq_one.1 ((pow_eq_one_iff_of_coprime co).1 ⟨?_, ?_⟩)
  · rw [Commute.mul_pow cm, h2, inv_pow, mul_inv_cancel]
  · rw [Commute.mul_pow cm, h3, inv_pow, mul_inv_cancel]

theorem result_of (hard : Hard) : Result := fun K _ _ A v => by
  obtain ⟨hH, -, hC, -⟩ := premisesFromTree (tree_of fromFermatFiles)
  refine ⟨?_, fun ℓ _ V _ _ ρ S => good_iff hard S, fun B φ h1 h2 h3 => ?_, GoodReductionAt.weil⟩
  · obtain ⟨ℓ, p, -, hℓ⟩ := exists_prime v 0
    tfae_have 1 → 2 := GoodReductionAt.torsion
    tfae_have 2 → 3 := fun h => infinite_of_pow p.one_lt hℓ fun j => h _ (GoodReductionLemmas.pow_notMem v hℓ j)
    tfae_have 3 → 1 := hard K A v
    tfae_have 1 → 4 := fun h ℓ _ hℓ => by
      obtain ⟨g, r, -, H⟩ := hH K A
      obtain ⟨ρ, S, -⟩ := H ℓ
      exact ⟨_, ρ, S, (good_iff hard S hℓ).1 h⟩
    tfae_have 4 → 5 := fun h => ⟨ℓ, ⟨p⟩, hℓ, @h ℓ ⟨p⟩ hℓ⟩
    tfae_have 5 → 1 := fun ⟨ℓ, _, hℓ, _, _, S, h⟩ => (good_iff hard S hℓ).2 h
    tfae_finish
  · obtain ⟨ψ, m, _, hm, e₁, e₂⟩ := (hC K).inverse A B φ h1 h2 h3
    exact ⟨fun h => h.factor hard ψ φ hm e₂, fun h => h.factor hard φ ψ hm e₁⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
