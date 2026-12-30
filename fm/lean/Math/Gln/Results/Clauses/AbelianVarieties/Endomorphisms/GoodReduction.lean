import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GoodReductionLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix
open scoped Classical

namespace GoodReductionLemmas
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {v : Place K} {𝒜 : AbelianScheme (ringAt v)} {pr : A.X.left ⟶ 𝒜.X.left}

theorem comm_points {F : Type} [Field F] (A : AbelianVariety F) (T : Over (Spec (.of F))) (x y : T ⟶ A.X) : x * y = y * x := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  exact mul_comm x y

theorem inertia (hs : St_specialise) (generic : IsBaseChange (ringAt v).subtype 𝒜.X A.X pr) (hc : IsCommMonObj 𝒜.X) (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ A) (σ : GaloisGroup K)
    (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) (hσ : IsInertiaAt v σ) : T.ρ σ = 1 := by
  obtain ⟨𝔓, h1, h2, h3⟩ := hσ
  obtain ⟨red, -, hi, hg⟩ := hs K A v 𝒜 pr (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) 𝔓 generic hc h1 h2
  refine Units.ext (eq_one_of_bounded _ fun x => (T.ker _).1 ?_)
  obtain ⟨m, hm⟩ := (T.range _).1 ⟨Multiplicative.ofAdd ((T.ρ σ).val *ᵥ x - x), rfl⟩
  refine hi (ℓ ^ m) _ (pow_notMem v hℓ m) hm ?_
  have e := hg σ 1 (RingHom.id _) one_pos (fun x => by rw [pow_one]; exact h3 x) (fun x => (pow_one x).symm) _ _ (T.gal σ x)
  rw [CommRingCat.ofHom_id, Spec.map_id] at e
  have e' : red (T.p (.ofAdd ((T.ρ σ).val *ᵥ x))) = red (T.p (.ofAdd x)) := Over.OverMorphism.ext (e.trans (Category.id_comp _))
  rw [ofAdd_sub, map_div, div_eq_mul_inv, map_mul, map_inv, e', mul_inv_cancel]

theorem frobenius (hs : St_specialise) (hn : St_count) {g : ℕ} (hg : SmoothOfRelativeDimension g A.X.hom) (generic : IsBaseChange (ringAt v).subtype 𝒜.X A.X pr) (hc : IsCommMonObj 𝒜.X)
    {A₀ : AbelianVariety (IsLocalRing.ResidueField (ringAt v))} {pr₀ : A₀.X.left ⟶ 𝒜.X.left} (special : IsBaseChange (IsLocalRing.residue (ringAt v)) 𝒜.X A₀.X pr₀)
    {B : AbelianVariety (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))} {pr₁ : B.X.left ⟶ A₀.X.left} (geometric : IsBaseChange (algebraMap _ _) A₀.X B.X pr₁)
    (hB : SmoothOfRelativeDimension g B.X.hom) {π₀ : A₀.X ⟶ A₀.X} (power : IsPowerMap A₀ π₀ (ResidueFieldCard₂ v)) {π : B.X ⟶ B.X} (lifts : π.left ≫ pr₁ = pr₁ ≫ π₀.left)
    (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ A) (σ : GaloisGroup K) (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) (hσ : IsFrobeniusAt v σ) :
    ∃ S : Coord ℓ T.N B.Pt, S.Induces S (· ≫ π) (T.ρ σ).val ∧ ∀ (φ : A.X ⟶ A.X) (Φ : 𝒜.X ⟶ 𝒜.X) (ψ : B.X ⟶ B.X) (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]), φ.left ≫ pr = pr ≫ Φ.left →
      ψ.left ≫ pr₁ ≫ pr₀ = pr₁ ≫ pr₀ ≫ Φ.left → T.Induces T φ M → S.Induces S (· ≫ ψ) M := by
  obtain ⟨𝔓, h1, h2, h3⟩ := hσ
  obtain ⟨red, hφ, hi, hG⟩ := hs K A v 𝒜 pr (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) 𝔓 generic hc h1 h2
  have both := base_change.2 _ _ _ _ _ _ _ _ _ _ special geometric
  obtain ⟨e, he⟩ : ∃ e : B.Pt ≃* (specAlongRingHom ((algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))).comp (IsLocalRing.residue (ringAt v))) ⟶ 𝒜.X),
      ∀ y, (e y).left = y.left ≫ pr₁ ≫ pr₀ :=
    both.points (specAlong (algebraMap _ _)) _ (by
      change _ = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  let r : A.BarPt →* B.Pt := e.symm.toMonoidHom.comp red
  have hr : ∀ y, (r y).left ≫ pr₁ ≫ pr₀ = (red y).left := fun y => by
    rw [← he]
    exact congrArg (·.left) (e.apply_symm_apply (red y))
  have hri : ∀ (m : ℕ) y, y ^ ℓ ^ m = 1 → r y = 1 → y = 1 := fun m y hy h => hi (ℓ ^ m) y (pow_notMem v hℓ m) hy (e.symm.map_eq_one_iff.1 h)
  have hp : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  let S : Coord ℓ T.N B.Pt :=
    { p := r.comp T.p
      ker := fun x => by
        rw [← T.ker, MonoidHom.comp_apply]
        obtain ⟨m, hm⟩ := (T.range _).1 ⟨Multiplicative.ofAdd x, rfl⟩
        exact ⟨hri m _ hm, fun h => by rw [h, map_one]⟩
      range := fun z => by
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨m, hm⟩ := (T.range _).1 ⟨x, rfl⟩
          exact ⟨m, by rw [MonoidHom.comp_apply, ← map_pow, hm, map_one]⟩
        · rintro ⟨m, hm⟩
          obtain ⟨y, hy, rfl⟩ := torsion_surjective (comm_points A _) r (ℓ ^ m) ((ℓ ^ m) ^ (2 * g)) (pow_ne_zero _ (pow_ne_zero _ hp)) (hri m)
            (hn K _ _ A g _ hg (Nat.cast_ne_zero.2 (pow_ne_zero _ hp))) (hn _ _ _ B g _ hB fun h => pow_notMem v hℓ m ((cast_zero v _).1 h)) z hm
          obtain ⟨x, rfl⟩ := (T.range y).2 ⟨m, hy⟩
          exact ⟨x, rfl⟩ }
  refine ⟨S, fun x => both.hom_ext ?_, fun φ Φ ψ M h4 h5 h6 x => both.hom_ext ?_⟩
  · have := finite_residue v
    obtain ⟨τ, hτ⟩ := exists_power (IsLocalRing.ResidueField (ringAt v)) (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))
    rw [card_residue] at hτ
    change (r (T.p _)).left ≫ pr₁ ≫ pr₀ = ((r (T.p (.ofAdd x))).left ≫ π.left) ≫ pr₁ ≫ pr₀
    rw [hr, hG σ (ResidueFieldCard₂ v) τ (residueFieldCard_pos v) h3 hτ _ _ (T.gal σ x), ← hr]
    generalize r (T.p (.ofAdd x)) = z
    obtain ⟨e₁, he₁⟩ : ∃ e₁ : B.Pt ≃* (specAlong (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))) ⟶ A₀.X), ∀ y, (e₁ y).left = y.left ≫ pr₁ :=
      geometric.points (specAlong (algebraMap _ _)) _ (by
        change _ = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _
        rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
    have h7 := power.2 _ _ τ hτ (e₁ z)
    rw [Over.comp_left, he₁] at h7
    have h8 := congrArg (· ≫ pr₀) h7
    simp only [Category.assoc] at h8 ⊢
    rw [reassoc_of% lifts]
    exact h8.symm
  · change (r (T.p _)).left ≫ pr₁ ≫ pr₀ = ((r (T.p (.ofAdd x))).left ≫ ψ.left) ≫ pr₁ ≫ pr₀
    rw [hr, h6 x, hφ φ Φ h4, Category.assoc, h5, Over.comp_left, ← hr]
    simp only [Category.assoc]
end GoodReductionLemmas

open GoodReductionLemmas in
theorem reduction (h₁ : St_good_model) (h₂ : St_specialise) (h₃ : St_frobenius_end) (h₄ : St_count) : St_reduction := by
  intro K _ _ A g hg
  filter_upwards [h₁ K A g hg] with v ⟨𝒜, pr, generic, hsm, hc, hext⟩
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

end MainClauses.AbelianCuspForms
