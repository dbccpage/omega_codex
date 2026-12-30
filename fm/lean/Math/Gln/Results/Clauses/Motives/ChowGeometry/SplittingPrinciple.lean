import Gln.Results.Clauses.Motives.ChowGeometry.SplittingPrincipleLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace SplittingPrinciple

variable {S : Scheme.{0}} {K κ : Type} [Field K] [Field κ] {d n : ℕ}

theorem step (graph : St_graph) {t : S ⟶ Sp κ} (ht : IsPrime d t) {η : Sp K ⟶ S} (hη : Gen η) {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    ∃ (S' : Scheme.{0}) (ρ : S' ⟶ S) (k : S' ⟶ Space κ n) (η' : Sp K ⟶ S'), IsPrime d (ρ ≫ t) ∧ IsBirational ρ ∧ k ≫ Space.π κ n = ρ ≫ t ∧
      Gen η' ∧ η' ≫ ρ = η ∧ HasCoords (B := .of K) (η' ≫ k) x := by
  obtain ⟨B, j, φ, _, rfl, inj, frac⟩ := hη
  obtain ⟨a, c, hc, ha⟩ : ∃ (a : Fin (n + 1) → B) (c : K), c ≠ 0 ∧ ∀ l, φ.hom (a l) = c * x l := by
    choose a b hb e using fun l => frac (x l)
    refine ⟨fun l => a l * ∏ m ∈ Finset.univ.erase l, b m, ∏ m, φ.hom (b m), Finset.prod_ne_zero_iff.2 fun m _ => hb m, fun l => ?_⟩
    rw [map_mul, map_prod, ← e, mul_assoc, Finset.mul_prod_erase _ (fun m => φ.hom (b m)) (Finset.mem_univ l), mul_comm]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  have unit : IsUnit (φ.hom (a i)) := by
    rw [ha]
    exact IsUnit.mk0 _ (mul_ne_zero hc hi)
  let β : B ⟶ .of (Localization.Away (a i)) := CommRingCat.ofHom (algebraMap _ _)
  let φ' : CommRingCat.of (Localization.Away (a i)) ⟶ .of K := CommRingCat.ofHom (IsLocalization.Away.lift (a i) unit)
  have hφ (y : B) : φ'.hom (β.hom y) = φ.hom y := IsLocalization.Away.lift_eq (a i) unit y
  have comp : β ≫ φ' = φ := CommRingCat.hom_ext (RingHom.ext hφ)
  have : IsOpenImmersion (Spec.map β) := IsOpenImmersion.of_isLocalization (a i)
  have inj' : Function.Injective φ'.hom := (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (a i)) φ'.hom).2 fun y z =>
    ⟨congrArg _, fun e => congrArg _ (inj ((hφ y).symm.trans (e.trans (hφ z))))⟩
  obtain ⟨g, hg, base⟩ := exists_of_coords (a := fun l => β.hom (a l)) ((Spec.map β ≫ j) ≫ t) (i := i) (IsLocalization.Away.algebraMap_isUnit (a i))
  have hη : Spec.map φ' ≫ Spec.map β ≫ j = Spec.map φ ≫ j := by rw [← Category.assoc, ← Spec.map_comp, comp]
  have opn : IsOpenImmersion (Spec.map β ≫ j) := inferInstance
  generalize Spec.map β ≫ j = j₁ at base hη opn
  have ne : Nonempty j₁.opensRange := ⟨⟨_, Spec.map φ' default, rfl⟩⟩
  obtain ⟨S', ρ, k, h, prime, iso, hk, -⟩ := (graph κ).2.1 d S t j₁.opensRange n (j₁.isoOpensRange.inv ≫ g) ht ne (by
    rw [Category.assoc, base, Scheme.Hom.isoOpensRange_inv_comp_assoc])
  refine ⟨S', ρ, k, _, prime, ⟨_, ne, iso⟩, h.symm, ⟨_, j₁.isoOpensRange.hom ≫ inv (ρ ∣_ j₁.opensRange) ≫ (ρ ⁻¹ᵁ j₁.opensRange).ι, φ',
    inferInstance, rfl, inj', fun y => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, q, hq, e⟩ := frac y
    exact ⟨β.hom p, β.hom q, by rwa [hφ], by rwa [hφ, hφ]⟩
  · simp only [Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, Scheme.Hom.isoOpensRange_hom_ι, hη]
  · simp only [Category.assoc]
    rw [hk, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    have := (hg.comp φ').scale (IsUnit.mk0 _ (inv_ne_zero hc))
    simpa only [hφ, ha, inv_mul_cancel_left₀ hc] using this

def Spans (η : Sp K ⟶ S) (T : Submodule K (Fin (n + 1) → K)) (C : ∀ (L : Type) [Field L], (Sp L ⟶ S) → Set (Fin (n + 1) → L)) : Prop :=
  ∀ (L : Type) [Field L] (s : Sp L ⟶ S), ∃ (A : CommRingCat.{0}) (g : Spec A ⟶ S) (φ : A ⟶ .of K) (ψ : A ⟶ .of L), IsOpenImmersion g ∧
    Spec.map φ ≫ g = η ∧ Spec.map ψ ≫ g = s ∧
      C L s ⊆ Submodule.span L {w | ∃ v : Fin (n + 1) → A, (fun l => φ.hom (v l)) ∈ T ∧ w = fun l => ψ.hom (v l)}

theorem splits (graph : St_graph) (r : ℕ) : ∀ (n : ℕ) (S : Scheme.{0}) (t : S ⟶ Sp κ) (η : Sp K ⟶ S) (T : Submodule K (Fin (n + 1) → K))
    (C : ∀ (L : Type) [Field L], (Sp L ⟶ S) → Set (Fin (n + 1) → L)), IsPrime d t → Gen η → Module.finrank K T ≤ r → Spans η T C →
      ∃ (S' : Scheme.{0}) (ρ : S' ⟶ S), IsPrime d (ρ ≫ t) ∧ IsBirational ρ ∧ Splits (ρ ≫ t) r n fun L _ s => C L (s ≫ ρ) := by
  induction r with
  | zero =>
    intro n S t η T C ht hη hT hC
    have := ht.1
    obtain rfl : T = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hT)
    refine ⟨S, 𝟙 S, by rwa [Category.id_comp], ⟨⊤, ⟨⟨η default, trivial⟩⟩, inferInstance⟩, fun L _ s => ?_⟩
    obtain ⟨A, g, φ, ψ, _, rfl, -, sub⟩ := hC L (s ≫ 𝟙 S)
    refine sub.trans (show _ ≤ (⊥ : Submodule L _) from Submodule.span_le.2 ?_)
    rintro _ ⟨v, hv, rfl⟩
    funext l
    by_contra ne
    have mem : Spec.map ψ default ∈ (PrimeSpectrum.basicOpen (v l) : (Spec A).Opens) := fun h =>
      (default : Sp L).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.mk0 _ ne))
    obtain ⟨z, hz, e⟩ := hη.mem (g ''ᵁ (PrimeSpectrum.basicOpen (v l) : (Spec A).Opens)).isOpen ⟨_, _, mem, rfl⟩
    rw [Scheme.Hom.comp_apply] at e
    obtain rfl := g.isOpenEmbedding.injective e
    have zero : φ.hom (v l) = 0 := congrFun hv l
    exact hz (show φ.hom (v l) ∈ (default : Sp K).asIdeal from zero ▸ zero_mem _)
  | succ r ih =>
    intro n S t η T C ht hη hT hC
    obtain ⟨x, hx, drop⟩ := exists_drop T hT
    obtain ⟨S', ρ, k, η', ht', bir, base, hη', rfl, hk⟩ := step graph ht hη hx
    have := ht'.1
    obtain ⟨S'', ρ', ht'', bir', split⟩ := ih (sq n) S' (ρ ≫ t) η' (T.map (wedgeMap x))
      (fun L _ s => {w' | ∃ a w, HasCoords (B := .of L) (s ≫ k) a ∧ w ∈ C L (s ≫ ρ) ∧ w' = wedge a w}) ht' hη' drop (by
        intro L _ s
        obtain ⟨A, g, φ, ψ, _, hφ, hψ, sub⟩ := hC L (s ≫ ρ)
        obtain ⟨A', g', β, φ', ψ', a, opn, rfl, rfl, rfl, e, ha⟩ := near ρ k hη' s g ψ hψ
        obtain rfl : β ≫ φ' = φ := Spec.map_injective ((cancel_mono g).1 (e.trans hφ.symm))
        refine ⟨A', g', φ', ψ', opn, rfl, rfl, ?_⟩
        rintro _ ⟨a', w, ha', hw, rfl⟩
        obtain ⟨u, -, hu⟩ := (SegreEmbedding.coords_comp ha ψ').exists_unit ha'
        obtain ⟨u', -, hu'⟩ := hk.exists_unit (SegreEmbedding.coords_comp ha φ')
        obtain rfl := funext hu
        rw [wedge_scale]
        refine Submodule.smul_mem _ _ ((Submodule.map_span_le (wedgeMap fun l => ψ'.hom (a l)) _ _).2 ?_ ⟨w, sub hw, rfl⟩)
        rintro _ ⟨v, hv, rfl⟩
        refine Submodule.subset_span ⟨wedge a fun l => β.hom (v l), ?_, (map_wedge ψ'.hom a fun l => β.hom (v l)).symm⟩
        rw [map_wedge, funext hu', wedge_scale]
        exact Submodule.smul_mem _ _ ⟨_, hv, rfl⟩)
    refine ⟨S'', ρ' ≫ ρ, by rwa [Category.assoc], birational_comp bir' bir, ρ' ≫ k, by rw [Category.assoc, Category.assoc, base], ?_⟩
    simpa only [Category.assoc] using split

theorem exists_tangent_frame {X : Scheme.{0}} (e : X ⟶ Space κ n) [IsClosedImmersion e] [SmoothOfRelativeDimension d (e ≫ Space.π κ n)] (p : X) :
    ∃ (A : CommRingCat.{0}) (g : Spec A ⟶ X) (v : Fin d → Fin (sq n + 1) → A), IsOpenImmersion g ∧ p ∈ Set.range g ∧
      ∀ (L : Type) [Field L] (ψ : A ⟶ .of L), (∀ i, (fun l => ψ.hom (v i l)) ∈ tangents e L (Spec.map ψ ≫ g)) ∧
        tangents e L (Spec.map ψ ≫ g) ⊆ Submodule.span L (Set.range fun i l => ψ.hom (v i l)) := by
  obtain ⟨B, _, _, j, u, ⟨z, rfl⟩, opn, base, _, hu, -⟩ := CoordinateChartCover.exists_chart (n := d) e p
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨z⟩
  obtain ⟨D, hD⟩ := exists_frame κ B d
  refine ⟨_, j, fun i => wedge u fun l => D i (u l), opn, ⟨z, rfl⟩, fun L _ ψ => ⟨fun i => ?_, ?_⟩⟩
  · refine ⟨spectrumMap₂ (vector ψ.hom (D i)) ≫ j, _, ⟨?_, ?_⟩, SegreEmbedding.coords_comp hu (CommRingCat.ofHom (vector ψ.hom (D i))), map_wedge ψ.hom _ _⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      rfl
    · simp only [Category.assoc]
      rw [base, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => TrivSqZeroExt.ext rfl ?_))
      exact (congrArg ψ.hom ((D i).map_algebraMap r)).trans (map_zero _)
  · rintro _ ⟨y, c, ⟨h, h'⟩, hc, rfl⟩
    obtain ⟨θ, rfl⟩ := factor j y (spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom default) (fun q b hb => by
      have zero : TrivSqZeroExt.fst b = 0 := by
        by_contra ne
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (IsUnit.mk0 _ ne)))
      exact show TrivSqZeroExt.fst b ∈ (default : Sp L).asIdeal from zero ▸ zero_mem _) (by
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩)
    rw [← Category.assoc, cancel_mono, ← Spec.map_comp] at h
    obtain rfl := Spec.map_injective h
    simp only [Category.assoc] at h'
    rw [base, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h'
    obtain ⟨γ, hγ⟩ := hD L θ.hom fun r => congrArg TrivSqZeroExt.snd (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h')) r)
    obtain ⟨μ, -, hμ⟩ := (SegreEmbedding.coords_comp hu θ).exists_unit hc
    refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨fun i => μ.fst ^ 2 * γ i, funext fun l => ?_⟩
    have val (b : B) : (θ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom).hom b = (θ.hom b).fst := rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wedge, map_sub, map_mul, val, hμ, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, hγ]
    generalize (θ.hom (u (pair n l).1)).fst = a₁
    generalize (θ.hom (u (pair n l).2)).fst = a₂
    have e (p q : Fin d → L) : ∑ i, μ.fst ^ 2 * γ i * (a₁ * q i - p i * a₂) = μ.fst ^ 2 * (a₁ * ∑ i, γ i * q i - (∑ i, γ i * p i) * a₂) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring

theorem flag (graph : St_graph) {d' : ℕ} {X Z : Scheme.{0}} (e : X ⟶ Space κ n) [IsClosedImmersion e] (smooth : SmoothOfRelativeDimension d (e ≫ Space.π κ n))
    (b : Z ⟶ X) (prime : IsPrime d' (b ≫ e ≫ Space.π κ n)) : ∃ (S : Scheme.{0}) (ρ : S ⟶ Z), IsPrime d' (ρ ≫ b ≫ e ≫ Space.π κ n) ∧ IsBirational ρ ∧
      Splits (ρ ≫ b ≫ e ≫ Space.π κ n) d (sq n) fun L _ s => tangents e L (s ≫ ρ ≫ b) := by
  have := prime.1
  obtain ⟨K, _, η, hη⟩ := exists_gen (S := Z)
  have key := splits graph d (sq n) Z _ η (Submodule.span K (tangents e K (η ≫ b))) (fun L _ s => tangents e L (s ≫ b)) prime hη ?_ ?_
  · simpa only [Category.assoc] using key
  · obtain ⟨A, g, v, _, mem, h⟩ := exists_tangent_frame (d := d) e ((η ≫ b) default)
    obtain ⟨φ, hφ⟩ := factor_field g _ mem
    rw [← hφ]
    exact (Submodule.finrank_mono (Submodule.span_le.2 (h K φ).2)).trans ((finrank_range_le_card _).trans (Fintype.card_fin d).le)
  · intro L _ s
    obtain ⟨A, g, v, _, mem, h⟩ := exists_tangent_frame (d := d) e ((s ≫ b) default)
    obtain ⟨ψ, hψ⟩ := factor_field g _ mem
    obtain ⟨A', g', β, φ', ψ', -, opn, h₁, h₂, rfl, h₃, -⟩ := near b (b ≫ e) hη s g ψ hψ
    refine ⟨A', g', φ', ψ', opn, h₁, h₂, ?_⟩
    rw [← h₃]
    refine subset_trans (hψ ▸ (h L (β ≫ ψ')).2) (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨fun l => β.hom (v i l), Submodule.subset_span ((h K (β ≫ φ')).1 i), rfl⟩

end SplittingPrinciple

theorem st_flag (graph : St_graph) : St_flag := fun _ _ _ _ _ e _ smooth _ b prime => SplittingPrinciple.flag graph e smooth b prime

end MainClauses.ArithmeticGeometry.Chow
