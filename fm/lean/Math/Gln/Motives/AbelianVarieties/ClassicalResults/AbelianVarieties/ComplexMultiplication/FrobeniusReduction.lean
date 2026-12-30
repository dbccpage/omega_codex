import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IntegralTrace
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Basic
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat Same)
open MainClauses.AbelianCuspForms (Coord AbelianScheme specAlongRingHom)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open VersalFamily (AV Fibre Univ Unif Choice Moves cpt sp toAbelianScheme E)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp ext_of_injective pt_injective residue_iff)
open VersalFamily.LSpecialAux (points comm)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FrobeniusHomReduction

theorem ext_torsion {k : Type} [Field k] [IsAlgClosed k] {A B : AV k} {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : (ℓ : k) ≠ 0) {φ ψ : A.X ⟶ B.X}
    (h : ∀ y : A.Pt, (∃ m : ℕ, y ^ ℓ ^ m = 1) → y ≫ φ = y ≫ ψ) : φ = ψ := by
  obtain ⟨C, i, j, p, q, -, -, hp, -, ip, jq, -⟩ := MainClauses.AbelianCuspForms.product k A B
  have h1 : p ≫ φ ≫ j = p ≫ ψ ≫ j := MainClauses.AbelianCuspForms.torsion_dense _ C ℓ _ _ hℓ hk fun y ⟨m, hm⟩ => by
    have := h (y ≫ p) ⟨m, by rw [← MonObj.pow_comp, hm, MonObj.one_comp]⟩
    simpa only [Category.assoc] using congrArg (· ≫ j) this
  have := congrArg (fun z => i ≫ z ≫ q) h1
  simpa only [Category.assoc, jq, Category.comp_id, reassoc_of% ip] using this

section
variable {R O : Type} [CommRing R] [CommRing O] {𝒳 : AbelianScheme R}

theorem exists_res {k : Type} [Field k] (α : R →+* O) (h : O →+* k) {ψ : R →+* k} (hψ : h.comp α = ψ) (F : Fibre 𝒳 ψ) :
    ∃ r : (specAlongRingHom α ⟶ 𝒳.X) →* F.B.Pt, ∀ y, F.pt (r y) = sp h ≫ y.left := by
  obtain ⟨e, he⟩ := points F
  refine ⟨e.symm.toMonoidHom.comp (pointsAlong 𝒳.X α h _ hψ), fun y => ?_⟩
  rw [← he]
  exact congrArg (fun z : specAlongRingHom _ ⟶ 𝒳.X => z.left) (e.apply_symm_apply (pointsAlong 𝒳.X α h _ hψ y))

theorem exists_same {K k : Type} [Field K] [Field k] {β : R →+* O} {i : O →+* K} {h : O →+* k} {χ : R →+* K} (hχ : i.comp β = χ)
    (G : Fibre 𝒳 χ) (F : Fibre 𝒳 (h.comp β)) {y₁ y₂ : Spec (.of O) ⟶ 𝒳.X.left} (o₁ : y₁ ≫ 𝒳.X.hom = sp β) (o₂ : y₂ ≫ 𝒳.X.hom = sp β)
    {z₁ z₂ : G.B.Pt} {w : F.B.Pt} {n : ℕ} (a₁ : G.pt z₁ = sp i ≫ y₁) (a₂ : G.pt z₂ = sp i ≫ y₂) (b₁ : F.pt (w ^ n) = sp h ≫ y₁)
    (b₂ : F.pt w = sp h ≫ y₂) : ∃ y y₀ : Spec (.of O) ⟶ 𝒳.X.left, y ≫ 𝒳.X.hom = sp β ∧ y₀ ≫ 𝒳.X.hom = sp β ∧
      sp i ≫ y = G.pt (z₁ / z₂ ^ n) ∧ sp i ≫ y₀ = G.pt 1 ∧ sp h ≫ y = sp h ≫ y₀ := by
  obtain ⟨r, hr⟩ := exists_res β i hχ G
  obtain ⟨t, ht⟩ := exists_res β h rfl F
  let x₁ : specAlongRingHom β ⟶ 𝒳.X := Over.homMk y₁ o₁
  let x₂ : specAlongRingHom β ⟶ 𝒳.X := Over.homMk y₂ o₂
  have c₁ : r x₁ = z₁ := pt_injective G ((hr x₁).trans a₁.symm)
  have c₂ : r x₂ = z₂ := pt_injective G ((hr x₂).trans a₂.symm)
  have d₁ : t x₁ = w ^ n := pt_injective F ((ht x₁).trans b₁.symm)
  have d₂ : t x₂ = w := pt_injective F ((ht x₂).trans b₂.symm)
  refine ⟨(x₁ / x₂ ^ n).left, (1 : specAlongRingHom β ⟶ 𝒳.X).left, Over.w _, Over.w _, (hr _).symm.trans ?_, (hr _).symm.trans ?_,
    (ht _).symm.trans (Eq.trans ?_ (ht _))⟩
  · rw [_root_.map_div, map_pow, c₁, c₂]
  · rw [map_one]
  · rw [_root_.map_div, map_pow, d₁, d₂, div_self', map_one]
end

theorem exists_extension {R : Type} [CommRing R] {𝒳 : AbelianScheme R} {O : ValuationSubring Qbar} {α : R →+* O} {φ : R →+* Qbar}
    (hα : O.subtype.comp α = φ) (e : Qbar →+* ℂ) (F : Fibre 𝒳 φ) (G : Fibre 𝒳 (e.comp φ)) {g : ℕ}
    (hF : SmoothOfRelativeDimension g F.B.X.hom) (hG : SmoothOfRelativeDimension g G.B.X.hom) {m : ℕ} (hm : m ≠ 0) (z : G.B.Pt)
    (hz : z ^ m = 1) : ∃ y : specAlongRingHom α ⟶ 𝒳.X, G.pt z = sp (e.comp O.subtype) ≫ y.left := by
  obtain ⟨r, hr⟩ := exists_res φ e rfl G
  obtain ⟨c, -⟩ := points F
  have hi : Function.Injective r := fun a b t =>
    Over.OverMorphism.ext (ext_of_injective 𝒳 e e.injective _ _ ((hr a).symm.trans ((congrArg G.pt t).trans (hr b))))
  obtain ⟨x, -, hx⟩ := MainClauses.AbelianCuspForms.GoodReductionLemmas.torsion_surjective (comm F.B) (r.comp c.toMonoidHom) m (m ^ (2 * g)) (pow_ne_zero _ hm)
    (fun y _ t => c.map_eq_one_iff.1 (hi (t.trans r.map_one.symm)))
    (MainClauses.AbelianCuspForms.count _ _ _ F.B g m hF (Nat.cast_ne_zero.2 hm)) (MainClauses.AbelianCuspForms.count _ _ _ G.B g m hG (Nat.cast_ne_zero.2 hm)) z hz
  obtain ⟨y, hy⟩ := (MainClauses.AbelianCuspForms.PointSpecialisation.pointsAlong_bijective O 𝒳.X α φ hα).2 (c x)
  have h1 : sp O.subtype ≫ y.left = (c x).left := congrArg (fun z : specAlongRingHom _ ⟶ 𝒳.X => z.left) hy
  refine ⟨y, (congrArg G.pt hx).symm.trans ((hr (c x)).trans ((congrArg (sp e ≫ ·) h1.symm).trans ?_))⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ y.left) (sp_comp O.subtype e))

theorem torsion {B : AV ℂ} {g : ℕ} (u : Unif B g) (a : HomologyBasisIndex g → ℚ) : ∃ m : ℕ, m ≠ 0 ∧ u.e (.ofAdd (u.period fun i => a i)) ^ m = 1 := by
  refine ⟨∏ i, (a i).den, Finset.prod_ne_zero_iff.2 fun i _ => (a i).den_nz, ?_⟩
  rw [← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker]
  intro i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  refine ⟨c * (a i).num, ?_⟩
  have : ((a i).num : ℝ) = (a i).den * (a i : ℝ) := by exact_mod_cast (Rat.den_mul_eq_num (a i)).symm
  rw [hc, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, this]
  push_cast
  ring

theorem cpt_nsmul {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {M : Type} [Group M] (S : Coord ℓ (g + g) M) (N : Mx g ℤ_[ℓ]) (n : ℕ) (a : HomologyBasisIndex g → ℚ_[ℓ]) :
    cpt S ((n • N).map (↑) *ᵥ a) = cpt S (N.map (↑) *ᵥ a) ^ n := by
  have : (n • N).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = n • N.map (↑) := map_nsmul (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix n N
  rw [this, smul_mulVec]
  exact map_pow S.p (.ofAdd ((N.map (↑) *ᵥ a) ∘ finSumFinEquiv.symm)) n

end FrobeniusHomReduction
open RelativeFrobeniusTrace FrobeniusHomReduction

theorem hFrobRed (ℓ : ℕ) [Fact ℓ.Prime] (hW : VersalFamilyInputs ℓ) (hM : LModel) (hR : LReduce) (hF : RelativeFrobeniusMorphism) : HFrobRed ℓ := by
  obtain ⟨hCo, hSch, hOn, hL, hSpecial, hVal, hMeet, -, hChow, -⟩ := hW
  intro d W g B r f w σ x e S τ κ u L n hw hr hx hint hσ hS hτ hκ hu hn a b hab
  have : Fact r.Prime := ⟨hw.prime⟩
  have hβ := B.isUnit_betti hx e
  have hsame := hκ a b hab
  rw [show τ ∘ e ∘ x = e ∘ σ ∘ x from funext fun i => hτ _] at hsame
  obtain ⟨φ, rfl⟩ := (((hOn g d (W.U g)).2 Qbar).1 x).1 hx
  have p (χ : (W.U g).R →+* Qbar) : (W.family g).period (e ∘ (W.U g).co χ) = ((W.D g).unif (e.comp χ)).period := (W.D g).period_spec (e.comp χ)
  have co (χ : (W.U g).R →+* Qbar) (c : HomologyBasisIndex g → ℚ) :
      VersalFamily.IsCoords ((W.D g).toChoice.up (e.comp χ) (((W.D g).unif (e.comp χ)).period fun i => c i) ≫ (W.U g).𝒜.frame.toProj)
        (point (W.family g) (e ∘ (W.U g).co χ) c) := by
    rw [← p]; exact (W.D g).theta_spec (e.comp χ) _
  have hu' : ∀ a, L (((W.D g).unif (e.comp φ)).period a) = ((W.D g).unif (e.comp ((σ : Qbar →+* Qbar).comp φ))).period (intMat ℝ u *ᵥ a) :=
    fun a => by rw [← p, ← p]; exact hu a
  obtain ⟨O, hO, -, hunit, hfr, hk⟩ := hVal r w hw
  obtain ⟨h, hh⟩ := hk (AlgebraicClosure (ZMod r))
  obtain ⟨s, hs⟩ := hfr _ σ hσ
  have hℓ : IsUnit (ℓ : O) := hunit ℓ fun t => hr ((Nat.prime_dvd_prime_iff_eq hw.prime Fact.out).1 t)
  obtain ⟨α, hα⟩ := ((hOn g d (W.U g)).2 Qbar).2 O φ fun i => (hO _).2 (hint i)
  have e₁ : (algebraMap O Qbar).comp s = (σ : Qbar →+* Qbar).comp (algebraMap O Qbar) := RingHom.ext fun a => (hs a).1
  have e₂ : h.comp s = (iterateFrobenius _ r f).comp h := RingHom.ext fun a => by
    have := (hs a).2
    rw [← hh, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at this
    exact this.trans (iterateFrobenius_def ..).symm
  have e₃ : τ.comp (e.comp O.subtype) = (e.comp O.subtype).comp s := RingHom.ext fun a => (hτ _).trans (congrArg e (hs a).1.symm)
  have hα' : (σ : Qbar →+* Qbar).comp φ = O.subtype.comp (s.comp α) := by
    rw [← hα]; exact RingHom.ext fun a => (hs _).1.symm
  obtain ⟨hc, -, exists_place_above₆⟩ := hSch g _ _ (W.U g).𝒜
  obtain ⟨⟨F⟩, hg⟩ := exists_place_above₆ _ (h.comp α)
  obtain ⟨⟨F'⟩, hg'⟩ := exists_place_above₆ _ (h.comp (s.comp α))
  obtain ⟨T, hT⟩ := hSpecial g _ O Qbar _ _ α h φ _ ((W.D g).fq φ) F ((W.D g).tate φ) hc (hg F).1 hℓ hα.symm rfl
  obtain ⟨T', hT'⟩ := hSpecial g _ O Qbar _ _ (s.comp α) h _ _ ((W.D g).fq _) F' ((W.D g).tate _) hc (hg' F').1 hℓ hα' rfl
  obtain ⟨π, -, hπ⟩ := hF r f _ _ _ _ _ F F' (by rw [← RingHom.comp_assoc, e₂, RingHom.comp_assoc])
  obtain ⟨Φ, mΦ, hΦ⟩ := hChow g g _ _ _ _ u L.toContinuousLinearMap ((exists_place_above₆ ℂ _).2 _).1 ((exists_place_above₆ ℂ _).2 _).1 hu'
  obtain ⟨M'⟩ := (hM _ _ (toAbelianScheme (W.U g).𝒜) (s.comp α) α).1
  obtain ⟨⟨M⟩, hM'⟩ := hM _ _ (toAbelianScheme (W.U g).𝒜) α (s.comp α)
  obtain ⟨Ψ, mΨ, l⟩ := hR g d _ O _ _ _ _ e _ _ Φ M M' hα.symm hα' mΦ
  obtain ⟨Φ₀, m₀, l₀⟩ := ((hM' M M').2 Ψ mΨ).1 _ h _ _ F F' rfl rfl
  obtain ⟨N, hN, hN'⟩ := hom_red (W.D g).toChoice hL hM ((W.D g).betti_spec φ e) ((W.D g).betti_spec _ e) hT hT' hu' hΦ mΨ l m₀ l₀
  have hℓ' : (ℓ : AlgebraicClosure (ZMod r)) ≠ 0 := by
    have := (hℓ.map h).ne_zero
    rwa [map_natCast] at this
  have h₁ : (W.D g).gal σ ((W.U g).co φ) * (W.D g).betti ((W.U g).co φ) e = (W.D g).betti ((W.U g).co ((σ : Qbar →+* Qbar).comp φ)) e * S := hS
  rw [hn, Matrix.mul_smul, ← h₁, ← Matrix.smul_mul] at hN'
  obtain rfl : N = _ := hβ.mul_right_cancel hN'
  obtain rfl : Φ₀ = π ^ n := ext_torsion Fact.out hℓ' fun y hy => by
    obtain ⟨c, rfl⟩ := ((hL g _ T).2.2.1 y).2 hy
    rw [← hN, cpt_nsmul, MonObj.comp_pow]
    exact congrArg (· ^ n) (pt_injective F' ((gal_red _ e₁ e₂ hT hT' ((W.D g).gal_spec σ φ) c).trans (hπ _).symm))
  obtain ⟨m, hm, hz⟩ := torsion ((W.D g).unif (e.comp φ)) a
  obtain ⟨y, hy⟩ := exists_extension hα e ((W.D g).fq φ) ((W.D g).fc _) ((exists_place_above₆ _ _).2 _).1 ((exists_place_above₆ _ _).2 _).1 hm _ hz
  obtain ⟨t, ht⟩ := exists_res α h rfl F
  have o : y.left ≫ (toAbelianScheme (W.U g).𝒜).X.hom = sp α := Over.w y
  have v := ht y
  generalize t y = z at v
  have gen : ∃ y' : Spec (.of O) ⟶ (toAbelianScheme (W.U g).𝒜).X.left, y' ≫ (toAbelianScheme (W.U g).𝒜).X.hom = sp α ∧ F.pt z = sp h ≫ y' ∧
      (W.D g).toChoice.up (e.comp φ) (((W.D g).unif (e.comp φ)).period fun i => a i) = sp (e.comp O.subtype) ≫ y' := ⟨y.left, o, v, hy⟩
  clear o v hy y
  obtain ⟨y, o, v, hy⟩ := gen
  obtain ⟨y₁, o₁, hy₁⟩ := ((hM' M M').2 Ψ mΨ).2.1 y o
  have a₁ := hy₁ _ _ _ _ _ _ Φ _ l hy
  have b₁ := hy₁ _ _ _ _ _ _ _ _ l₀ v
  rw [MonObj.comp_pow] at b₁
  have hover {K : Type} [CommRing K] (c : Spec (.of K) ⟶ (W.U g).𝒜.A) :
      (c ≫ (W.U g).𝒜.frame.toProj) ≫ ProjSpace.π _ _ = c ≫ (W.U g).𝒜.f := by
    rw [Category.assoc, (W.U g).𝒜.frame.toProj_π]
  have a₂ : (W.D g).toChoice.up (e.comp ((σ : Qbar →+* Qbar).comp φ))
      (((W.D g).unif (e.comp ((σ : Qbar →+* Qbar).comp φ))).period fun i => b i) =
      sp (e.comp O.subtype) ≫ sp s ≫ y := by
    have k₁ := (hCo _ ℂ _).2.1 ℂ τ _ _ (co φ a)
    rw [← Category.assoc] at k₁
    have k₂ : sp τ ≫ sp (e.comp φ) = sp (e.comp ((σ : Qbar →+* Qbar).comp φ)) :=
      (sp_comp _ _).trans (congrArg sp (RingHom.ext fun c => hτ _))
    have k₃ := (VersalFamily.VersalFamilyBasic.same_iff hCo k₁ (co ((σ : Qbar →+* Qbar).comp φ) b) ((hover _).trans (((Category.assoc _ _ _).trans
      ((congrArg (sp τ ≫ ·) (VersalFamily.VersalFamilyBasic.pt_over ((W.D g).fc _) _)).trans (k₂.trans (VersalFamily.VersalFamilyBasic.pt_over ((W.D g).fc _) _).symm))).trans
        (hover _).symm))).1 hsame
    have := (W.U g).𝒜.frame_isClosedImmersion
    refine ((cancel_mono _).1 k₃).symm.trans ((congrArg (sp τ ≫ ·) hy).trans ?_)
    have k₄ : sp τ ≫ sp (e.comp O.subtype) ≫ y = sp (e.comp O.subtype) ≫ sp s ≫ y := by
      rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₃]
    exact k₄
  have b₂ : F'.pt (z ≫ π) = sp h ≫ sp s ≫ y := by
    rw [hπ, v, ← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₂]
  obtain ⟨c, c₀, oc, oc₀, k, k₀, hred⟩ := exists_same (i := e.comp O.subtype) (congrArg e.comp hα').symm ((W.D g).fc _) F' o₁
    (by rw [Category.assoc, o, sp_comp]) a₁ a₂ b₁ b₂
  have cast : (fun i => ((intMat ℚ u *ᵥ a - n • b) i : ℝ)) = (intMat ℝ u *ᵥ fun i => (a i : ℝ)) - n • fun i => (b i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct]
  have cast₀ : (fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ)) = 0 := funext fun i => by simp
  have hΦ' : ∀ c, ((W.D g).unif _).e (.ofAdd (L c)) = ((W.D g).unif _).e (.ofAdd c) ≫ Φ := hΦ
  rw [← hΦ', hu', ← map_pow, ← _root_.map_div, ← ofAdd_nsmul, ← ofAdd_sub, ← map_nsmul, ← map_sub, ← cast] at k
  rw [← ((W.D g).unif _).e.map_one, ← ofAdd_zero, ← ((W.D g).unif (e.comp ((σ : Qbar →+* Qbar).comp φ))).period.map_zero, ← cast₀] at k₀
  have split (c : Spec (.of O) ⟶ (toAbelianScheme (W.U g).𝒜).X.left) : sp e ≫ sp O.subtype ≫ c = sp (e.comp O.subtype) ≫ c := by
    rw [← Category.assoc, sp_comp]
  have down {c : Spec (.of O) ⟶ (toAbelianScheme (W.U g).𝒜).X.left} (q : c ≫ (toAbelianScheme (W.U g).𝒜).X.hom = sp (s.comp α)) :
      (sp O.subtype ≫ c) ≫ (toAbelianScheme (W.U g).𝒜).X.hom = sp ((σ : Qbar →+* Qbar).comp φ) := by
    rw [Category.assoc, q, sp_comp, hα']
  obtain ⟨P, hP⟩ := (hCo _ Qbar _).1 ((sp O.subtype ≫ c : _ ⟶ (W.U g).𝒜.A) ≫ (W.U g).𝒜.frame.toProj) inferInstance
  obtain ⟨Q, hQ⟩ := (hCo _ Qbar _).1 ((sp O.subtype ≫ c₀ : _ ⟶ (W.U g).𝒜.A) ≫ (W.U g).𝒜.frame.toProj) inferInstance
  refine ⟨P, Q, VersalFamily.VersalFamilyBasic.same_map hCo _ e hP (co ((σ : Qbar →+* Qbar).comp φ) _) ((split c).trans k),
    VersalFamily.VersalFamilyBasic.same_map hCo _ e hQ (co ((σ : Qbar →+* Qbar).comp φ) _) ((split c₀).trans k₀),
    (hMeet g d _ r w _ _ _ _ P Q hw (fun i => ⟨?_, by simp⟩) (down oc) (down oc₀) hP hQ).2
      ⟨O, hO, c, c₀, rfl, rfl, (residue_iff _ h hh c c₀).2 hred⟩⟩
  rw [hα']
  exact (hO _).1 ((W.U g).co (s.comp α) i).2

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
