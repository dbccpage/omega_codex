import Gln.Results.AllFields.WeilFormGalois.LargeFieldWeilGroup
import Gln.Results.AllFields.WeilFormLifts.GaloisComplexCharacters
import Gln.Results.AllFields.WeilForm.LocalMapsUnique
import Gln.Results.AllFields.Lifts.FinitePlaces
import Gln.Results.AllFields.Lifts.Charts
import Gln.Results.AllFields.WeilDeligne.ReadingsGaloisTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr.Realise
open MainClauses.ArithmeticGeometry FunctorialLifts FunctorialLifts.FinitePlaceParameters Side ArchimedeanWeilGroup.WeilGroupStructure
open RamanujanSelberg (Pl)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf LF)
open CharactersWithLocalConditions (Qb Gal mem_Gal)
open AutomorphicRepresentationsGL (plE)
open WeilDeligneTheory (weil)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace)
open WeilForm (AtInfinity)
open ComplexEmbedding (conjugate)

variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {v : Pl F} {ι : AlgebraicClosure F →+* (lf v).Kb}

theorem places (C : Chart F E n) (o : IsOver v ι) : FinitePlaceParameters.Places E ι := fun i t => by
  obtain ⟨c, ι₀, h, -, alg⟩ := pre C.σ v
  obtain ⟨g₀, hg⟩ := LocalCorrespondence.emb (lf v) ι₀ (ι.comp C.J.toRingHom)
  replace hg (z) : ι₀ z = ι (C.J (g₀ z)) := hg z
  lift g₀ to Gal C.k using mem_Gal.2 fun a ha => C.J.injective (ι.injective (by rw [← hg, alg ⟨a, ha⟩, C.lies ⟨a, ha⟩, o])) with g
  let M := h.toModel₂ LocalCorrespondence.Fin0.dw3
  have eq (w z) : ι₀ ((M.θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι₀ z) := M.eq w z
  obtain ⟨u₁, w, e₁, -, ov⟩ := LGroupGaloisRepresentations.SatakeAux.exists_rep (C.le i) (plE C.σ v) (g⁻¹ • (C.emb i).symm t)
  obtain ⟨u, rfl⟩ := (plE (C.τ i)).surjective w
  obtain ⟨c', ι', h', -, alg'⟩ := pre (C.τ i) u
  obtain ⟨e, he⟩ := ext_of_pre h h' ov
  have key (y : C.K i) : ι (t (C.τ i y)) = ι₀ (u₁.1 y) :=
    (congrArg ι ((C.eq_emb_iff i (g * u₁) t).2 ((Equiv.symm_apply_eq _).1 (inv_smul_eq_iff.1 e₁)) y)).trans (hg _).symm
  refine ⟨u, e, (C.τ i).surjective.forall.2 fun y => ?_, fun w fix => ?_⟩
  · rw [key, he, ← alg']
    exact congrArg ι' (u₁.1.symm_apply_apply y)
  have mem : u₁.1⁻¹ * M.θ w * u₁.1⁻¹⁻¹ ∈ (ptOf (C.τ i) u).W := (ov.eqW weil).ge ⟨(ov.memW weil).2
    ((congrArg (· ∈ (ptOf C.σ v).W) (show u₁.1⁻¹⁻¹ * (u₁.1⁻¹ * M.θ w * u₁.1⁻¹⁻¹) * u₁.1⁻¹ = M.θ w by group)).mpr (M.θ w).2),
    mem_Gal.2 fun y hy => u₁.1.symm_apply_eq.2 (ι₀.injective ((eq w (u₁.1 y)).trans (by rw [← key ⟨y, hy⟩, fix])))⟩
  exact ⟨_, ((WeilDeligneDictionary.Fin1.ovFact _ _ e M (h'.toModel₂ LocalCorrespondence.Fin0.dw3) _ ⟨C.le i, ov.mem, he⟩).2.2 _ w).2 (congrArg Subtype.val ((h'.toModel₂ LocalCorrespondence.Fin0.dw3).θ.apply_symm_apply ⟨_, mem⟩))⟩

theorem mem_iff {x y : LF} (e : LocalCorrespondence.Ext x y) (ℓ : ℕ) : (ℓ : 𝓞 y.F) ∈ y.v.asIdeal ↔ (ℓ : 𝓞 x.F) ∈ x.v.asIdeal := by
  have mem (x : LF) : ‖(ℓ : x.K)‖ < 1 ↔ (ℓ : 𝓞 x.F) ∈ x.v.asIdeal := by simpa only [map_natCast] using FinitePlace.norm_lt_one_iff_mem x.F x.v (ℓ : 𝓞 x.F)
  have : Algebra.IsIntegral x.K x.K := ⟨fun a => isIntegral_algebraMap (x := a)⟩
  rw [← mem, ← mem, ← Place.LocalGaloisReading.norm_lt_one_iff (K := x.K) e.f e.cont, map_natCast]

theorem complexCharacter_exponent_injective {p q : ℤ × ℤ} (h : ∀ u, ch p u = ch q u) : p = q := by
  obtain ⟨a, b⟩ := AutomorphicRepresentationsGL.complexCharacter_injective fun u => (ch_eq p u).symm.trans ((h u).trans (ch_eq q u))
  have b : p.1 + p.2 = q.1 + q.2 := by exact_mod_cast (div_left_inj' two_ne_zero).1 b
  exact Prod.ext (by omega) (by omega)

variable {a : LocalCorrespondence.ArtinMapFamily} {𝒲 : Candidate} {J : Qb ≃+* AlgebraicClosure F} {K : Type} [Field K] [NumberField K] [Algebra F K] (t : Emb F K) {m : ℕ}

theorem atInfinity_conj {τ : K →+* ℂ} {z x} (h : AtInfinity τ z x) : AtInfinity (conjugate τ) (conj z) x := by
  have (w : InfinitePlace K) (q : w = .mk τ) : ∃ (t : w.Completion →+* ℂ) (y : w.Completionˣ), Continuous t ∧ (∀ a : K, t (algebraMap K _ a) = conjugate τ a) ∧ t y = conj z ∧
      x = IdeleClassGroup.ofCompletion (𝓞 K) K w y := by
    subst q
    obtain ⟨t, y, c, e, rfl, rfl⟩ := h
    exact ⟨(starRingEnd ℂ).comp t, y, continuous_conj.comp c, fun b => congrArg conj (e b), rfl, rfl⟩
  exact this _ (InfinitePlace.mk_conjugate_eq τ)

theorem away (ℓ : ℕ) [p : Fact ℓ.Prime] : ∀ᶠ v : Pl F in cofinite, ∀ c (μ : _ →* Weil 𝒲 J) w, IsOver v c → IsFinMap a v c μ → μ w ∈ sub 𝒲 J t →
    ∃ (u : Pl K) (x : _), (ℓ : 𝓞 K) ∉ u.asIdeal ∧ artin t (μ w) = atPlace u x := by
  filter_upwards [(Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 p.out.ne_zero))).compl_mem_cofinite] with v no c μ w o f k
  obtain ⟨C, -⟩ := exists_chart (E := fun _ : Fin 1 => K) (fun _ => 0) fun _ => t
  obtain ⟨u, e, th, sur⟩ := places C o 0 t
  obtain ⟨w', im⟩ := sur w fun y => (f.galois w _).symm.trans (congrArg c (k y))
  exact ⟨u, _, fun b => no (Ideal.dvd_span_singleton.2 ((mem_iff e ℓ).1 b)), f.artin K t u e th w' w im⟩

variable [IsTotallyComplex K] (P : Places a 𝒲 J)
include P

theorem arch (τ : K →+* ℂ) : ∃ (θ : _) (μ : _ →* Weil 𝒲 J), IsInfMap θ μ ∧ θ.comp t.toRingHom = τ ∧
    ∀ (u : ℂˣ) (t' : Emb F K), μ (toW _ u) ∈ sub 𝒲 J t' ∧ AtInfinity (θ.comp t'.toRingHom) u (artin t' (μ (toW _ u))) := by
  let _ := t.toRingHom.toAlgebra
  have : IsScalarTower F K (AlgebraicClosure F) := .of_algebraMap_eq fun y => (t.commutes y).symm
  have : Algebra.IsAlgebraic K (AlgebraicClosure F) := .tower_top (K := F) K
  obtain ⟨μ, i⟩ := (P.inf (ComplexEmbedding.lift (AlgebraicClosure F) τ)).1
  refine ⟨_, μ, i, ComplexEmbedding.lift_comp_algebraMap _ τ, fun u t' => ⟨Infinite.fixed t' (i.galois _) (complexUnitToQuat_mem_weilGroup _ u), ?_⟩⟩
  have := i.artin K t' (toW _ u) _ (complexUnitToQuat_mem_weilGroup _ u) rfl
  rwa [ite_eq_right (IsTotallyComplex.complexEmbedding_not_isReal _)] at this

omit [∀ i, NumberField (E i)] in
theorem types (W : 𝒲.IsWeil) {r : Form 𝒲 J E n →* GL (Fin m) ℂ} (A : HasTypeA₀ r) (ξ : Fin m → IdeleClass K →ₜ* ℂˣ) (tr : ∀ h ∈ sub 𝒲 J t, (r ⟨1, h⟩).val.trace = ∑ p, (ξ p (artin t h) : ℂ)) :
    ∃ l : Fin m → (K →+* ℂ) → ℤ, (∀ p τ z x, AtInfinity τ z x → (ξ p x : ℂ) = z ^ l p τ * conj z ^ l p (conjugate τ)) ∧
      ∀ p q (y : Weil 𝒲 J) (σ : K →+* K), (∀ b, t (σ b) = (gal y)⁻¹ (t b)) → (∀ h ∈ sub 𝒲 J t, ξ p (artin t (y * h * y⁻¹)) = ξ q (artin t h)) → ∀ τ : K →+* ℂ, l p (τ.comp σ) = l q τ := by
  have ex (p τ) : ∃ k, ∀ (u : ℂˣ) x, AtInfinity τ u x → (ξ p x : ℂ) = ch k u := by
    obtain ⟨θ, μ, i, rfl, h⟩ := arch t P τ
    obtain ⟨b, c, e⟩ := A θ μ i
    let α : ℂˣ →* IdeleClass K := .mk' (fun u => artin t (μ (toW _ u))) fun u u' => by rw [map_mul, map_mul, Arch.artin_mul W (h u t).1 (h u' t).1]
    obtain ⟨k, q⟩ := integral (fun p => (Units.coeHom ℂ).comp ((ξ p).toMonoidHom.comp α)) (by
      convert sum_mem' fun j => complexCharacter_mem_algebra (b j, c j) using 2 with u
      exact (tr _ (h u t).1).symm.trans (e _ u rfl)) p
    exact ⟨k, fun u x z => z.unique (h u t).2 ▸ DFunLike.congr_fun q u⟩
  choose k hk using ex
  refine ⟨fun p τ => (k p τ).1, fun p τ z x h => ?_, fun p q y σ e h τ => ?_⟩
  · obtain ⟨θ, μ, -, rfl, i⟩ := arch t P τ
    have : k p (θ.comp t.toRingHom) = (k p (conjugate (θ.comp t.toRingHom))).swap := complexCharacter_exponent_injective fun u => by
      rw [← hk p _ u _ (i u t).2, hk p _ (star u) _ (atInfinity_conj (i u t).2), complexCharacter_apply, complexCharacter_apply, mul_comm]
      exact congrArg (· ^ _ * _) (conj_conj _)
    have z0 : z ≠ 0 := h.elim fun f ⟨y, _, _, e, _⟩ => e ▸ (map_ne_zero f).2 y.ne_zero
    exact (hk p _ (.mk0 z z0) x h).trans (congrArg (_ * conj z ^ ·) (congrArg Prod.snd this))
  · obtain ⟨θ, μ, -, rfl, i⟩ := arch t P τ
    rw [show (θ.comp t.toRingHom).comp σ = θ.comp (act (gal y)⁻¹ t).toRingHom from RingHom.ext fun b => congrArg θ (e b)]
    exact congrArg Prod.fst (complexCharacter_exponent_injective fun u => by rw [← hk p _ u _ (i u _).2, ← hk q _ u _ (i u _).2, ← h _ (i u _).1, artin_conj W y (i u _).1])

end SectionsAndComplements.Close.Gr.Realise
