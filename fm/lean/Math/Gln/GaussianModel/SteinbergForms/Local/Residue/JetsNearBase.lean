import Gln.GaussianModel.SteinbergForms.Local.Residue.PolynomialJets
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.IntegralPoints

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial SteinbergRankThree.Half
open Filter hiding map
open Finset (univ)

variable {Λ B ι φ : Type} [CommRing Λ] [CommRing B] [Fintype ι] [Fintype φ]

theorem exists_dilatation (Q : Set Λ) (a : Λ) : ∃ (A : Type) (_ : CommRing A) (i : Λ →+* A), (∀ q ∈ Q, i a ∣ i q) ∧
    (∀ (B : Type) [CommRing B] (ψ : Λ →+* B), (∀ q ∈ Q, ψ a ∣ ψ q) → ∃ χ : A →+* B, χ.comp i = ψ) ∧
    ∀ (x : A) (m : ℕ), ∃ y, i y - i a ^ m * x ∈ Ideal.span (i '' Q) ^ m := by
  let I : Ideal (MvPolynomial Q Λ) := .span (.range fun q : Q => C q.1 - C a * X q)
  let π := Ideal.Quotient.mk I
  have e (q : Q) : π.comp C q.1 = π.comp C a * π (X q) := Ideal.Quotient.eq.2 (Ideal.subset_span ⟨q, rfl⟩)
  refine ⟨_, _, π.comp C, fun q m => ⟨_, e ⟨q, m⟩⟩, fun B _ ψ h => ?_, fun x => ?_⟩
  · choose x h using h
    refine ⟨Ideal.Quotient.lift I (eval₂Hom ψ fun q => x q.1 q.2) fun f m => map_mem_of_span _ (I := ⊥) m ?_, RingHom.ext fun _ => eval₂Hom_C ..⟩
    rintro _ ⟨q, rfl⟩; simp [← h]
  obtain ⟨f, rfl⟩ : ∃ f, π f = x := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C r => exact fun m => ⟨a ^ m * r, by simp⟩
  | add f g p q =>
    intro m
    obtain ⟨⟨x, p⟩, y, q⟩ := And.intro (p m) (q m)
    exact ⟨x + y, by convert add_mem p q using 1; rw [map_add, map_add]; ring⟩
  | mul_X f q h =>
    rintro (_ | m)
    · simp
    obtain ⟨y, h⟩ := h m
    refine ⟨y * q.1, ?_⟩
    rw [pow_succ (Ideal.span _)]
    convert Ideal.mul_mem_mul h (Ideal.subset_span (Set.mem_image_of_mem (π.comp C) q.2)) using 1
    rw [map_mul, map_mul, e]; ring

structure Family (ℓ n : ℕ) (Q : Set Λ) (Φ : ι ⊕ φ → MvPolynomial ι Λ) where
  ν : Type
  [fintype : Fintype ν]
  (D c a : ℕ)
  jet (m M : ℕ) : ν × (ι →₀ ℕ) → MvPolynomial ι Λ → Λ
  dual {B : Type} [CommRing B] (ψ : Λ →+* B) : (∀ q ∈ Q, (ℓ : B) ^ a ∣ ψ q) → ∃ d : Dual ν ℓ D (eqs n fun j => map ψ (Φ j)) c,
    ∀ η, (∀ q ∈ Q, η ∣ ψ q) → ∀ m M r f, η ^ m ∣ ψ (jet m M r f) - ℓ ^ (a * m) * d.jet M r (map ψ f)

attribute [instance] Family.fintype

variable {n : ℕ} {Q : Set Λ} {Φ : ι ⊕ φ → MvPolynomial ι Λ}

theorem Family.of_monic {ℓ D : ℕ} (h : ∀ j, ∃ g : Tot Λ ι φ, (ℓ : Tot Λ ι φ) ^ D * (X j ^ (D + 1) - (ℓ : Tot Λ ι φ) * g) ∈
    Ideal.span (.range (eqs n Φ) ∪ (fun q => C (C q)) '' Q)) : Nonempty (Family ℓ n Q Φ) := by
  obtain ⟨A, _, i, dv, ext, near⟩ := exists_dilatation Q (ℓ ^ (D + 1))
  simp only [map_pow, map_natCast] at dv ext near
  have k (j : ι ⊕ φ) : ∃ g : Tot A ι φ, (ℓ : Tot A ι φ) ^ D * (X j ^ (D + 1) - (ℓ : Tot A ι φ) * g) ∈
      Ideal.span (.range (eqs n fun j => map i (Φ j))) := by
    obtain ⟨g, h⟩ := h j
    rw [Ideal.span_union] at h
    obtain ⟨x, a, y, b, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨z, b⟩ : (ℓ : Tot A ι φ) ^ (D + 1) ∣ map (map i) y := Ideal.mem_span_singleton.1 <| map_mem_of_span _ b <|
      Set.forall_mem_image.2 fun q m => by simpa [Ideal.mem_span_singleton] using map_dvd (C.comp C : A →+* Tot A ι φ) (dv q m)
    refine ⟨map (map i) g + z, ?_⟩
    convert map_mem_of_span (map (map i)) (I := Ideal.span (.range (eqs n fun j => map i (Φ j)))) a <|
      Set.forall_mem_range.2 fun j => Ideal.subset_span ⟨j, by cases j <;> simp [eqs, gen, map_lift]⟩
    replace e := congrArg (map (map i)) e
    simp only [map_add, map_mul, map_sub, map_pow, map_natCast, map_X] at e
    linear_combination b - e
  choose g k using k
  obtain ⟨s, ⟨d⟩⟩ := exists_dual (g := g) k
  choose y near using near
  refine ⟨s, D, D * Fintype.card (ι ⊕ φ), D + 1, fun m M r f => y (d.jet M r (map i f)) m, fun {B} _ ψ h => ?_⟩
  obtain ⟨χ, rfl⟩ := ext B ψ h
  rw [show (fun j => map (χ.comp i) (Φ j)) = fun j => map χ (map i (Φ j)) by simp only [MvPolynomial.map_map]]
  refine ⟨d.base χ, fun η h m M r f => ?_⟩
  have le : (Ideal.span (i '' Q) ^ m).map χ ≤ .span {η ^ m} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) m
    rintro _ ⟨q, m, rfl⟩; exact Ideal.mem_span_singleton.2 (h q m)
  rw [← MvPolynomial.map_map, Dual.jet_base]
  simpa [pow_mul] using Ideal.mem_span_singleton.1 (le (Ideal.mem_map_of_mem χ (near (d.jet M r (map i f)) m)))

theorem Family.slow {ℓ m M k : ℕ} (F : Family ℓ n Q Φ) (ψ ψ' : Λ →+* B) {η : B} (a : (ℓ : B) ^ F.a ∣ η) (q : ∀ q ∈ Q, η ∣ ψ q)
    (h : ∀ x, n * η ∣ ψ' x - ψ x) (l : (ℓ : B) ^ M ∣ η ^ m) (l' : (ℓ : B) ^ M ∣ η ^ k) (r : F.ν × (ι →₀ ℕ)) :
    ∃ b : F.ν × (ι →₀ ℕ) → B, ∀ S : Finset (ι →₀ ℕ), (∀ J ∉ S, ∃ j, r.2 j + k < J j) →
      ∀ f, map ψ' f = map ψ f → (ℓ : B) ^ M ∣ ℓ ^ F.c * ψ (F.jet m M r f) - ∑ s ∈ univ ×ˢ S, b s * ψ' (F.jet m M s f) := by
  have q' (x) (m : x ∈ Q) : η ∣ ψ' x := (dvd_sub_left (q x m)).1 (dvd_of_mul_left_dvd (h x))
  obtain ⟨d, e⟩ := F.dual ψ fun x m => a.trans (q x m)
  obtain ⟨d', e'⟩ := F.dual ψ' fun x m => a.trans (q' x m)
  obtain ⟨b, H⟩ := d.slow d' (η := η) (fun j => (C_dvd_iff_dvd_coeff _ _).2 fun _ => by simpa only [coeff_sub, coeff_map] using h _) M r
  refine ⟨b, fun S far f same => ?_⟩
  convert (((H S k l' far (map ψ f)).mul_left (ℓ ^ (F.a * m))).add ((l.trans (e η q m M r f)).mul_left (ℓ ^ F.c))).sub
    (Finset.dvd_sum (s := univ ×ˢ S) fun s _ => (l.trans (e' η q' m M s f)).mul_left (b s)) using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b _), ← Finset.mul_sum, same]; ring

variable [SteinbergRankThree.Datum] (𝕜 : Coef) [Algebra 𝕜.int Λ] [Algebra.FiniteType 𝕜.int Λ]
open SteinbergRankThree.Datum (ℓ)

theorem eventually_nilpotent (s : Set Λ) (w : Λ) (H : ∀ ψ : Λ →ₐ[𝕜.int] Cl, (∀ a, ‖ψ a‖ ≤ 1) → (∀ a ∈ s, ψ a = 0) → ‖ψ w‖ < 1) :
    ∀ᶠ D in atTop, ∃ g, ℓ ^ D * (w ^ (D + 1) - ℓ * g) ∈ Ideal.span s := by
  let i := IsScalarTower.toAlgHom 𝕜.int Λ (Localization.Away w)
  obtain ⟨_, m, n, h⟩ := nullstellensatz 𝕜 ((Ideal.span s).map (algebraMap Λ (Localization.Away w))) _ (Ideal.mem_span_singleton_self _) (h := 1)
    fun ψ b _ z => by
      have l := H (ψ.comp i) (fun _ => b _) fun a m => z _ (Ideal.mem_map_of_mem _ (Ideal.subset_span m))
      have e := congr(‖ψ $(IsLocalization.Away.mul_invSelf (S := Localization.Away w) w)‖)
      rw [map_mul, norm_mul, map_one, norm_one] at e
      exact (((mul_le_of_le_one_right (norm_nonneg _) (b _)).trans_lt l).ne e).elim
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 m
  obtain ⟨k, g, e⟩ := IsLocalization.Away.surj w u
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers w) (Localization.Away w) (Ideal.span s) (ℓ ^ n * (w ^ k - ℓ * g))).1 <| by
    convert Ideal.mul_mem_left _ (algebraMap Λ _ w ^ k) h using 1
    simp only [map_mul, map_sub, map_pow, map_natCast, ← e]; ring
  filter_upwards [eventually_ge_atTop (n + j + k)] with D l
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  exact ⟨w ^ (n + j + t + 1) * g, by convert Ideal.mul_mem_left _ (ℓ ^ (j + k + t) * w ^ (n + t + 1)) h using 1; ring⟩

theorem Family.nonempty (z : n ≠ 0) (H : ∀ ψ : Λ →ₐ[𝕜.int] Cl, (∀ a, ‖ψ a‖ ≤ 1) → (∀ q ∈ Q, ψ q = 0) → ∀ x : ι → Cl, (∀ j, ‖x j‖ ≤ 1) →
    (∀ j, ‖(Φ j).eval₂ ψ.toRingHom x / n‖ ≤ 1) → (∀ j, ‖x j‖ < 1) ∧ ∀ j, ‖(Φ (.inr j)).eval₂ ψ.toRingHom x / n‖ < 1) : Nonempty (Family ℓ n Q Φ) := by
  refine (eventually_all.2 fun j => eventually_nilpotent 𝕜 (.range (eqs n Φ) ∪ (fun q => C (C q)) '' Q) (X j) fun χ b o => ?_).exists.elim
    fun D => Family.of_monic
  let ψ := χ.comp (IsScalarTower.toAlgHom _ Λ _)
  have e (j) : (Φ j).eval₂ ψ.toRingHom (fun j => χ (X (.inl j))) / n = χ (gen j) := by
    have := o _ (.inl ⟨j, rfl⟩)
    rw [eqs, map_sub, sub_eq_zero, map_mul, map_natCast, mul_comm] at this
    exact div_eq_of_eq_mul (mod_cast z) (this.trans (hom_lift χ.toRingHom _)).symm
  obtain ⟨p, q⟩ := H ψ (fun _ => b _) (fun q m => o _ (.inr ⟨q, m, rfl⟩)) (fun j => χ (X (.inl j))) (fun _ => b _) fun j => e j ▸ b _
  obtain j | j := j
  exacts [p j, e (.inr j) ▸ q j]

end SteinbergForms.Local.Residue
