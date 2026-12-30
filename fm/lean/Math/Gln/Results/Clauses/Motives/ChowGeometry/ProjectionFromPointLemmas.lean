import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.ProjectionFromPoint

section coords

variable {R : Type} [CommRing R] {N n : ℕ} {B : CommRingCat.{0}}

theorem eq_of_smul {g g' : Spec B ⟶ Space R N} {a : Fin (N + 1) → B} {v : B} (h : HasCoords g a) (h' : HasCoords g' (v • a))
    (base : g ≫ Space.π R N = g' ≫ Space.π R N) : g = g' := by
  obtain ⟨i, hi⟩ := h'.unit
  have hv : IsUnit v := isUnit_of_mul_isUnit_left (y := a i) hi
  exact (h.scale hv).ext h' base

theorem exists_smul {g : Spec B ⟶ Space R N} {a a' : Fin (N + 1) → B} (h : HasCoords g a) (h' : HasCoords g a') :
    ∃ u : B, IsUnit u ∧ a' = u • a := by
  obtain ⟨u, hu, e⟩ := h.exists_unit h'
  exact ⟨u, hu, funext e⟩

theorem swap {g g' P : Spec B ⟶ Space R N} {q π : Fin (N + 1) → B} {v : B} (h : HasCoords g q) (h' : HasCoords g' (q + v • π))
    (hP : HasCoords P π) (base : g ≫ Space.π R N = g' ≫ Space.π R N) : g = P ↔ g' = P := by
  constructor
  · rintro rfl
    obtain ⟨u, -, rfl⟩ := exists_smul hP h
    rw [← add_smul] at h'
    exact (eq_of_smul hP h' base).symm
  · rintro rfl
    obtain ⟨u, -, e⟩ := exists_smul hP h'
    have : q = (u - v) • π := by rw [sub_smul, ← e, add_sub_cancel_right]
    subst this
    exact (eq_of_smul hP h base.symm).symm

theorem smul_of_wedge {S : Type} [CommRing S] {a c : Fin (n + 1) → S} {i} (hi : IsUnit (a i)) (h : wedge a c = 0) : ∃ v : S, c = v • a := by
  obtain ⟨w, hw⟩ := hi.exists_right_inv
  refine ⟨w * c i, funext fun l => ?_⟩
  have := congrFun h ((pair n).symm (i, l))
  simp only [wedge, Equiv.apply_symm_apply, Pi.zero_apply] at this
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination w * this - c l * hw

theorem wedge_self {S : Type} [CommRing S] (a : Fin (n + 1) → S) : wedge a a = 0 := funext fun _ => sub_self _

theorem specMap_ringHom_id₈ (R : Type) [CommRing R] : spectrumMap₂ (RingHom.id R) = 𝟙 _ := Spec.map_id _

theorem hasCoords_spm {S S' : Type} [CommRing S] [CommRing S'] {g : Sp S ⟶ Space R N} {a : Fin (N + 1) → S} (h : HasCoords (B := .of S) g a) (ρ : S →+* S') :
    HasCoords (B := .of S') (spectrumMap₂ ρ ≫ g) (ρ ∘ a) := h.comp (CommRingCat.ofHom ρ)

theorem eq_of_wedge {X : Scheme.{0}} (e : X ⟶ Space R n) [Mono e] {x : Sp R ⟶ X} (hx : x ≫ e ≫ Space.π R n = 𝟙 _) {ξ : Fin (n + 1) → R}
    (hξ : HasCoords (B := .of R) (x ≫ e) ξ) {S : Type} [CommRing S] {ρ : R →+* S} {s : Sp S ⟶ X} (hs : s ≫ e ≫ Space.π R n = spectrumMap₂ ρ)
    {c : Fin (n + 1) → S} (hc : HasCoords (B := .of S) (s ≫ e) c) (h : wedge (ρ ∘ ξ) c = 0) : s = spectrumMap₂ ρ ≫ x := by
  have h1 := hasCoords_spm hξ ρ
  obtain ⟨i, hi⟩ := h1.unit
  obtain ⟨v, rfl⟩ := smul_of_wedge hi h
  rw [← cancel_mono e, Category.assoc]
  exact (eq_of_smul h1 hc (by simp [hx, hs])).symm

theorem exists_wedge (ξ : Fin (n + 1) → R) : ∃ A : Matrix (Fin (sq n + 1)) (Fin (n + 1)) R,
    ∀ (S : Type) [CommRing S] (ρ : R →+* S) (c : Fin (n + 1) → S), A.map ρ *ᵥ c = wedge (ρ ∘ ξ) c := by
  refine ⟨Matrix.of fun l j => (if j = (pair n l).2 then ξ (pair n l).1 else 0) - (if j = (pair n l).1 then ξ (pair n l).2 else 0), fun S _ ρ c => funext fun l => ?_⟩
  simp [mulVec, dotProduct, wedge, sub_mul, apply_ite ρ, Finset.sum_sub_distrib, mul_comm (c _)]

def tens {S : Type} [CommRing S] {n' : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (n' + 1)) (a : Fin (n + 1) → S) (b : Fin (n' + 1) → S) : Fin (N + 1) → S :=
  fun l => a (σ l).1 * b (σ l).2

theorem exists_quadric {d : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (sq n + 1)) (ξ : Fin (n + 1) → R) (M : Matrix (Fin (d + 1)) (Fin (N + 1)) R)
    (π : Fin (d + 1) → R) (r : R) (i : Fin (n + 1)) : ∃ M₂ : Matrix (Fin (d + 1)) (Fin (sq n + 1)) R, ∀ (S : Type) [CommRing S] (ρ : R →+* S) (c : Fin (n + 1) → S),
      M₂.map ρ *ᵥ tens (pair n) c c = M.map ρ *ᵥ tens σ c (wedge (ρ ∘ ξ) c) + (ρ r * c i * c i) • (ρ ∘ π) := by
  obtain ⟨A, hA⟩ := exists_wedge ξ
  let E : Matrix (Fin (N + 1)) (Fin (sq n + 1)) R := Matrix.of fun l j => if (pair n j).1 = (σ l).1 then A (σ l).2 (pair n j).2 else 0
  let F : Matrix (Fin (d + 1)) (Fin (sq n + 1)) R := Matrix.of fun l j => if j = (pair n).symm (i, i) then r * π l else 0
  refine ⟨M * E + F, fun S _ ρ c => ?_⟩
  rw [Matrix.map_add _ (map_add ρ), add_mulVec, Matrix.map_mul, ← mulVec_mulVec]
  congr 1
  · congr 1
    funext l
    rw [← hA]
    simp only [mulVec, dotProduct, tens, E, map_apply, of_apply]
    rw [Equiv.sum_comp (pair n) fun j => ρ (if j.1 = (σ l).1 then A (σ l).2 j.2 else 0) * (c j.1 * c j.2), Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [apply_ite ρ, mul_left_comm]
  · funext l
    simp [mulVec, dotProduct, tens, F, apply_ite ρ]
    ring

end coords

section lifts

variable {T X Z P : Scheme.{0}}

theorem exists_lift (U : X.Opens) (s : Z ⟶ X) (h : Set.range s ⊆ U) : ∃ s' : Z ⟶ U.toScheme, s' ≫ U.ι = s :=
  ⟨IsOpenImmersion.lift U.ι s (by simpa using h), IsOpenImmersion.lift_fac _ _ _⟩

theorem exists_lift' (a : T ⟶ X) (U : X.Opens) (t : Z ⟶ T) (h : Set.range (t ≫ a) ⊆ U) : ∃ t' : Z ⟶ (a ⁻¹ᵁ U).toScheme, t' ≫ (a ⁻¹ᵁ U).ι = t :=
  exists_lift _ t (by rintro _ ⟨z, rfl⟩; exact h ⟨z, by simp⟩)

theorem exists_over (a : T ⟶ X) (U : X.Opens) [IsIso (a ∣_ U)] (s : Z ⟶ X) (h : Set.range s ⊆ U) : ∃ t : Z ⟶ T, t ≫ a = s := by
  obtain ⟨s', rfl⟩ := exists_lift U s h
  exact ⟨s' ≫ inv (a ∣_ U) ≫ (a ⁻¹ᵁ U).ι, by simp [← morphismRestrict_ι]⟩

theorem over_unique (a : T ⟶ X) (U : X.Opens) [IsIso (a ∣_ U)] {t t' : Z ⟶ T} (h : Set.range (t ≫ a) ⊆ U) (e : t ≫ a = t' ≫ a) : t = t' := by
  obtain ⟨s', rfl⟩ := exists_lift' a U t' (e ▸ h)
  obtain ⟨s, rfl⟩ := exists_lift' a U t h
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, cancel_mono] at e
  rw [e]

theorem unramified {Z' : Scheme.{0}} (i : Z' ⟶ Z) (hi : Function.Surjective i) (f : T ⟶ P) [Etale f] {g g' : Z ⟶ T} (h : i ≫ g = i ≫ g') (e : g ≫ f = g' ≫ f) : g = g' := by
  have k : i ≫ pullback.lift g g' e = (i ≫ g) ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [h, pullback.lift_fst, pullback.lift_snd]
  have r : Set.range (pullback.lift g g' e) ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := hi z
    exact ⟨(i ≫ g) z, by rw [← Scheme.Hom.comp_apply, ← k, Scheme.Hom.comp_apply]⟩
  have l := IsOpenImmersion.lift_fac (pullback.diagonal f) _ r
  have l1 := congrArg (· ≫ pullback.fst f f) l
  have l2 := congrArg (· ≫ pullback.snd f f) l
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at l1 l2
  exact l1.symm.trans l2

theorem unramified' {Z' : Scheme.{0}} (i : Z' ⟶ Z) (hi : Function.Surjective i) (f : T ⟶ P) (V : P.Opens) [Etale (f ∣_ V)] {g g' : Z ⟶ T}
    (hV : Set.range (g ≫ f) ⊆ V) (h : i ≫ g = i ≫ g') (e : g ≫ f = g' ≫ f) : g = g' := by
  obtain ⟨s', rfl⟩ := exists_lift' f V g' (e ▸ hV)
  obtain ⟨s, rfl⟩ := exists_lift' f V g hV
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← Category.assoc, cancel_mono] at e
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
  rw [unramified i hi (f ∣_ V) h e]

variable {L : Type} [Field L]

theorem subsingleton_dual : Subsingleton (Sp (DualNumber L)) := by
  have h (P : PrimeSpectrum (DualNumber L)) (x : DualNumber L) : x ∈ P.asIdeal ↔ IsNilpotent x := by
    refine ⟨fun hx => (TrivSqZeroExt.isUnit_or_isNilpotent x).resolve_left fun u => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx u), fun ⟨m, hm⟩ => ?_⟩
    exact P.isPrime.mem_of_pow_mem m (by rw [hm]; exact zero_mem _)
  exact ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun x => (h P x).trans (h Q x).symm)⟩

theorem surjective_dual (i : Sp L ⟶ Sp (DualNumber L)) : Function.Surjective i := fun _ => ⟨default, subsingleton_dual.elim _ _⟩

theorem fst_alg : spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom ≫ spectrumMap₂ (algebraMap L (DualNumber L)) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  rfl

theorem coords_dual {R : Type} [CommRing R] {n : ℕ} (g : Sp (DualNumber L) ⟶ Space R n) {ξ : Fin (n + 1) → L}
    (h : HasCoords (B := .of L) (spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom ≫ g) ξ) :
    ∃ c : Fin (n + 1) → DualNumber L, HasCoords (B := .of (DualNumber L)) g c ∧ (fun l => (c l).fst) = ξ := by
  obtain ⟨i, hi⟩ := HomogeneousCoordinates.exists_chart (g (spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom default))
  obtain ⟨c, hc⟩ := HomogeneousCoordinates.coords_of_chart g i fun z => by rwa [subsingleton_dual.elim z _]
  obtain ⟨u, hu, e⟩ := (hasCoords_spm hc (TrivSqZeroExt.fstHom L L L).toRingHom).exists_unit h
  refine ⟨_, hc.scale (hu.map (algebraMap L (DualNumber L))), funext fun l => ?_⟩
  rw [e]
  rfl

theorem eq_top {κ : Type} [Field κ] [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (U : X.Opens)
    (h : ∀ s : Sp κ ⟶ X, s ≫ f = 𝟙 _ → Set.range s ⊆ U) : U = ⊤ := by
  have := LocallyOfFiniteType.jacobsonSpace f
  by_contra ne
  have ne' : ((U : Set X)ᶜ).Nonempty := Set.nonempty_compl.mpr fun e => ne (TopologicalSpace.Opens.ext e)
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints ne' U.isOpen.isClosed_compl.isLocallyClosed
  exact hy (h _ (pointOfClosedPoint_comp f y hc) ⟨default, pointOfClosedPoint_apply f y hc _⟩)

end lifts

theorem avoid (maps : St_maps) (degreeAt : St_degreeAt) {κ : Type} [Field κ] [IsAlgClosed κ] {d : ℕ} (W : Submodule κ (Fin (d + 1) → κ))
    (hW : Module.finrank κ W ≤ d) (V : (Space κ d).Opens) (hV : Nonempty V) : ∃ (p : Sp κ ⟶ Space κ d) (π : Fin (d + 1) → κ),
      p ≫ Space.π κ d = 𝟙 _ ∧ Set.range p ⊆ V ∧ HasCoords (B := .of κ) p π ∧ π ∉ W := by
  have lt : W < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by simp; omega)
  obtain ⟨f, hf, le⟩ := W.exists_le_ker_of_lt_top lt
  let M : Matrix (Fin (0 + 1)) (Fin (d + 1)) κ := Matrix.of fun _ j => f fun k => if j = k then 1 else 0
  have hM (a : Fin (d + 1) → κ) : M.map (RingHom.id κ) *ᵥ a ≠ 0 ↔ f a ≠ 0 := by
    have : M.map (RingHom.id κ) *ᵥ a = fun _ => f a := by
      funext l
      rw [LinearMap.pi_apply_eq_sum_univ f a]
      simp [M, mulVec, dotProduct, mul_comm]
    rw [this]
    simp [funext_iff]
  obtain ⟨U, -, -, hU, -⟩ := (maps κ).1 _ d 0 M (𝟙 _)
  have hU' (s : Sp κ ⟶ Space κ d) (a : Fin (d + 1) → κ) (hs : s ≫ Space.π κ d = 𝟙 _) (ha : HasCoords (B := .of κ) s a) : Set.range s ⊆ U ↔ f a ≠ 0 :=
    (hU κ (RingHom.id κ) s a (by rw [Category.id_comp, hs, specMap_ringHom_id₈]) (by rwa [Category.comp_id])).trans (hM a)
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra h
    exact hf (LinearMap.ext fun a => by_contra fun k => h ⟨a, k⟩)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp fun e => ha (by rw [e]; exact map_zero f)
  obtain ⟨g, hg, hg'⟩ := exists_of_coords (B := .of κ) (R := κ) (a := a) (𝟙 _) (Ne.isUnit hi)
  have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
  obtain ⟨⟨v, hv⟩⟩ := hV
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter V.isOpen U.isOpen ⟨v, hv⟩ ⟨_, (hU' g a hg' hg).mpr ha ⟨default, rfl⟩⟩
  obtain ⟨p, hp, le'⟩ := (degreeAt κ d _ (𝟙 _)).1 (V ⊓ U) ⟨⟨z, hz⟩⟩
  obtain ⟨π, hπ⟩ := exists_coords_field p
  exact ⟨p, π, hp, fun y hy => (le' hy).1, hπ, fun m => (hU' p π hp hπ).mp (fun y hy => (le' hy).2) (le m)⟩

end MainClauses.ArithmeticGeometry.Chow.ProjectionFromPoint
