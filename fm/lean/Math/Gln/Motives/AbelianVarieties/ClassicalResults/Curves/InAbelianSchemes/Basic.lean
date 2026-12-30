import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U] {g n : ℕ} {M : Pre R n}
  {φ : R →+* S} {χ : R →+* T} {ω : R →+* U} {α : S →+* T} {β : T →+* U} {L : Type} {l : V n R} {μ : L → V n R}

theorem map_lin (h : α.comp φ = χ) (l : V n R) (p : V n S) : α (lin φ l p) = lin χ l (α ∘ p) := by
  simp [lin, ← h]

theorem eval_linearFormPolynomial₂ (φ : R →+* S) (l : V n R) (p : V n S) : eval₂ φ p (linearFormPolynomial₂ l) = lin φ l p := by
  simp [lin, linearFormPolynomial₂, eval₂_sum]

theorem isHomogeneous_linearFormPolynomial (l : V n R) : (linearFormPolynomial₂ l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

theorem lin_smul (φ : R →+* S) (l : V n R) (c : S) (p : V n S) : lin φ l (c • p) = c * lin φ l p := by
  simp [lin, Finset.mul_sum, mul_left_comm]

theorem lin_add (φ : R →+* S) (l : V n R) (p q : V n S) : lin φ l (p + q) = lin φ l p + lin φ l q := by
  simp [lin, mul_add, Finset.sum_add_distrib]

theorem lin_sub (φ : R →+* S) (l : V n R) (p q : V n S) : lin φ l (p - q) = lin φ l p - lin φ l q := by
  simp [lin, mul_sub, Finset.sum_sub_distrib]

theorem lin_single (φ : R →+* S) (i) (p : V n S) : lin φ (Pi.single i 1) p = p i := by
  simp [lin, Pi.single_apply, apply_ite φ]

theorem span_of_lin {p : V n S} (h : IsUnit (lin φ l p)) : Ideal.span (Set.range p) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) h

namespace Pre

theorem mem_tangent {p v : V n S} : v ∈ M.tangent φ p ↔ ∀ a, ∑ i, eval₂ φ p (pderiv i (M.G a)) * v i = 0 := by
  simp [tangent, funext_iff, Matrix.mulVec, dotProduct]

theorem IsOnCone.map {p : V n S} (h : α.comp φ = χ) (hp : M.IsOnCone φ p) : M.IsOnCone χ (α ∘ p) := fun a => by
  rw [← h, ← eval₂_comp_left, hp a, map_zero]

theorem maps_map (h : α.comp φ = χ) (P : M.Pt φ) : M.Maps α P (M.map α h P) := ⟨h, rfl⟩

theorem Maps.id (P : M.Pt φ) : M.Maps (RingHom.id S) P P := ⟨rfl, M.map_id _ P⟩

theorem Maps.zero (h : α.comp φ = χ) : M.Maps α (0 : M.Pt φ) (0 : M.Pt χ) := ⟨h, map_zero _⟩

namespace Maps
variable {P Q : M.Pt φ} {P' Q' : M.Pt χ} {P'' : M.Pt ω}

theorem base (h : M.Maps α P P') : α.comp φ = χ := h.1

theorem unique (h : M.Maps α P P') (h' : M.Maps α P Q') : P' = Q' := h.2.symm.trans h'.2

theorem comp (h : M.Maps α P P') (h' : M.Maps β P' P'') : M.Maps (β.comp α) P P'' :=
  ⟨by rw [← h'.1, ← h.1]; rfl, by rw [← h'.2, ← h.2, M.map_comp]⟩

theorem of_comp (h : M.Maps α P P') (h' : M.Maps (β.comp α) P P'') : M.Maps β P' P'' :=
  have e : β.comp χ = ω := by rw [← h'.1, ← h.1]; rfl
  ⟨e, (h.comp (maps_map e P')).unique h'⟩

theorem congr {α' : S →+* T} (h : M.Maps α P P') (e : α = α') : M.Maps α' P P' := e ▸ h

theorem add (h : M.Maps α P P') (h' : M.Maps α Q Q') : M.Maps α (P + Q) (P' + Q') := ⟨h.1, by rw [map_add, h.2, h'.2]⟩

theorem sub (h : M.Maps α P P') (h' : M.Maps α Q Q') : M.Maps α (P - Q) (P' - Q') := ⟨h.1, by rw [map_sub, h.2, h'.2]⟩

theorem nsmul (h : M.Maps α P P') (N : ℕ) : M.Maps α (N • P) (N • P') := ⟨h.1, by rw [map_nsmul, h.2]⟩

end Maps

namespace IsModel
variable (hM : M.IsModel g) {P Q : M.Pt φ} {P' : M.Pt χ} {p q : V n S}
include hM

theorem on_smul (c : S) (h : M.IsOnCone φ p) : M.IsOnCone φ (c • p) := fun a => by
  obtain ⟨e, he⟩ := hM.homog a
  have : eval₂ φ (c • p) (M.G a) = c ^ e * eval₂ φ p (M.G a) := by
    rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : ∑ i, d i = e := by
      rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
    ring
  rw [this, h a, mul_zero]

theorem has_smul (h : M.Has P p) (c : Sˣ) : M.Has P (c • p) := by
  obtain ⟨h1, h2⟩ := hM.has_on h
  obtain ⟨Q, hQ⟩ := hM.exists_has φ (p := c • p) (by
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have : p i = (c⁻¹ : Sˣ) * (c • p) i := by simp [Units.smul_def]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) (hM.on_smul (c : S) h2)
  rwa [(hM.has_iff h hQ).2 ⟨c, rfl⟩]

theorem eq_of_has (h : M.Has P p) (h' : M.Has Q p) : P = Q := (hM.has_iff h h').2 ⟨1, (one_smul _ _).symm⟩

theorem has_local [IsLocalRing S] (P : M.Pt φ) : ∃ p, M.Has P p := by
  obtain ⟨h, hh, H⟩ := hM.cover P (IsLocalRing.maximalIdeal S) inferInstance
  exact H S (RingHom.id S) φ P (by simpa using hh) (Maps.id P)

theorem fits_map (h : M.Maps α P P') (hp : M.Fits l μ P p) : M.Fits l μ P' (α ∘ p) :=
  ⟨hM.has_map h hp.1, by rw [← map_lin h.1, hp.2.1, map_one], fun k => by rw [← map_lin h.1, hp.2.2 k, map_zero]⟩

theorem coords_unique (hp : M.Has P p) (hq : M.Has P q) (h1 : lin φ l p = 1) (h2 : lin φ l q = 1) : p = q := by
  obtain ⟨c, rfl⟩ := (hM.has_iff hp hq).1 rfl
  rw [Units.smul_def, lin_smul, h1, mul_one] at h2
  rw [Units.smul_def, h2, one_smul]

theorem exists_fits (h : M.IsOnCone φ p) (h1 : lin φ l p = 1) (h2 : ∀ k, lin φ (μ k) p = 0) : ∃ P : M.Pt φ, M.Fits l μ P p :=
  let ⟨P, hP⟩ := hM.exists_has φ (span_of_lin (l := l) (φ := φ) (h1 ▸ isUnit_one)) h; ⟨P, hP, h1, h2⟩

theorem rep_p {N : ℕ} (B : M.Rep φ l μ N) {γ : B.B →+* T} {Q' : M.Pt χ} {p' : V n T} (h : M.Maps γ B.Q Q')
    (hp : M.Has (N • Q') p') (h1 : lin χ l p' = 1) : γ ∘ B.p = p' :=
  have := hM.fits_map (h.nsmul N) B.fits
  hM.coords_unique this.1 hp this.2.1 h1

theorem rep_fn {N : ℕ} (B : M.Rep φ l μ N) {γ : B.B →+* T} {Q' : M.Pt χ} {p' : V n T} (h : M.Maps γ B.Q Q')
    (hp : M.Has (N • Q') p') (h1 : lin χ l p' = 1) (a : V n R) : γ (B.fn a) = lin χ a p' := by
  rw [Rep.fn, map_lin h.1, hM.rep_p B h hp h1]

theorem rep_ext {N : ℕ} (B : M.Rep φ l μ N) {γ γ' : B.B →+* T} {Q' : M.Pt χ} (e : γ.comp (algebraMap S _) = γ'.comp (algebraMap S _))
    (h : M.Maps γ B.Q Q') (h' : M.Maps γ' B.Q Q') : γ = γ' :=
  (B.univ T _ χ Q' _ h.1 (hM.fits_map (h.nsmul N) B.fits)).unique ⟨rfl, h⟩ ⟨e.symm, h'⟩

theorem origin_fits (s : M.Setup g) (φ : R →+* S) : M.Fits s.σ s.υ (0 : M.Pt φ) (φ ∘ s.o) ∧ lin φ s.τ (φ ∘ s.o) = 0 :=
  ⟨hM.fits_map (Maps.zero rfl) s.origin, by rw [← map_lin (φ := RingHom.id R) φ.comp_id, s.zero, map_zero]⟩

end IsModel

theorem Unram.symm {a b : V n R} {p : V n S} (h : M.Unram φ a b μ p) : M.Unram φ b a μ p := fun v hv h1 h2 => h v hv h2 h1

theorem Pencil.symm {σ τ : V n R} {υ : Fin (g - 1) → V n R} (h : M.Pencil σ τ υ) : M.Pencil τ σ υ := fun K _ φ p h0 h1 h2 =>
  let ⟨a, b, c⟩ := h K φ p h0 h1 h2; ⟨a.symm, b, fun e => (c (by rwa [mul_comm])).symm⟩

end Pre
end AbelianMotives.ClassicalResults₂.Cv
