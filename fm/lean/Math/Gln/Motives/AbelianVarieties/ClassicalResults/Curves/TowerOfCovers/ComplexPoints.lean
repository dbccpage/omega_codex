import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.TowerOfCovers.CongruentMembers

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology Pre
open AppellHumbert₂ (E Period)
open Curves (Analytic')

variable {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace RealAnalytic

section
variable {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) (s : M.Setup g)

theorem Y_smul {S : Type} [CommRing S] (φ : R →+* S) (c : S) (p : V n S) (i) : s.Y φ (c • p) i = c * s.Y φ p i := by
  rcases i with _ | i
  · exact lin_smul ..
  · refine Fin.cases (lin_smul ..) (fun k => ?_) i
    change c * p k - φ (s.o k) * lin φ s.σ (c • p) = c * (p k - φ (s.o k) * lin φ s.σ p)
    rw [lin_smul]; ring

theorem map_Y {S T : Type} [CommRing S] [CommRing T] {φ : R →+* S} {χ : R →+* T} {α : S →+* T} (h : α.comp φ = χ) (p : V n S) (i) :
    α (s.Y φ p i) = s.Y χ (α ∘ p) i := by
  rcases i with _ | i
  · exact map_lin h ..
  · refine Fin.cases (map_lin h ..) (fun k => ?_) i
    change α (p k - φ (s.o k) * lin φ s.σ p) = α (p k) - χ (s.o k) * lin χ s.σ (α ∘ p)
    rw [map_sub, map_mul, map_lin h, ← h]; rfl

theorem differentiable_lin (l : V n R) : Differentiable ℂ fun z => lin φ l (u.θ · z) :=
  Differentiable.fun_sum fun i _ => (u.spans.1 i).differentiable.const_mul _

theorem isTheta_Y (i) : IsTheta Ω 1 1 fun z => s.Y φ (u.θ · z) i where
  differentiable := by
    rcases i with _ | i
    · exact differentiable_lin u _
    · exact Fin.cases (differentiable_lin u _)
        (fun k => (u.spans.1 k).differentiable.sub ((differentiable_lin u s.σ).const_mul _)) i
  shift a z := by
    intro w
    rw [← Y_smul]
    congr 1
    funext k
    exact (u.spans.1 k).shift a z

variable {s}

theorem add_mem_curve (a : HomologyBasisIndex g → ℤ) {z} (hz : z ∈ s.curve u) : (z + Ω fun i => a i) ∈ s.curve u := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (u.θ · (z + Ω fun i => a i)) = Complex.exp c • (u.θ · z) :=
    ⟨_, funext fun k => by simpa only [Nat.cast_one, one_mul] using! (u.spans.1 k).shift a z⟩
  refine ⟨?_, fun k => ?_⟩
  · rw [hc, lin_smul]; exact mul_ne_zero (Complex.exp_ne_zero _) hz.1
  · rw [hc, lin_smul, hz.2, mul_zero]

theorem fits_of_mem (hM : M.IsModel g) {z} (hz : z ∈ s.curve u) :
    M.Fits s.σ s.υ (u.e z) ((lin φ s.σ (u.θ · z))⁻¹ • (u.θ · z)) :=
  ⟨hM.has_smul (u.has z) (Units.mk0 _ (inv_ne_zero hz.1)), by rw [lin_smul, inv_mul_cancel₀ hz.1],
    fun k => by rw [lin_smul, hz.2, mul_zero]⟩

theorem mem_of_fits (hM : M.IsModel g) {z p} (h : M.Fits s.σ s.υ (u.e z) p) : z ∈ s.curve u := by
  obtain ⟨c, hc⟩ := (hM.has_iff h.1 (u.has z)).1 rfl
  refine ⟨?_, fun k => ?_⟩
  · rw [hc, Units.smul_def, lin_smul, h.2.1, mul_one]; exact c.ne_zero
  · rw [hc, Units.smul_def, lin_smul, h.2.2, mul_zero]

end

variable {s : M.Setup g} {φ : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ} {C : Tower ℓ g (n + 1)} (c : s.Real tor C)
  {e : Qbar →+* ℂ} {Ω : Period g} (u : M.Unif (e.comp φ) Ω)

theorem existsUnique_point (hM : M.IsModel g) {z} (hz : z ∈ s.curve u) : ∃! α : C.A →+* ℂ,
    α.comp (algebraMap Qbar C.A) = e ∧ ∀ j, M.Maps α (c.Q j) (u.e (((ℓ : ℂ) ^ j)⁻¹ • z)) := by
  refine c.lim.univ ℂ e _ (fun j => u.e (((ℓ : ℂ) ^ j)⁻¹ • z)) _ rfl (fun j => ?_)
    (by simpa only [pow_zero, inv_one, one_smul] using fits_of_mem u hM hz)
  have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  field_simp
  ring

theorem period_div (Ω : Period g) (a : HomologyBasisIndex g → ℤ) (ℓ j : ℕ) :
    (Ω fun i => a i / ℓ ^ j) = ((ℓ : ℂ) ^ j)⁻¹ • Ω fun i => a i := by
  have : (fun i => (a i : ℝ) / ℓ ^ j) = ((ℓ : ℝ) ^ j)⁻¹ • fun i => (a i : ℝ) := funext fun i => by
    simp [div_eq_inv_mul]
  rw [this, map_smul, ← Complex.coe_smul]
  simp

end RealAnalytic

open RealAnalytic RealCongruent in
theorem realAnalytic_of (hM : M.IsModel g) (hB : RepBasic M) (hL : RealLevel M g ℓ) (hI : HasInverse M g) (hD : Differential M g)
    (hA : Algebraic M g ℓ) : RealAnalytic M g ℓ := by
  intro s φ tor C c e Ω u F δ hN hF hδ hm
  classical
  have h0 : (u.θ · 0) = e.comp φ ∘ s.o := funext hN
  have mem0 : 0 ∈ s.curve u := mem_of_fits u hM (by rw [map_zero]; exact (hM.origin_fits s _).1)
  obtain ⟨point, hp⟩ : ∃ point, c.IsPoint e u point := by
    have := Nonempty.intro (existsUnique_point c u hM mem0).choose
    choose! point hp using fun z (hz : z ∈ s.curve u) => (existsUnique_point c u hM hz).exists
    exact ⟨point, hp⟩
  have hp0 (z) (hz : z ∈ s.curve u) : M.Maps (point z) (c.Q 0) (u.e z) := by
    simpa only [pow_zero, inv_one, one_smul] using (hp z hz).2 0
  have hpp (z) (hz : z ∈ s.curve u) : point z ∘ c.p = (lin (e.comp φ) s.σ (u.θ · z))⁻¹ • (u.θ · z) :=
    have h1 := hM.fits_map (hp0 z hz) c.lim.fits
    have h2 := fits_of_mem u hM hz
    hM.coords_unique h1.1 h2.1 h1.2.1 h2.2.1
  have hy (i z) (hz : z ∈ s.curve u) :
      point z (C.y i) * lin (e.comp φ) s.σ (u.θ · z) = s.Y (e.comp φ) (u.θ · z) (some i) := by
    rw [c.y, map_Y s (hp0 z hz).base, hpp z hz, Y_smul, mul_right_comm, inv_mul_cancel₀ hz.1, one_mul]
  obtain ⟨B⟩ := hB.nonempty φ s.σ s.υ (ℓ ^ 0) (by simp)
  have hf : M.Fits s.σ s.υ (ℓ ^ 0 • c.Q 0) c.p := by rw [pow_smul_Q]; exact c.lim.fits
  obtain ⟨α₀, ⟨hα₀, hα⟩, -⟩ := B.univ C.A (algebraMap _ _) _ (c.Q 0) c.p rfl hf
  let α : B.B →ₐ[Qbar] C.A := ⟨α₀, fun x => DFunLike.congr_fun hα₀ x⟩
  have hr : α.range = C.level 0 := hL s φ tor C c 0 B α hα
  have hmem (b) : α b ∈ C.level 0 := hr ▸ α.mem_range_self b
  have pmem (i) : c.p i ∈ C.level 0 := congrFun (hM.rep_p B hα hf.1 hf.2.1) i ▸ hmem (B.p i)
  obtain ⟨γ, hγ⟩ := hI s _ Ω u hN
  refine ⟨{
    θ i z := s.Y (e.comp φ) (u.θ · z) i
    curve := s.curve u
    point := point
    γ := γ
    isTheta := isTheta_Y u s
    θ_zero := by rw [h0]; exact (hM.origin_fits s _).1.2.1
    point_const x z hz := DFunLike.congr_fun (hp z hz).1 x
    point_y := hy
    point_add a z hz := ⟨add_mem_curve u a hz, ?_⟩
    point_zero := ?_
    exists_point χ hχ := ?_
    algebraic h := hA s φ tor C c e Ω u point hp hm _ _ h
    γ_zero := hγ.1
    analyticAt := hγ.2.1
    inverse := hγ.2.2.mono fun t ht => ⟨ht.1, mul_right_cancel₀ ht.1.1 ((hy 0 _ ht.1).trans ht.2)⟩
    differential := ?_ }, fun _ _ => rfl⟩
  · have hz' := add_mem_curve u a hz
    refine DFunLike.congr_fun ((existsUnique_point c u hM hz').unique (hp _ hz')
      (y₂ := (point z).comp (C.deck (F *ᵥ fun i => a i)).toAlgHom.toRingHom) ⟨RingHom.ext fun x => ?_, fun j => ?_⟩)
    · exact (congrArg (point z) (AlgEquiv.commutes _ x)).trans (DFunLike.congr_fun (hp z hz).1 x)
    · rw [smul_add, map_add, ← period_div]
      refine (c.deck _ j).comp (((hp z hz).2 j).add ((maps_map rfl _).of_comp ?_))
      rw [coe_mulVec_div]
      exact (hF a j).congr (hp z hz).1.symm
  · refine DFunLike.congr_fun ((existsUnique_point c u hM mem0).unique (hp _ mem0)
      (y₂ := e.comp (PowerSeries.constantCoeff.comp C.taylor.toRingHom)) ⟨?_, fun j => ?_⟩)
    · rw [RingHom.comp_assoc, origin_const, RingHom.comp_id]
    · rw [smul_zero, map_zero]
      exact (c.taylor_zero j).comp (Maps.zero rfl)
  · let β : B.B →+* ℂ := χ.comp (α.codRestrict (C.level 0) hmem).toRingHom
    have hβ : β.comp (algebraMap Qbar B.B) = e :=
      RingHom.ext fun x => (congrArg χ ((α.codRestrict (C.level 0) hmem).commutes x)).trans (hχ x)
    have hβ' : β.comp ((algebraMap Qbar B.B).comp φ) = e.comp φ := by rw [← hβ]; rfl
    obtain ⟨z, hz⟩ := u.surj (M.map β hβ' B.Q)
    have hQ : M.Maps β B.Q (u.e z) := hz ▸ maps_map hβ' B.Q
    have hz' : z ∈ s.curve u :=
      mem_of_fits u hM (by simpa only [pow_zero, one_smul] using hM.fits_map (hQ.nsmul (ℓ ^ 0)) B.fits)
    have : β = (point z).comp α₀ :=
      hM.rep_ext B (by rw [hβ, RingHom.comp_assoc, hα₀, (hp z hz').1]) hQ (hα.comp (hp0 z hz'))
    refine ⟨z, hz', fun ⟨f, hf⟩ => ?_⟩
    obtain ⟨b, rfl⟩ : f ∈ α.range := hr ▸ hf
    exact DFunLike.congr_fun this b
  · obtain ⟨G, hG⟩ := hD s _ Ω u δ γ hδ hγ
    let ι := Σ k : Fin g, (G k).support
    let a : ι → E g := fun x => EuclideanSpace.single x.1 ((G x.1).coeff x.2)
    let f : ι → C.level 0 := fun x => ⟨∏ i, c.p i ^ x.2.1 i, prod_mem fun i _ => pow_mem (pmem i) _⟩
    let η := (Fintype.equivFin ι).symm
    refine ⟨_, a ∘ η, f ∘ η, (hG.and hγ.2.2).mono fun t ht => ?_⟩
    refine Eq.trans ?_ (η.sum_comp fun x => point (γ t) (f x) • a x).symm
    ext k
    rw [Polynomial.eval₂_map, PiLp.smul_apply, smul_eq_mul, ht.1 k, MvPolynomial.eval_eq', WithLp.ofLp_sum, Finset.sum_apply,
      Fintype.sum_sigma, Finset.sum_eq_single k, ← Finset.sum_coe_sort]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have this (i) : point (γ t) (c.p i) = u.θ i (γ t) / lin (e.comp φ) s.σ (u.θ · (γ t)) :=
        (congrFun (hpp _ ht.2.1) i).trans (div_eq_inv_mul _ _).symm
      simp [a, f, this, mul_comm]
    · intro k' _ hk
      simp [a, hk.symm]
    · simp

end AbelianMotives.ClassicalResults₂.Cv
