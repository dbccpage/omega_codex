import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily.DeformA
open MvPolynomial Matrix

variable {σ α κ R S : Type} [CommRing R] [CommRing S] [Fintype κ]

def van (P : α → σ → R) (e : ℕ) : Submodule R (MvPolynomial σ R) where
  carrier := {p | p.IsHomogeneous e ∧ ∀ a, eval (P a) p = 0}
  add_mem' hp hq := ⟨hp.1.add hq.1, fun a => by simp [hp.2 a, hq.2 a]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun _ => map_zero _⟩
  smul_mem' c p hp := ⟨(homogeneousSubmodule σ R e).smul_mem c hp.1, fun a => by simp [smul_eval, hp.2 a]⟩

def Interp (P : α → σ → R) (e : ℕ) (pts : κ → α) (δ : R) (w : α → κ → R) : Prop := ∀ (a) (s : σ →₀ ℕ), s.degree = e →
  δ * eval (P a) (monomial s 1) = ∑ k, w a k * eval (P (pts k)) (monomial s 1)

theorem map_eval' (φ : R →+* S) (Q : σ → R) (p : MvPolynomial σ R) : φ (eval Q p) = eval (φ ∘ Q) (MvPolynomial.map φ p) :=
  map_eval φ Q p

theorem as_sum_smul (p : MvPolynomial σ R) : p = ∑ s ∈ p.support, p.coeff s • monomial s (1 : R) := by
  conv_lhs => rw [p.as_sum]
  simp [smul_monomial]

theorem degree_eq {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) {s} (hs : s ∈ p.support) : s.degree = e := by
  by_contra h
  exact mem_support_iff.1 hs (hp.coeff_eq_zero h)

theorem eval_smul_homog {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (c : R) (Q : σ → R) :
    eval (c • Q) p = c ^ e * eval Q p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hp.degree_eq_sum_deg_support hs]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

variable {P : α → σ → R} {e : ℕ} {pts : κ → α} {δ : R} {w : α → κ → R}

theorem Interp.map (h : Interp P e pts δ w) (φ : R →+* S) :
    Interp (fun a => φ ∘ P a) e pts (φ δ) fun a k => φ (w a k) := fun a s hs => by
  simpa only [map_mul, map_sum, map_eval', map_monomial, map_one] using congrArg φ (h a s hs)

theorem Interp.eval (h : Interp P e pts δ w) {p : MvPolynomial σ R} (hp : p.IsHomogeneous e) (a) :
    δ * eval (P a) p = ∑ k, w a k * eval (P (pts k)) p := by
  rw [as_sum_smul p]
  simp only [map_sum, smul_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [mul_left_comm, h a s (degree_eq hp hs), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Interp.mem (h : Interp P e pts δ w) (hδ : IsUnit δ) {p : MvPolynomial σ R} (hp : p.IsHomogeneous e)
    (h0 : ∀ k, MvPolynomial.eval (P (pts k)) p = 0) : p ∈ van P e :=
  ⟨hp, fun a => hδ.mul_right_eq_zero.1 (by simp [h.eval hp a, h0])⟩

def ev (Q : κ → σ → R) : MvPolynomial σ R →ₗ[R] κ → R where
  toFun p k := eval (Q k) p
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp [smul_eval]

omit [Fintype κ] in
theorem ev_eq_zero (Q : κ → σ → R) (N : Submodule R (MvPolynomial σ R)) (p : N) :
    (ev Q).domRestrict N p = 0 ↔ ∀ k, eval (Q k) p.1 = 0 := by
  simp [ev, funext_iff]

def Onto (Q : κ → σ → R) (e : ℕ) : Prop := ∀ y : κ → R, ∃ p : MvPolynomial σ R, p.IsHomogeneous e ∧ ∀ k, eval (Q k) p = y k

theorem onto_field [Finite σ] {P : α → σ → ℂ} {δ : ℂ} {w : α → κ → ℂ} (h : Interp P e pts δ w) (hδ : IsUnit δ)
    (hr : Module.finrank ℂ (homogeneousSubmodule σ ℂ e) = Module.finrank ℂ (van P e) + Fintype.card κ) :
    Onto (fun k => P (pts k)) e := by
  have : Module.Finite ℂ (homogeneousSubmodule σ ℂ e) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ ℂ e)
  let f := (ev fun k => P (pts k)).domRestrict (homogeneousSubmodule σ ℂ e)
  have hle : van P e ≤ homogeneousSubmodule σ ℂ e := fun p hp => hp.1
  have hk : LinearMap.ker f = (van P e).comap (homogeneousSubmodule σ ℂ e).subtype := by
    ext p
    rw [LinearMap.mem_ker, ev_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun hp => h.mem hδ p.2 hp, fun hp k => hp.2 (pts k)⟩
  have h1 := f.finrank_range_add_finrank_ker
  rw [hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hr] at h1
  have h2 : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
  intro y
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.1 h2 y
  exact ⟨p.1, p.2, fun k => by simpa [f, ev] using congrFun hp k⟩

variable (ρ : R →+* ℂ)

theorem exists_lift (hρ : Function.Surjective ρ) {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous e) :
    ∃ p : MvPolynomial σ R, p.IsHomogeneous e ∧ MvPolynomial.map ρ p = q := by
  choose l hl using hρ
  refine ⟨∑ s ∈ q.support, monomial s (l (q.coeff s)),
    IsHomogeneous.sum _ _ _ fun s hs => isHomogeneous_monomial _ (degree_eq hq hs), ?_⟩
  simp only [map_sum, map_monomial, hl]
  exact q.as_sum.symm

theorem Onto.lift [IsLocalHom ρ] (hρ : Function.Surjective ρ) {Q : κ → σ → R} (h : Onto (fun k => ρ ∘ Q k) e) :
    Onto Q e := by
  classical
  choose q hq hq' using fun l : κ => h (Pi.single l 1)
  choose p hp hp' using fun l => exists_lift ρ hρ (hq l)
  let N : Matrix κ κ R := .of fun k l => eval (Q k) (p l)
  have hN : ρ.mapMatrix N = 1 := by
    ext k l
    simp only [N, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_eval', hp', hq', one_apply, Pi.single_apply]
  have hu : IsUnit N := (isUnit_iff_isUnit_det N).2 (IsUnit.of_map ρ _ (by rw [RingHom.map_det, hN, det_one]; exact isUnit_one))
  intro y
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 hu y
  refine ⟨∑ l, c l • p l, (homogeneousSubmodule σ R e).sum_mem fun l _ => Submodule.smul_mem _ _ (hp l), fun k => ?_⟩
  rw [← hc]
  simp [N, mulVec, dotProduct, smul_eval, mul_comm]

theorem exists_proj (h : Interp P e pts δ w) (hδ : IsUnit δ) (ho : Onto (fun k => P (pts k)) e) :
    ∃ π : MvPolynomial σ R →ₗ[R] MvPolynomial σ R, (∀ p, p.IsHomogeneous e → π p ∈ van P e) ∧ (∀ p ∈ van P e, π p = p) ∧
      ∀ p, MvPolynomial.map ρ p ∈ van (fun a => ρ ∘ P a) e → MvPolynomial.map ρ (π p) = MvPolynomial.map ρ p := by
  classical
  choose t ht ht' using fun l : κ => ho (Pi.single l 1)
  let π : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
    LinearMap.id - Fintype.linearCombination R t ∘ₗ ev fun k => P (pts k)
  have hπ (p) : π p = p - ∑ k, eval (P (pts k)) p • t k := by
    simp [π, Fintype.linearCombination_apply, ev]
  refine ⟨π, fun p hp => h.mem hδ ?_ fun k => ?_, fun p hp => by simp [hπ, hp.2], fun p hp => ?_⟩
  · rw [hπ]
    exact hp.sub ((homogeneousSubmodule σ R e).sum_mem fun l _ => Submodule.smul_mem _ _ (ht l))
  · simp [hπ, smul_eval, ht', Pi.single_apply]
  · have this (k) : ρ (eval (P (pts k)) p) = 0 := by rw [map_eval']; exact hp.2 _
    simp [hπ, smul_eq_C_mul, this]

theorem map_mem {p} (hp : p ∈ van P e) : MvPolynomial.map ρ p ∈ van (fun a => ρ ∘ P a) e :=
  ⟨hp.1.map ρ, fun a => by rw [← map_eval', hp.2, map_zero]⟩

theorem exists_lift_van (hρ : Function.Surjective ρ) (h : Interp P e pts δ w) (hδ : IsUnit δ)
    (ho : Onto (fun k => P (pts k)) e) {q} (hq : q ∈ van (fun a => ρ ∘ P a) e) :
    ∃ p ∈ van P e, MvPolynomial.map ρ p = q := by
  obtain ⟨π, h1, -, h3⟩ := exists_proj ρ h hδ ho
  obtain ⟨p, hp, rfl⟩ := exists_lift ρ hρ hq.1
  exact ⟨π p, h1 p hp, h3 p hq⟩

theorem eval_span {p} (hp : p ∈ Ideal.span (van P e : Set (MvPolynomial σ R))) (a) : eval (P a) p = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval (P a)))).2 (fun _ hq => hq.2 a) hp

theorem van_succ_le [Finite σ] [IsLocalRing R] [IsLocalHom ρ] (hρ : Function.Surjective ρ)
    (hl : ∀ q ∈ van (fun a => ρ ∘ P a) e, ∃ p ∈ van P e, MvPolynomial.map ρ p = q)
    (h : Interp P (e + 1) pts δ w) (hδ : IsUnit δ) (ho : Onto (fun k => P (pts k)) (e + 1))
    (gen : van (fun a => ρ ∘ P a) (e + 1) ≤ homogeneousSubmodule σ ℂ 1 * van (fun a => ρ ∘ P a) e) :
    ∀ p ∈ van P (e + 1), p ∈ Ideal.span (van P e : Set (MvPolynomial σ R)) := by
  obtain ⟨π, h1, h2, -⟩ := exists_proj ρ h hδ ho
  let L : Submodule R (MvPolynomial σ R) :=
    homogeneousSubmodule σ R (e + 1) ⊓ (Ideal.span (van P e : Set (MvPolynomial σ R))).restrictScalars R
  have hfg : (van P (e + 1)).FG := by
    have : van P (e + 1) = (homogeneousSubmodule σ R (e + 1)).map π :=
      le_antisymm (fun p hp => ⟨p, hp.1, h2 p hp⟩) (by rintro _ ⟨p, hp, rfl⟩; exact h1 p hp)
    exact this ▸ (homogeneousSubmodule_fg σ R _).map π
  have hL : ∀ q ∈ homogeneousSubmodule σ ℂ 1 * van (fun a => ρ ∘ P a) e, ∃ l ∈ L, MvPolynomial.map ρ l = q := by
    intro q hq
    refine Submodule.mul_induction_on hq (fun a ha b hb => ?_) ?_
    · obtain ⟨a, ha', rfl⟩ := exists_lift ρ hρ ha
      obtain ⟨b, hb', rfl⟩ := hl b hb
      exact ⟨a * b, ⟨add_comm 1 e ▸ ha'.mul hb'.1, Ideal.mul_mem_left _ _ (Ideal.subset_span hb')⟩, map_mul _ _ _⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, L.add_mem ha hb, map_add _ _ _⟩
  have key : van P (e + 1) ≤ L := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun p hp => ?_
    obtain ⟨l, hl, hl'⟩ := hL _ (gen (map_mem ρ hp))
    have hv : p - l ∈ van P (e + 1) := Submodule.sub_mem _ hp ⟨hl.1, eval_span hl.2⟩
    have h0 : MvPolynomial.map ρ (p - l) = 0 := by rw [map_sub, hl', sub_self]
    refine Submodule.mem_sup.2 ⟨l, hl, p - l, ?_, by ring⟩
    rw [← h2 _ hv, as_sum_smul (p - l), map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [map_smul]
    refine Submodule.smul_mem_smul (fun hu => (hu.map ρ).ne_zero ?_) (h1 _ (isHomogeneous_monomial _ (degree_eq hv.1 hs)))
    rw [← coeff_map, h0]
    rfl
  exact fun p hp => (key hp).2

theorem freePiece {n r e' : ℕ} {P : α → Fin (n + 1) → R} (h : Interp P e pts δ w) (hδ : IsUnit δ)
    (ho : Onto (fun k => P (pts k)) e) (hr : Fintype.card κ = r)
    (hI : ∀ p ∈ van P e, p ∈ Ideal.span (van P e' : Set (MvPolynomial (Fin (n + 1)) R))) :
    FreePiece (.span (van P e' : Set (MvPolynomial (Fin (n + 1)) R))) e r := by
  let u := Fintype.equivFinOfCardEq hr
  refine ⟨(ev fun k => P (pts (u.symm k))).domRestrict _, fun y => ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨p, hp, hp'⟩ := ho (y ∘ u)
    exact ⟨⟨p, hp⟩, funext fun k => by simpa [ev] using hp' (u.symm k)⟩
  · exact hI _ (h.mem hδ p.2 fun k => by simpa [ev] using congrFun hp (u k))
  · exact (ev_eq_zero _ _ _).2 fun k => eval_span hp (pts (u.symm k))

theorem exists_points [DecidableEq κ] {f : κ → α → ℂ} (hf : LinearIndependent ℂ f) :
    ∃ pts : κ → α, (Matrix.of fun k c => f c (pts k)).det ≠ 0 := by
  obtain ⟨ι, a, -, hs, hi⟩ := exists_linearIndependent' ℂ (flip f)
  rw [span_flip_eq_top_iff_linearIndependent.2 hf] at hs
  let u := (Pi.basisFun ℂ κ).indexEquiv (Module.Basis.mk hi hs.ge)
  refine ⟨a ∘ u, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  exact hi.comp u u.injective

theorem map_spec {n m : ℕ} [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (x : Fin m → R) (Q : Fin (n + 1) → R) (G) :
    φ (eval Q (spec x G)) = eval (φ ∘ Q) (spec (φ ∘ x) G) := by
  rw [map_eval', spec, spec, MvPolynomial.map_map]
  have : φ.comp (aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] R).toRingHom =
      (aeval (φ ∘ x) : MvPolynomial (Fin m) ℚ →ₐ[ℚ] S).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  rw [this]

theorem map_aeval' {m : ℕ} [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (x : Fin m → R) (f : MvPolynomial (Fin m) ℚ) :
    φ (aeval x f) = aeval (φ ∘ x) f :=
  DFunLike.congr_fun (comp_aeval (f := x) φ.toRatAlgHom) f

theorem spread {n m : ℕ} {A O : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [CommRing O] [Algebra ℚ O] [Algebra A O]
    (M : Submonoid A) [IsLocalization M O] (hM : M ≤ nonZeroDivisors A) (x : Fin m → O) :
    ∃ (h : M) (a : Fin m → A), (∀ i, algebraMap A O (a i) = algebraMap A O h * x i) ∧ ∀ φ : A →+* ℂ, φ h ≠ 0 →
      (∀ f : MvPolynomial (Fin m) ℚ, aeval x f = 0 → aeval (fun i => φ (a i) / φ h) f = 0) ∧
      ∀ (Q : Fin (n + 1) → A) (G), eval (algebraMap A O ∘ Q) (spec x G) = 0 →
        eval (φ ∘ Q) (spec (fun i => φ (a i) / φ h) G) = 0 := by
  obtain ⟨h, hh⟩ := IsLocalization.exist_integer_multiples_of_finite M x
  choose a ha using hh
  simp only [Algebra.smul_def] at ha
  refine ⟨h, a, ha, fun φ hφ => ?_⟩
  have hu := IsLocalization.map_units O h
  let B := Localization.Away (h : A)
  let j : B →+* O := IsLocalization.Away.lift (h : A) hu
  let ψ : B →+* ℂ := IsLocalization.Away.lift (h : A) (g := φ) hφ.isUnit
  have hj (c) : j (algebraMap A B c) = algebraMap A O c := IsLocalization.Away.lift_eq _ _ _
  have hψ (c) : ψ (algebraMap A B c) = φ c := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective j := by
    refine (IsLocalization.lift_injective_iff _).2 fun b c => ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [← hj, hb, hj]
    · rw [IsLocalization.injective O hM hb]
  let y : Fin m → B := fun i => algebraMap A B (a i) * IsLocalization.Away.invSelf (h : A)
  have hy (i) : algebraMap A B h * y i = algebraMap A B (a i) := by
    rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  have h1 : j ∘ y = x := funext fun i => hu.mul_left_cancel (by rw [← ha, ← hj, ← hj, ← hy, map_mul]; rfl)
  have h2 : ψ ∘ y = fun i => φ (a i) / φ h := funext fun i =>
    eq_div_of_mul_eq hφ (by rw [← hψ, ← hψ, ← hy, map_mul, mul_comm]; rfl)
  refine ⟨fun f hf => ?_, fun Q G hG => ?_⟩
  · rw [← h1, ← map_aeval', map_eq_zero_iff _ hinj] at hf
    rw [← h2, ← map_aeval', hf, map_zero]
  · have e1 : algebraMap A O ∘ Q = j ∘ (algebraMap A B ∘ Q) := funext fun i => (hj _).symm
    have e2 : φ ∘ Q = ψ ∘ (algebraMap A B ∘ Q) := funext fun i => (hψ _).symm
    rw [e1, ← h1, ← map_spec, map_eq_zero_iff _ hinj] at hG
    rw [e2, ← h2, ← map_spec, hG, map_zero]

end AbelianMotives.ClassicalResults₂.SiegelFamily.DeformA
