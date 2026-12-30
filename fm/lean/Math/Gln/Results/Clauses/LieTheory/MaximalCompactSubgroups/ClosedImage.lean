import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Topology

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Image

theorem exists_open {X : Type} [TopologicalSpace X] {C : Set X} (hC : IsConstructible C) :
    ∀ W : Set X, W.Nonempty → ∃ U, IsOpen U ∧ (U ∩ W).Nonempty ∧ (U ∩ W ⊆ C ∨ U ∩ W ⊆ Cᶜ) := by
  induction hC using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    intro W hW
    by_cases h : (U ∩ W).Nonempty
    · exact ⟨U, hU, h, Or.inl Set.inter_subset_left⟩
    · exact ⟨Set.univ, isOpen_univ, by simpa using hW, Or.inr fun x hx hx' => h ⟨x, hx', hx.2⟩⟩
  | union s _ t _ hs ht =>
    intro W hW
    obtain ⟨U, hU, hne, h⟩ := hs W hW
    obtain ⟨V, hV, hne', h'⟩ := ht _ hne
    refine ⟨V ∩ U, hV.inter hU, by rwa [Set.inter_assoc], ?_⟩
    rw [Set.inter_assoc]
    rcases h with h | h
    · exact Or.inl fun x hx => Or.inl (h hx.2)
    · rcases h' with h' | h'
      · exact Or.inl fun x hx => Or.inr (h' hx)
      · exact Or.inr fun x hx hx' => hx'.elim (h hx.2) (h' hx)
  | compl s _ hs =>
    intro W hW
    obtain ⟨U, hU, hne, h⟩ := hs W hW
    exact ⟨U, hU, hne, by rw [compl_compl]; exact h.symm⟩

theorem eval_aeval {σ τ : Type} (P : σ → MvPolynomial τ ℂ) (x : τ → ℂ) (f : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval P f) = MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem mem_point {σ : Type} (x : σ → ℂ) (f : MvPolynomial σ ℂ) :
    f ∈ (MvPolynomial.pointToPoint (k := ℂ) x).asIdeal ↔ MvPolynomial.eval x f = 0 :=
  MvPolynomial.mem_vanishingIdeal_singleton_iff x f

theorem chevalley {σ τ : Type} [Finite σ] [Finite τ] (P : σ → MvPolynomial τ ℂ) (S : Set (τ → ℂ)) (hS : S.Nonempty) :
    ∃ a : MvPolynomial σ ℂ, (∃ x ∈ S, a.eval (fun i => (P i).eval x) ≠ 0) ∧ ∀ y : σ → ℂ,
      (∀ f : MvPolynomial σ ℂ, (∀ x ∈ S, f.eval (fun i => (P i).eval x) = 0) → f.eval y = 0) → a.eval y ≠ 0 →
      ∃ x : τ → ℂ, (∀ f : MvPolynomial τ ℂ, (∀ s ∈ S, f.eval s = 0) → f.eval x = 0) ∧ ∀ i, (P i).eval x = y i := by
  let φ : MvPolynomial σ ℂ →+* MvPolynomial τ ℂ := (MvPolynomial.aeval P : _ →ₐ[ℂ] _)
  have hφe : ∀ x f, MvPolynomial.eval x (φ f) = MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) f := eval_aeval P
  have hφ : φ.FinitePresentation := by
    refine RingHom.FinitePresentation.of_finiteType.1 (RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ _) ?_)
    have : φ.comp (algebraMap ℂ _) = algebraMap ℂ _ := AlgHom.comp_algebraMap _
    rw [this, RingHom.finiteType_algebraMap]
    infer_instance
  let I : Set (MvPolynomial τ ℂ) := {f | ∀ s ∈ S, f.eval s = 0}
  have hZ : IsConstructible (PrimeSpectrum.zeroLocus I) := by
    refine IsConstructible.of_compl (IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus I).isOpen_compl ?_)
    exact fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _
  have hC := PrimeSpectrum.isConstructible_comap_image hφ hZ
  set C := PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus I with hCdef
  have hpt : ∀ s ∈ S, PrimeSpectrum.comap φ (MvPolynomial.pointToPoint (k := ℂ) s) ∈ C := fun s hs =>
    ⟨_, fun f hf => (mem_point s f).2 (hf s hs), rfl⟩
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨U, hU, hne, h⟩ := exists_open hC (closure C) ⟨_, subset_closure (hpt s₀ hs₀)⟩
  obtain ⟨p, hpU, hpC⟩ : (U ∩ C).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hne
    exact mem_closure_iff.1 hz' U hU hz
  have h : U ∩ closure C ⊆ C := h.resolve_right fun h => h ⟨hpU, subset_closure hpC⟩ hpC
  obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.1 hU p hpU
  obtain ⟨q, hq, rfl⟩ := hpC
  refine ⟨a, ?_, fun y hy hay => ?_⟩
  · by_contra hcon
    have : φ a ∈ I := fun s hs => by
      rw [hφe]
      by_contra h'
      exact hcon ⟨s, hs, h'⟩
    exact hpa (hq this)
  · have h1 : MvPolynomial.pointToPoint (k := ℂ) y ∈ closure C := by
      rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      intro f hf
      refine (mem_point y f).2 (hy f fun s hs => ?_)
      rw [← hφe]
      exact (mem_point s _).1 ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hf _ (hpt s hs))
    have h2 : MvPolynomial.pointToPoint (k := ℂ) y ∈ U := haU fun h' => hay ((mem_point y a).1 h')
    obtain ⟨r, hr, hry⟩ := h ⟨h2, h1⟩
    obtain ⟨M, hM, hrM⟩ := r.asIdeal.exists_le_maximal r.isPrime.ne_top
    obtain ⟨x, rfl⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    refine ⟨x, fun f hf => (mem_point x f).1 (hrM (hr hf)), fun i => ?_⟩
    have h3 : MvPolynomial.X i - MvPolynomial.C (y i) ∈ (MvPolynomial.pointToPoint (k := ℂ) y).asIdeal :=
      (mem_point y _).2 (by simp)
    rw [← hry] at h3
    have h4 := (mem_point x (φ (MvPolynomial.X i - MvPolynomial.C (y i)))).1 (hrM h3)
    rw [hφe] at h4
    simpa [sub_eq_zero] using h4

variable {n : Type} [Fintype n] [DecidableEq n]

theorem exists_poly (π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ∃ P : n × n → MvPolynomial (n × n) ℂ,
    ∀ (x : Matrix n n ℂ) (q : n × n), (P q).eval (fun p => x p.1 p.2) = π x q.1 q.2 := by
  refine ⟨fun q => ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (π (single i j 1) q.1 q.2), fun x q => ?_⟩
  have hx : x = ∑ i, ∑ j, x i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single x]
    simp
  conv_rhs => rw [hx]
  simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem eval_det (P : n × n → MvPolynomial (n × n) ℂ) (x : n × n → ℂ) (y : Matrix n n ℂ) (h : ∀ q, (P q).eval x = y q.1 q.2) :
    (Matrix.of fun i j => P (i, j)).det.eval x = y.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact h (i, j)

end Image

open Image in
theorem st_image : St_Zar → St_Image := by
  intro Z n _ _ H H' π hH hH' hdet
  obtain ⟨P, hP⟩ := exists_poly π
  have hlift : ∀ h ∈ H, ∃ g ∈ H', (fun q => (P q).eval fun p => h.val p.1 p.2) = fun q => g.val q.1 q.2 := fun h hh =>
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (π h.val) (by rw [hdet h hh]; exact h.det_ne_zero), (hH' _).2 ⟨h, hh, rfl⟩,
      funext fun q => hP _ q⟩
  obtain ⟨a, ⟨_, ⟨h₀, hh₀, rfl⟩, ha⟩, hy⟩ := chevalley P ((fun (h : GL n ℂ) (p : n × n) => h.val p.1 p.2) '' H) ⟨_, 1, H.one_mem, rfl⟩
  obtain ⟨x₀, hx₀, e₀⟩ := hlift h₀ hh₀
  rw [e₀] at ha
  have key : ∀ y ∈ zariskiClosureGL (H' : Set (GL n ℂ)), a.eval (fun q => y.val q.1 q.2) ≠ 0 → y ∈ H' := by
    intro y hyz hay
    obtain ⟨x, hx, hxy⟩ := hy _ (fun f hf => hyz f fun g hg => by
      obtain ⟨h, hh, e⟩ := (hH' g).1 hg
      have := hf _ ⟨h, hh, rfl⟩
      simp only [hP] at this
      rw [e]
      exact this) hay
    let m : Matrix n n ℂ := Matrix.of fun i j => x (i, j)
    have hd := hx ((Matrix.of fun i j => P (i, j)).det - (Matrix.of fun i j => MvPolynomial.X (i, j)).det) (by
      rintro _ ⟨h, hh, rfl⟩
      rw [map_sub, eval_det P _ (π h.val) (hP _), eval_det MvPolynomial.X _ h.val (fun q => MvPolynomial.eval_X _), hdet h hh, sub_self])
    rw [map_sub, eval_det P _ y.val hxy, eval_det MvPolynomial.X x m (fun q => MvPolynomial.eval_X _), sub_eq_zero] at hd
    refine (hH' y).2 ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero m (by rw [← hd]; exact y.det_ne_zero), hH fun f hf => hx f ?_, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact hf h hh
    · ext i j
      exact (hxy (i, j)).symm.trans (hP m (i, j))
  obtain ⟨G, hG⟩ := Z.group H'
  intro g hg
  have hle : ∀ x ∈ H', x ∈ G := fun x hx => by
    have := subset_zariskiClosureGL (H' : Set (GL n ℂ)) hx
    rwa [← hG] at this
  have hgG : g ∈ G := by rwa [← hG] at hg
  by_contra hcon
  have h1 := Z.vanish (H' : Set (GL n ℂ)) _ (Z.move g 1 _ (Z.poly a)) (fun x hx => by
    by_contra h'
    have h2 : g * x * 1 ∈ H' := key _ (by rw [← hG]; exact G.mul_mem (G.mul_mem hgG (hle x hx)) G.one_mem) h'
    rw [mul_one] at h2
    exact hcon ((H'.mul_mem_cancel_right hx).1 h2)) (g⁻¹ * x₀) (by rw [← hG]; exact G.mul_mem (G.inv_mem hgG) (hle _ hx₀))
  simp only [mul_inv_cancel_left, mul_one] at h1
  exact ha h1

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
