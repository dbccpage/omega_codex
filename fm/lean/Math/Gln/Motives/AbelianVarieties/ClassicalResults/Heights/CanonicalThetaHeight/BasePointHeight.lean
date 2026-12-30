import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.FormsSurjective
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear
import Gln.ForMathlib.Height.Absolute

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix MvPolynomial Module
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame Frames Pts Equations spec)
open SiegelFamily.Lift (same_symm same_trans)

namespace BaseAux
variable {g n d D r : ℕ}

theorem exists_indep {ι M : Type} [AddCommGroup M] [Module ℂ M] (f : ι → M) [Module.Finite ℂ (Submodule.span ℂ (Set.range f))]
    (h : finrank ℂ (Submodule.span ℂ (Set.range f)) = r) : ∃ s : Fin r → ι, LinearIndependent ℂ fun j => f (s j) := by
  subst h
  obtain ⟨u, hu, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range f)
  choose s hs using hu
  exact ⟨s, by simpa only [hs] using hi⟩

theorem exists_minor {ι A : Type} [Finite ι] (f : ι → A → ℂ) (h : finrank ℂ (Submodule.span ℂ (Set.range f)) = r) :
    ∃ (s : Fin r → ι) (t : Fin r → A), (of fun a j => f (s j) (t a)).det ≠ 0 := by
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range f)) := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  obtain ⟨s, hs⟩ := exists_indep f h
  obtain ⟨t, ht⟩ := exists_indep (r := r) (flip fun j => f (s j)) (by
    rw [span_flip_eq_top_iff_linearIndependent.2 hs, finrank_top, finrank_fin_fun])
  exact ⟨s, t, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ht)).ne_zero⟩

abbrev Mon (n D : ℕ) := {u : Fin (n + 1) →₀ ℕ | u.degree = D}

instance : Finite (Mon n D) := Finsupp.finite_of_degree_eq D

instance instFiniteComplexSubtypeMvPolynomialFinHAddNatOfNatMemSubmoduleHomogeneousSubmodule : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ D)

def mon {O : Type} [CommRing O] (u : Mon n D) (P : Fin (n + 1) → O) : O := ∏ i, P i ^ u.1 i

variable (D) in
def ev {A : Type} (P : A → Fin (n + 1) → ℂ) : homogeneousSubmodule (Fin (n + 1)) ℂ D →ₗ[ℂ] A → ℂ where
  toFun p a := eval (P a) p.1
  map_add' p q := funext fun a => by simp
  map_smul' c p := funext fun a => by simp

theorem mem_ker_ev {A : Type} {P : A → Fin (n + 1) → ℂ} {p : homogeneousSubmodule (Fin (n + 1)) ℂ D} :
    p ∈ LinearMap.ker (ev D P) ↔ ∀ a, eval (P a) p.1 = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

theorem range_ev {A : Type} (P : A → Fin (n + 1) → ℂ) :
    LinearMap.range (ev D P) = Submodule.span ℂ (Set.range fun (u : Mon n D) a => mon u (P a)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨p, rfl⟩
    have h : ev D P p = ∑ u ∈ p.1.support, coeff u p.1 • fun a => ∏ i, P a i ^ u i := by
      funext a
      rw [Finset.sum_apply]
      exact eval_eq' _ _
    rw [h]
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u, ?_⟩, rfl⟩)
    by_contra h1
    exact mem_support_iff.1 hu (IsHomogeneous.coeff_eq_zero p.2 h1)
  · rintro _ ⟨u, rfl⟩
    refine ⟨⟨monomial u.1 1, isHomogeneous_monomial 1 u.2⟩, funext fun a => ?_⟩
    change eval (P a) (monomial u.1 1) = _
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl

theorem finrank_ker {F : Frame g n d} (h : F.Hilb D) :
    finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D) = finrank ℂ (LinearMap.ker (ev D F.θ)) + (D * d) ^ g := by
  rw [show LinearMap.ker (ev D F.θ) = _ from SiegelFamily.FormsOntoTheta.ker_ev F D,
    (Submodule.comapSubtypeEquivOfLe (show F.van D ≤ _ from inf_le_left)).finrank_eq]
  exact h

theorem exists_points {F : Frame g n d} (h : F.Hilb D) (P : (HomologyBasisIndex g → ℚ) → Fin (n + 1) → ℂ) (hP : ∀ t, Same (P t) (F.θ (rat F.Ω t))) :
    ∃ (s : Fin ((D * d) ^ g) → Mon n D) (t : Fin ((D * d) ^ g) → HomologyBasisIndex g → ℚ), (of fun a j => mon (s j) (P (t a))).det ≠ 0 := by
  refine exists_minor (fun (u : Mon n D) t => mon u (P t)) ?_
  have h1 : LinearMap.ker (ev D P) = LinearMap.ker (ev D F.θ) := by
    ext p
    refine ⟨fun hp => ?_, fun hp => funext fun t => ?_⟩
    · refine (lShift g d F.Ω F.principal).2.2.2.2.equalizer (SiegelFamily.FormsOntoTheta.theta_eval F p.2).diff.continuous continuous_zero
        (funext fun t => ?_)
      obtain ⟨-, c, hc⟩ := same_symm (hP t)
      change eval (F.θ (rat F.Ω t)) p.1 = 0
      rw [hc, SiegelFamily.FormsOntoTheta.eval_smul p.2, show eval (P t) p.1 = 0 from congrFun hp t, mul_zero]
    · obtain ⟨-, c, hc⟩ := hP t
      change eval (P t) p.1 = 0
      rw [hc, SiegelFamily.FormsOntoTheta.eval_smul p.2, show eval (F.θ _) p.1 = 0 from congrFun hp _, mul_zero]
  have h2 := (ev D P).finrank_range_add_finrank_ker
  rw [h1, finrank_ker h, range_ev] at h2
  omega

theorem ker_eq {F : Frame g n d} (h : F.Hilb D) {s : Fin ((D * d) ^ g) → Mon n D} {P : Fin ((D * d) ^ g) → Fin (n + 1) → ℂ}
    (hs : (of fun a j => mon (s j) (P a)).det ≠ 0) (hP : ∀ a, ∀ p ∈ F.van D, eval (P a) p = 0) :
    LinearMap.ker (ev D F.θ) = LinearMap.ker (ev D P) := by
  have h1 : LinearMap.range (ev D P) = ⊤ := by
    have h2 := (linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hs.isUnit)).span_eq_top_of_card_eq_finrank' (by simp)
    rw [range_ev, eq_top_iff, ← h2]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨s j, rfl⟩
  have h2 := (ev D P).finrank_range_add_finrank_ker
  rw [h1, finrank_top, finrank_fin_fun, finrank_ker h] at h2
  refine Submodule.eq_of_le_of_finrank_eq (fun p hp => mem_ker_ev.2 fun a => hP a p.1 ?_) (by omega)
  exact (SiegelFamily.FormsOntoTheta.ker_ev F D).le hp

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {Φ : Frames X d} (Q : Equations Φ)

theorem van_of (z : Pts X) {P : Fin (X.n + 1) → ℂ} (h : ∀ j, eval P (spec z.1 (Q.eqs j)) = 0) :
    ∀ p ∈ (Φ.fr z).van Q.D, eval P p = 0 := by
  intro p hp
  rw [Q.span] at hp
  induction hp using Submodule.span_induction with
  | mem _ h1 => obtain ⟨j, rfl⟩ := h1; exact h j
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [smul_eval, h1, mul_zero]

theorem image_le (z z' : Pts X) {s : Fin ((Q.D * d) ^ g) → Mon X.n Q.D} {P : Fin ((Q.D * d) ^ g) → Fin (X.n + 1) → ℂ}
    (hs : (of fun a j => mon (s j) (P a)).det ≠ 0) (h : ∀ a j, eval (P a) (spec z.1 (Q.eqs j)) = 0)
    (h' : ∀ a j, eval (P a) (spec z'.1 (Q.eqs j)) = 0) (w : E g) : ∃ w', Same ((Φ.fr z).θ w) ((Φ.fr z').θ w') := by
  refine Q.points z' _ ((Φ.fr z).ne w) fun j => ?_
  exact mem_ker_ev.1 ((ker_eq (Q.hilb z _ le_rfl) hs fun a => van_of Q z (h a)).ge
    (x := ⟨spec z'.1 (Q.eqs j), (Q.homog j).map _⟩) (mem_ker_ev.2 fun a => h' a j)) w

variable (J : Ideal (MvPolynomial (Fin X.m) ℚ)) (i₀ : Fin (X.n + 1)) (s : Fin r → Mon X.n Q.D)
  {O O' : Type} [CommRing O] [Algebra ℚ O] [CommRing O'] [Algebra ℚ O']

def sys (P : Option (Fin r) × Fin (X.n + 1) → O) (y : Option (Fin X.m) → O) :
    (X.base ⊕ J) ⊕ (Fin r × Fin Q.s ⊕ Fin Q.t) ⊕ Bool → O
  | .inl (.inl f) => aeval (fun l => y (some l)) f.1
  | .inl (.inr f) => aeval (fun l => y (some l)) f.1
  | .inr (.inl (.inl p)) => eval (fun i => P (some p.1, i)) (spec (fun l => y (some l)) (Q.eqs p.2))
  | .inr (.inl (.inr j)) => eval (fun i => P (none, i)) (spec (fun l => y (some l)) (Q.org j))
  | .inr (.inr true) => P (none, i₀) - 1
  | .inr (.inr false) => y none * (of fun a j => mon (s j) fun i => P (some a, i)).det - 1

theorem map_spec {m : ℕ} (h : O →ₐ[ℚ] O') (P : Fin (n + 1) → O) (x : Fin m → O)
    (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) :
    h (eval P (spec x G)) = eval (fun i => h (P i)) (spec (fun l => h (x l)) G) := by
  induction G using MvPolynomial.induction_on with
  | C f => rw [spec, spec, map_C, map_C, eval_C, eval_C]; exact comp_aeval_apply x h f
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X]

theorem map_det (h : O →ₐ[ℚ] O') (s : Fin r → Mon n D) (P : Fin r → Fin (n + 1) → O) :
    h (of fun a j => mon (s j) (P a)).det = (of fun a j => mon (s j) fun i => h (P a i)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext a j
  simp [mon]

theorem map_sys (h : O →ₐ[ℚ] O') (P : Option (Fin r) × Fin (X.n + 1) → O) (y : Option (Fin X.m) → O) (k) :
    h (sys Q J i₀ s P y k) = sys Q J i₀ s (fun p => h (P p)) (fun l => h (y l)) k := by
  rcases k with (f | f) | (p | j) | _ | _
  · exact comp_aeval_apply _ h f.1
  · exact comp_aeval_apply _ h f.1
  · exact map_spec h _ _ _
  · exact map_spec h _ _ _
  · simp only [sys, map_sub, map_mul, map_one, map_det]
  · simp only [sys, map_sub, map_one]

theorem ideal_iff (e : Qbar →+* ℂ) (P : Option (Fin r) × Fin (X.n + 1) → Qbar) (y : Option (Fin X.m) → Qbar) :
    (∀ f ∈ Ideal.span (Set.range (sys Q J i₀ s (O := MvPolynomial (_ ⊕ _) ℚ) (fun p => .X (.inl p)) fun l => .X (.inr l))),
      aeval (Sum.elim P y) f = 0) ↔ ∀ k, sys Q J i₀ s (fun p => e (P p)) (fun l => e (y l)) k = 0 := by
  refine Iff.trans (b := _ ≤ RingHom.ker (aeval (R := ℚ) (Sum.elim P y))) Iff.rfl ?_
  rw [Ideal.span_le, Set.range_subset_iff]
  refine forall_congr' fun k => ?_
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sys, ← map_eq_zero_iff e e.injective]
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr]
  exact (map_sys Q J i₀ s e.toRatAlgHom P y k).congr_left

theorem unique (T : Slices Φ) (k : Fin T.s) (s : Fin ((Q.D * d) ^ g) → Mon X.n Q.D) (P : _ → ℂ) (y y' : Option (Fin X.m) → ℂ)
    (h : ∀ l, sys Q (T.J k) i₀ s P y l = 0) (h' : ∀ l, sys Q (T.J k) i₀ s P y' l = 0) : y = y' := by
  let z : Pts X := ⟨fun l => y (some l), fun f hf => h (.inl (.inl ⟨f, hf⟩))⟩
  let z' : Pts X := ⟨fun l => y' (some l), fun f hf => h' (.inl (.inl ⟨f, hf⟩))⟩
  have h1 := sub_eq_zero.1 (h (.inr (.inr false)))
  have h2 := sub_eq_zero.1 (h' (.inr (.inr false)))
  have h3 := right_ne_zero_of_mul_eq_one h1
  have h4 : (fun i => P (none, i)) ≠ 0 := fun h0 =>
    one_ne_zero ((sub_eq_zero.1 (h (.inr (.inr true)))).symm.trans (congrFun h0 i₀))
  have e (a j) := h (.inr (.inl (.inl (a, j))))
  have e' (a j) := h' (.inr (.inl (.inl (a, j))))
  have h5 : z = z' := T.unique k z z' (fun f hf => h (.inl (.inr ⟨f, hf⟩))) (fun f hf => h' (.inl (.inr ⟨f, hf⟩)))
    ⟨image_le Q z z' h3 e e', image_le Q z' z h3 e' e,
      same_trans (same_symm ((Q.origin z _ h4).1 fun j => h (.inr (.inl (.inr j)))))
        ((Q.origin z' _ h4).1 fun j => h' (.inr (.inl (.inr j))))⟩
  funext l
  rcases l with _ | l
  · exact mul_right_cancel₀ h3 (h1.trans h2.symm)
  · exact congrFun (congrArg Subtype.val h5) l

end BaseAux
open BaseAux

theorem lBase (H : LHt) (hM : LMachine) (hA : ComplexAutomorphismExtension) : MotiveRealizingExtensionOfEquations := by
  intro ℓ _ g d X Φ Q T
  let e₀ : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  choose C hC using fun c : Fin T.s × Fin (X.n + 1) × (Fin ((Q.D * d) ^ g) → Mon X.n Q.D) =>
    hM _ _ _ fun P => Set.Subsingleton.finite fun y h y' h' => funext fun l => e₀.injective (congrFun
      (unique Q c.2.1 T c.1 c.2.2 _ _ _ ((ideal_iff Q _ _ _ e₀ P y).1 h) ((ideal_iff Q _ _ _ e₀ P y').1 h')) l)
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  refine ⟨|C₀| * (Fintype.card (Option (Fin ((Q.D * d) ^ g)) × Fin (X.n + 1)) + 1), fun x e z k b hz hJ hb => ?_⟩
  have h1 : ∀ t, ∃ (P : Fin (X.n + 1) → Qbar) (i : _), P i = 1 ∧ Same (fun j => e (P j)) ((Φ.fr z).θ (rat (Φ.fr z).Ω t)) ∧
      ∀ j, NumberField.absLogHeight₁ (P j) ≤ b := by
    intro t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((Φ.fr z).ne (rat (Φ.fr z).Ω t))
    have h2 := fun j => (H _ Unit _ b (hb t)).2.2.2.2.2.2 j i
    choose P hP using fun j => (hA.2.1 e _).1 (h2 j).1
    have h3 : P i = 1 := e.injective (by rw [hP, map_one, div_self hi])
    refine ⟨P, i, h3, ⟨Function.ne_iff.2 ⟨i, by simp [h3]⟩, _, funext fun j => (hP j).trans (div_eq_inv_mul _ _)⟩, fun j => ?_⟩
    rw [← NumberField.absLogHeight₁_map e, hP]
    exact (h2 j).2
  choose P i hi hP hh using h1
  obtain ⟨s, t, hs⟩ := exists_points (Q.hilb z _ le_rfl) _ hP
  have hx : (fun l => e (x l)) = z.1 := hz.symm
  have h2 := hC (k, i 0, s) (fun p => P (p.1.elim 0 t) p.2)
    (fun l => l.elim (of fun a j => mon (s j) (P (t a))).det⁻¹ x) ((ideal_iff Q _ _ _ e _ _).2 (by
      rintro ((f | f) | (p | j) | _ | _)
      · exact (hx ▸ z.2 :) f.1 f.2
      · exact (hx ▸ hJ :) f.1 f.2
      · change eval (fun i => e (P (t p.1) i)) (spec (fun l => e (x l)) _) = 0
        obtain ⟨-, c, hc⟩ := hP (t p.1)
        have h3 : spec z.1 (Q.eqs p.2) ∈ (Φ.fr z).van Q.D := by
          rw [Q.span]
          exact Submodule.subset_span ⟨_, rfl⟩
        rw [hx, hc, SiegelFamily.FormsOntoTheta.eval_smul h3.1,
          mem_ker_ev.1 ((SiegelFamily.FormsOntoTheta.ker_ev (Φ.fr z) Q.D).ge (x := ⟨_, h3.1⟩) h3) _, mul_zero]
      · change eval (fun i => e (P 0 i)) (spec (fun l => e (x l)) _) = 0
        have h3 : rat (Φ.fr z).Ω 0 = 0 := by
          rw [rat, ← map_zero (Φ.fr z).Ω]
          congr 1
          funext i
          simp
        rw [hx]
        exact (Q.origin z _ (hP 0).1).2 (h3 ▸ hP 0) j
      · change e _⁻¹ * _ - 1 = 0
        rw [map_inv₀, show e _ = _ from map_det e.toRatAlgHom s _]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hs)
      · change e (P 0 (i 0)) - 1 = 0
        rw [hi, map_one, sub_self]))
  have b0 : 0 ≤ b := (H _ Unit _ b (hb 0)).1
  have h3 := Finset.sum_le_card_nsmul Finset.univ (fun p : Option (Fin ((Q.D * d) ^ g)) × Fin (X.n + 1) =>
    NumberField.absLogHeight₁ (P (p.1.elim 0 t) p.2)) b fun p _ => hh _ _
  have h4 := Finset.sum_nonneg (s := Finset.univ) fun (p : Option (Fin ((Q.D * d) ^ g)) × Fin (X.n + 1)) _ =>
    NumberField.absLogHeight₁_nonneg (P (p.1.elim 0 t) p.2)
  rw [height, height, Fintype.sum_option] at h2
  rw [Finset.card_univ, nsmul_eq_mul] at h3
  refine le_trans ?_ (h2.trans ((mul_le_mul_of_nonneg_right ((hC₀ _).trans (le_abs_self _)) (by linarith)).trans ?_))
  · exact add_le_add_right (le_add_of_nonneg_left (NumberField.absLogHeight₁_nonneg _)) _
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h5 : (0 : ℝ) ≤ Fintype.card (Option (Fin ((Q.D * d) ^ g)) × Fin (X.n + 1)) := Nat.cast_nonneg _
    linarith

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
