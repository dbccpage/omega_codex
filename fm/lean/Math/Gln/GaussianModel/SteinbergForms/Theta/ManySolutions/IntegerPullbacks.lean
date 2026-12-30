import Gln.GaussianModel.SteinbergForms.Legs.Heights.Main
import Mathlib.NumberTheory.Padics.Complex

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Legs.Heights MvPowerSeries Matrix Finset Submodule
open scoped Classical

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {Λ : Submodule ℤ V} {H : Matrix ι ι ℂ} {F : V → MvPowerSeries ι Qbar}

def times (m : ℕ) : (V → MvPowerSeries ι Qbar) →ₐ[Qbar] V → MvPowerSeries ι Qbar := pullJets (m • ·) (dilate m)

omit [Module ℚ V] in
@[simp] theorem times_apply (m a) : times m F a = (dilate (m : Qbar)).pull (F (m • a)) := rfl

theorem times_mem (h : F ∈ A.Θ Λ H) (m : ℕ) : times m F ∈ A.Θ Λ (m ^ 2 • H) := by
  convert (Torus.Hom.scalar A m).pull_mem_Θ (Λ := Λ) (fun a h => by simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem h m) h using 2
  · ext; simp [Torus.Hom.cls, smul_one_eq_diagonal, -nsmul_eq_mul]; simp; ring
  · ext1; simp [Torus.Hom.pull_apply, dilate, smul_one_eq_diagonal]; simp [Nat.cast_smul_eq_nsmul]

def forms (A : Torus V ι) : Matrix ι ι ℂ →+ V →ₗ[ℚ] V →ₗ[ℚ] ℝ := .mk' (fun H => AddMonoidHom.toRatLinearMap <| .mk'
  (fun a => AddMonoidHom.toRatLinearMap <| .mk' (A.form H a) (by simp [Torus.form, herm_add_right])) fun _ _ => by ext; change A.form _ _ _ = A.form _ _ _ + A.form _ _ _; simp [Torus.form, herm_add_left])
  fun _ _ => by ext; change A.form _ _ _ = A.form _ _ _ + A.form _ _ _; simp [Torus.form, herm, add_mulVec]

@[simp] theorem forms_apply (a b) : forms A H a b = A.form H a b := rfl

variable [Λ.IsLattice ℚ]

variable (A Λ) in
theorem exists_classes : ∃ s : Finset (Matrix ι ι ℂ), (∀ H ∈ s, A.Ample Λ H) ∧ ∀ H, A.Ample Λ H → H ∈ span ℤ s := by
  let b := (Module.Free.chooseBasis ℤ Λ).extendOfIsLattice ℚ
  let f : Matrix ι ι ℂ →ₗ[ℤ] _ × _ → ℝ := AddMonoidHom.toIntLinearMap <| .mk' (fun H i => forms A H (b i.1) (b i.2)) fun _ _ => by rw [map_add]; rfl
  have fg : (span ℤ {H | A.Ample Λ H}).FG := by
    refine fg_of_fg_map_of_fg_inf_ker f (.of_le (fg_pi fun _ => fg_span_singleton (1 : ℝ)) ((map_span_le ..).2 fun H h i _ => ?_)) (.of_le fg_bot fun H m => ?_)
    · obtain ⟨k, e⟩ := h.divisible (b i.1) (by simp [b]) (b i.2) (by simp [b])
      exact mem_span_singleton.2 ⟨24 * k, by simp [f, e]⟩
    have z : forms A H = 0 := b.ext fun i => b.ext fun j => congrFun m.2 (i, j)
    exact herm_ext fun x y => A.denseRange_emb.induction_on₂ (p := fun x y => (herm H x y).im = (herm 0 x y).im) (isClosed_eq (by unfold herm; fun_prop) (by unfold herm; fun_prop))
      (fun a b => congr($z a b).trans (by simp [herm])) x y
  obtain ⟨s, l, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 fg
  exact ⟨s, l, fun _ h => e ▸ subset_span h⟩

theorem phase_zero' : phase 0 = 1 := toC.injective (by simp [toComplex_phase (x := 0) ⟨0, by simp⟩])

theorem apply_of_mem (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) {a} (t : a ∈ Λ) : F a = F 0 := by
  simpa [Torus.form, herm, phase_zero'] using congrFun (Torus.translate_eq h.rational m t) 0

theorem exists_translate (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) {q : ℕ} (p : 0 < q) {a} (t : q • a ∈ Λ) : ∃ G ∈ A.Θ Λ (q ^ 2 • H),
    G 0 = (dilate (q : Qbar)).pull (F a) ∧ ∀ (P : QPlace) b, P.v (constantCoeff (G b)) = P.v (constantCoeff (F (q • b + a))) := by
  obtain ⟨a, rfl⟩ : ∃ b, q • b = a := ⟨(q : ℚ)⁻¹ • a, by simp [← Nat.cast_smul_eq_nsmul ℚ, p.ne']⟩
  have r := (h.nsmul (pow_pos p 2)).rational
  refine ⟨_, Torus.translate_mem_Θ r (times_mem m q) (b := a) fun b m => ?_, ?_, fun P b => ?_⟩
  · obtain ⟨k, e⟩ := h.divisible _ t b m
    refine ⟨24 * k, .trans ?_ (mod_cast e)⟩
    simp only [← forms_apply, map_nsmul, LinearMap.smul_apply, sq, mul_smul]
  · simp [Torus.form, herm, phase_zero']
  · obtain ⟨x, e⟩ := r.rat a b
    have : phase x ^ (2 * x.den) = 1 := toC.injective <| by
      rw [map_pow, toComplex_phase ⟨x, rfl⟩, ← Complex.exp_nat_mul, map_one, ← Complex.exp_int_mul_two_pi_mul_I x.num, show (x.num : ℂ) = x * x.den from mod_cast x.mul_den_eq_num.symm]
      push_cast; ring_nf
    replace := (pow_eq_one_iff_of_nonneg zero_le (by simp)).1 ((map_pow P.v ..).symm.trans (this ▸ map_one P.v))
    rw [Torus.translate_apply, e]; simp [this]

variable [A.Algebraic]

omit [Λ.IsLattice ℚ] [A.Algebraic] in
theorem log_mul {P} (X : Abelian.Model A Λ P) (m : ℕ) : X.log.comp ((X.law.mul m).map P.ring.subtype) = (dilate (m : Qbar)).comp X.log := by
  induction m with
  | zero => ext1; simp [Law.mul]
  | succ m ih =>
    ext1 i
    rw [Law.mul, Nat.cast_succ, add_one_zsmul, Law.Pt.germ_add, ← Law.mul, Law.sum, Germ.map_comp, Germ.map_pair, X.log.comp_apply, Germ.comp_pull, X.log_add, map_add,
      ← Germ.comp_pull, ← Germ.comp_pull, Germ.inl_comp, Germ.inr_comp, ← Germ.comp_apply, ih]
    simp [add_smul]

theorem exists_Θ_le (h : A.Ample Λ H) {m : ℕ} (p : 0 < m) : ∃ H', A.Ample Λ H' ∧ A.Θ Λ (m ^ 2 • H + H') ≤ (A.Θ Λ H).map (times m).toLinearMap * A.Θ Λ H' := by
  obtain ⟨P, ⟨X⟩⟩ : ∃ P, Nonempty (Abelian.Model A Λ P) :=
    let ⟨K, h⟩ := A.exists_model Λ
    have refl (p) : LeAt p Λ Λ := fun a m => ⟨1, by simpa⟩
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    ⟨_, h (.ofEmb (IsAlgClosed.lift : Qbar →ₐ[ℚ] PadicAlgCl 2).toRingHom 2 (by
      rw [← map_natCast (algebraMap ℚ_[2] _), norm_algebraMap']; exact Padic.norm_p_lt_one) K) subset_rfl Λ (refl _) (refl _)⟩
  obtain ⟨u, -, -, H', h', le⟩ := X.pull_mul h m p
  have amp := (h.nsmul (pow_pos p 2)).add h'
  let S := (A.Θ Λ H).map (times m).toLinearMap * A.Θ Λ H'
  have sub : S ≤ A.Θ Λ (m ^ 2 • H + H') := mul_le.2 fun _ ⟨G, g, e⟩ F f => e ▸ Torus.mul_mem_Θ (times_mem g m) f
  have := Torus.finite_Θ amp.posDef amp.even
  have := finiteDimensional_of_le sub
  let ev (t : MvPowerSeries ι Qbar) : (V → MvPowerSeries ι Qbar) →ₗ[Qbar] _ := .mulLeft Qbar t ∘ₗ X.log.pull.toLinearMap ∘ₗ .proj 0
  let T := S.map (ev ((u 0).map P.ring.subtype * ((X.law.mul m).map P.ring.subtype).pull (X.triv H 0) * X.triv H' 0))
  have key (f) (i : f ∈ X.Θ (m ^ 2 • H + H')) : (f 0).map P.ring.subtype ∈ T := by
    refine Submodule.mul_induction_on (le i) ?_ fun _ _ a b => by simpa only [Pi.add_apply, map_add] using add_mem a b
    rintro _ ⟨_, ⟨g, i, rfl⟩, rfl⟩ e j
    obtain ⟨⟨G, i, x⟩, E, j, y⟩ := And.intro (X.exists_generic h g i) (X.exists_generic h' e j)
    replace x : (g 0).map P.ring.subtype = _ := x 0 (zero_mem _)
    replace y : (e 0).map P.ring.subtype = _ := y 0 (zero_mem _)
    refine ⟨times m G * E, mul_mem_mul ⟨G, i, rfl⟩ j, ?_⟩
    change _ * X.log.pull (times m G 0 * E 0) = (u 0 * (X.law.mul m).pull (g (m • 0)) * e 0).map P.ring.subtype
    simp only [times_apply, smul_zero, map_mul, Germ.map_pull, x, y, ← Germ.comp_pull, log_mul]; ring
  obtain ⟨r, f, b, rel⟩ := X.exists_bases amp
  have into : (ev (X.triv (m ^ 2 • H + H') 0) ∘ₗ (A.Θ Λ _).subtype).range ≤ T := LinearMap.range_le_iff_comap.2 <| (eq_top_iff_forall_basis_mem b).2 fun i =>
    Set.mem_of_eq_of_mem (s := T) (rel i 0 (zero_mem _)).symm (key _ (f i).2)
  refine ⟨H', h', (eq_of_le_of_finrank_le sub (((LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun F z => ?_)).ge.trans (finrank_mono into)).trans (finrank_map_le ..))).ge⟩
  obtain ⟨t, e⟩ := X.triv_unit (m ^ 2 • H + H') 0
  replace z : X.log.pull (F.1 0) = 0 := (mul_eq_zero.1 z).resolve_left fun z => t.ne_zero (Subtype.ext (e.symm.trans (by rw [z]; rfl)))
  exact Subtype.ext (Torus.eq_zero_of_jet F.2 (a := 0) (by rw [← Germ.id_pull (F.1 0), ← Germ.comp_inv X.isUnit_jacobian, Germ.comp_pull, z, map_zero]))

theorem exists_Θ_eq (h : A.Ample Λ H) {m : ℕ} (p : 0 < m) : ∃ c > 0, ∀ k, A.Θ Λ ((c + k + 1) • m ^ 2 • H) = A.Θ Λ ((c + k) • m ^ 2 • H) * (A.Θ Λ H).map (times m).toLinearMap := by
  obtain ⟨H', h', le⟩ := exists_Θ_le h p
  have sub : (A.Θ Λ H).map (times m).toLinearMap ≤ A.Θ Λ (m ^ 2 • H) := map_le_iff_le_comap.2 fun _ g => times_mem g m
  have mul {G G' K} (e : G + G' = K) : A.Θ Λ G * A.Θ Λ G' ≤ A.Θ Λ K := mul_le.2 fun _ f _ g => e ▸ Torus.mul_mem_Θ f g
  replace h := h.nsmul (pow_pos p 2)
  generalize m ^ 2 • H = G at *
  obtain ⟨n, rest⟩ := (h.eventually_sub (h.add h').posDef.1 (h.add h').divisible).exists
  obtain ⟨c, l⟩ := Torus.Θ_le_mul (A := A) (Λ := Λ) (H := ![G + H', n • G - (G + H'), G]) (by intro i; fin_cases i; exacts [h.add h', rest, h])
  refine ⟨(c + 1) * n + 1, by simp, fun k => le_antisymm ?_ (by grw [sub, mul (succ_nsmul ..).symm])⟩
  refine le_trans (congrArg _ ?_).le ((l ![c, c + 1, k + 2] 0 le_rfl).trans ((mul_le_mul_right le _).trans ?_))
  · simp only [Fin.sum_univ_three, Matrix.cons_val]; module
  · rw [← mul_assoc, mul_right_comm]; exact mul_le_mul_left (mul (by simp only [Fin.sum_univ_three, Matrix.cons_val]; module)) _

end SteinbergForms.Theta.Many
