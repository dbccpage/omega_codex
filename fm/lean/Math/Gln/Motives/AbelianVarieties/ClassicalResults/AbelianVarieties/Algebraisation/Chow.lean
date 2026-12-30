import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part04

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian (HomologyBasisIndex Same)
open Complex MvPolynomial
open ArtinSoluble.ThetaChow (IsLat Th Sys Sieg AffineConeMap)
open scoped Real

namespace ChowTheoremForTori
variable {g : ℕ} {τ : sym g}

def periodLinearMap (τ : sym g) : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] Fin g → ℂ where
  toFun := pos τ
  map_add' a b := by
    funext i
    simp only [pos, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext i
    simp only [pos, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul, mul_add, Finset.mul_sum,
      mul_left_comm]

def form (a : HomologyBasisIndex g → ℝ) : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, (-2 * I * a (.inl j)) • ContinuousLinearMap.proj j

theorem form_apply (a : HomologyBasisIndex g → ℝ) (z) : form a z = -2 * I * ∑ j, a (.inl j) * z j := by
  simp [form, Finset.mul_sum, mul_assoc]

theorem form_add (a b : HomologyBasisIndex g → ℝ) (z) : form (a + b) z = form a z + form b z := by
  simp only [form_apply, Pi.add_apply, ofReal_add, add_mul, mul_add, Finset.sum_add_distrib]

theorem form_neg (a : HomologyBasisIndex g → ℝ) (z) : form (-a) z = -form a z := by
  simp [form_apply]

theorem form_comm (a b : HomologyBasisIndex g → ℝ) : form b (pos τ a) = form a (pos τ b) +
    2 * I * (∑ j, (a (.inl j) * b (.inr j) : ℂ) - ∑ j, (b (.inl j) * a (.inr j) : ℂ)) := by
  have e : ∑ i, (b (.inl i) : ℂ) * ∑ j, τ.1 i j * a (.inl j) = ∑ i, (a (.inl i) : ℂ) * ∑ j, τ.1 i j * b (.inl j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [τ.2 i j]
    ring
  simp only [form_apply, pos, mul_add, Finset.sum_add_distrib, e]
  ring

def Law (τ : sym g) (w : ℕ) (f : (Fin g → ℂ) → ℂ) (a : HomologyBasisIndex g → ℝ) : Prop :=
  ∀ z, f (z + pos τ a) = exp (w * π * (2 * form a z + form a (pos τ a))) * f z

variable {w : ℕ} {f : (Fin g → ℂ) → ℂ}

theorem law_inr (j) : Law τ w f (Pi.single (.inr j) 1) ↔ ∀ z, f (z + Pi.single j 1) = f z := by
  have e : pos τ (Pi.single (.inr j) 1) = Pi.single j 1 := by
    funext i
    by_cases h : i = j <;> simp [pos, h]
  simp [Law, e, form_apply]

theorem law_inl (j) : Law τ w f (Pi.single (.inl j) 1) ↔ ∀ z, f (z + τ.1 j) =
    exp (-(π * I * (2 * w : ℕ) * τ.1 j j) - 2 * π * I * (2 * w : ℕ) * (z j + (0 : Fin g → ℂ) j)) * f z := by
  have e : pos τ (Pi.single (.inl j) 1) = τ.1 j := by
    funext i
    simp [pos, Pi.single_apply, apply_ite ofReal, τ.2 i j]
  have e2 : ∀ z, form (Pi.single (.inl j) 1) z = -2 * I * z j := fun z => by
    simp [form_apply, Pi.single_apply, apply_ite ofReal]
  refine forall_congr' fun z => ?_
  rw [e, e2, e2]
  refine Eq.congr_right ?_
  congr 2
  push_cast
  simp only [Pi.zero_apply]
  ring

theorem law_of_cl (h : IsClassicalThetaFunction (2 * w) τ 0 f) (a : HomologyBasisIndex g → ℤ) : Law τ w f fun i => a i := by
  let S : AddSubgroup (HomologyBasisIndex g → ℝ) :=
    { carrier := {a | (∀ i, ∃ k : ℤ, (k : ℝ) = a i) ∧ Law τ w f a}
      zero_mem' := ⟨fun _ => ⟨0, by simp⟩, fun z => by
        have : pos τ 0 = 0 := (periodLinearMap τ).map_zero
        simp [this, form_apply]⟩
      add_mem' := by
        rintro a b ⟨ha, la⟩ ⟨hb, lb⟩
        choose k hk using ha
        choose l hl using hb
        refine ⟨fun i => ⟨k i + l i, by simp [hk, hl]⟩, fun z => ?_⟩
        have e : pos τ (a + b) = pos τ a + pos τ b := (periodLinearMap τ).map_add a b
        rw [e, add_comm (pos τ a), ← add_assoc, la, lb, ← mul_assoc, ← exp_add]
        congr 1
        refine (exp_eq_exp_iff_exists_int.2 ⟨w * (∑ j, k (.inl j) * l (.inr j) - ∑ j, l (.inl j) * k (.inr j)), ?_⟩).symm
        simp only [form_add, map_add]
        rw [form_comm a b]
        simp only [← hk, ← hl]
        push_cast
        ring
      neg_mem' := by
        rintro a ⟨ha, la⟩
        choose k hk using ha
        refine ⟨fun i => ⟨-k i, by simp [hk]⟩, fun z => ?_⟩
        have e : pos τ (-a) = -pos τ a := (periodLinearMap τ).map_neg a
        have := la (z + -pos τ a)
        rw [neg_add_cancel_right] at this
        rw [e, this, ← mul_assoc, ← exp_add]
        simp only [form_neg, map_add, map_neg]
        rw [show (w : ℂ) * π * (2 * -form a z + - -form a (pos τ a)) +
          w * π * (2 * (form a z + -form a (pos τ a)) + form a (pos τ a)) = 0 by ring, exp_zero, one_mul] }
  have e : (fun i => (a i : ℝ)) = ∑ i, a i • Pi.single (M := fun _ => ℝ) i 1 := by
    rw [pi_eq_sum_univ' fun i => (a i : ℝ)]
    simp only [Int.cast_smul_eq_zsmul]
  have : (fun i => (a i : ℝ)) ∈ S := by
    rw [e]
    refine S.sum_mem fun i _ => S.zsmul_mem ⟨fun j => ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩, ?_⟩ _
    rcases i with i | i
    · exact (law_inl i).2 (h.tau i)
    · exact (law_inr i).2 (h.one i)
  exact this.2

variable (e : (HomologyBasisIndex g → ℝ) ≃L[ℝ] Fin g → ℂ)

def lattice : Submodule ℤ (Fin g → ℂ) where
  carrier := {a | ∀ i, e.symm a i ∈ Set.range ((↑) : ℤ → ℝ)}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' ha hb i := by
    obtain ⟨k, hk⟩ := ha i
    obtain ⟨l, hl⟩ := hb i
    exact ⟨k + l, by simp [hk, hl]⟩
  smul_mem' c a ha i := by
    obtain ⟨k, hk⟩ := ha i
    exact ⟨c * k, by rw [map_zsmul]; simp [hk]⟩

theorem isLat : IsLat (lattice e) := by
  refine ⟨⟨‖(e : (HomologyBasisIndex g → ℝ) →L[ℝ] Fin g → ℂ)‖, fun v => ⟨e fun i => -⌊e.symm v i⌋, fun i => ⟨-⌊e.symm v i⌋, by simp⟩, ?_⟩⟩, ?_⟩
  · have h : v + e (fun i => -⌊e.symm v i⌋) = e fun i => Int.fract (e.symm v i) := by
      conv_lhs => lhs; rw [← e.apply_symm_apply v]
      rw [← map_add]
      congr 1
    rw [h]
    refine (e : (HomologyBasisIndex g → ℝ) →L[ℝ] Fin g → ℂ).unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · have h : (lattice e : Set (Fin g → ℂ)) = ⋂ i, (fun a => e.symm a i) ⁻¹' Set.range ((↑) : ℤ → ℝ) :=
      Set.ext fun a => by rw [Set.mem_iInter]; rfl
    rw [h]
    exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

variable {e} (he : ⇑e = pos τ)
include he

theorem mem_of_cl (h : IsClassicalThetaFunction (2 * w) τ 0 f) (an : ∀ z, AnalyticAt ℂ f z) : f ∈ Th (lattice e) (fun a => form (e.symm a)) w := by
  refine ⟨h.diff, fun a ha v => ?_, an⟩
  choose k hk using ha
  have := law_of_cl h k v
  rw [funext hk, ← he] at this
  have e1 : e (fun i => e.symm a i) = a := e.apply_symm_apply a
  rw [e1] at this
  exact this

theorem cl_of_mem (h : f ∈ Th (lattice e) (fun a => form (e.symm a)) w) : IsClassicalThetaFunction (2 * w) τ 0 f := by
  have l : ∀ i, Law τ w f (Pi.single i 1) := fun i z => by
    have : f (z + e (Pi.single i 1)) = exp (w * π * (2 * form (e.symm (e (Pi.single i 1))) z +
        form (e.symm (e (Pi.single i 1))) (e (Pi.single i 1)))) * f z :=
      h.2 _ (fun j => ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩) z
    rwa [e.symm_apply_apply, he] at this
  exact ⟨h.1, fun j => (law_inr j).1 (l _), fun j => (law_inl j).1 (l _)⟩

theorem sieg (hB : StBasis) (hτ : τ ∈ siegel g) : Sieg (lattice e) fun a => form (e.symm a) := by
  classical
  refine ⟨2 ^ g, fun w n θ hθ hi => ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have := linearIndependent_le_span_aux' θ hi {1} (by
      rintro _ ⟨i, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨θ i 0, funext fun v => ?_⟩
      simpa using (ArtinSoluble.ThetaChow.Th.const (isLat e) (hθ i) v).symm)
    have p : 0 < 2 ^ g * (0 + 1) ^ g := by positivity
    simp only [Fintype.card_fin, Fintype.card_unique] at this
    exact this.trans p
  · have := (linearIndependent_le_span_aux' θ hi
      (Set.range fun (c : Fin g → Fin (2 * w)) z => classicalThetaSeries (2 * w) c τ (z + 0)) (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := (hB g (2 * w) τ 0 (by omega) hτ).2 _ (cl_of_mem he (hθ i))
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨k, funext fun z => ?_⟩
      simpa using (hk z).symm)).trans (Fintype.card_range_le _)
    simp only [Fintype.card_fin, Fintype.card_fun] at this
    rw [← mul_pow]
    exact this.trans (Nat.pow_le_pow_left (by omega) g)

theorem closed (hB : StBasis) (hτ : τ ∈ siegel g) {n : ℕ} (P : (Fin g → ℂ) → Fin (n + 1) → ℂ)
    (hcl : ∀ i, IsClassicalThetaFunction 3 τ 0 fun z => P z i) (an : ∀ i z, AnalyticAt ℂ (fun z => P z i) z) (h0 : ∀ z, P z ≠ 0)
    (hn : ∀ f, IsClassicalThetaFunction (2 * 3) τ 0 f → ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous 2 ∧ ∀ z, f z = eval (P z) Q)
    (hd : ∀ v (c : ℂ), fderiv ℂ P 0 v = c • P 0 → v = 0) : ZClosed P := by
  obtain ⟨M, ⟨q⟩⟩ : ∃ M, Nonempty (Fin M ≃ Fin (n + 1) × Fin (n + 1)) := ⟨_, ⟨finProdFinEquiv.symm⟩⟩
  let θ : Fin M → (Fin g → ℂ) → ℂ := fun k z => P z (q k).1 * P z (q k).2
  have hθ : ∀ i j, θ (q.symm (i, j)) = fun z => P z i * P z j := fun i j => by simp [θ]
  have hth : ∀ k, θ k ∈ Th (lattice e) (fun a => form (e.symm a)) 3 := fun k => by
    refine mem_of_cl he ⟨(hcl _).diff.mul (hcl _).diff, fun j z => ?_, fun j z => ?_⟩ fun z => (an _ z).mul (an _ z)
    · exact congrArg₂ (· * ·) ((hcl _).one j z) ((hcl _).one j z)
    · refine (congrArg₂ (· * ·) ((hcl _).tau j z) ((hcl _).tau j z)).trans ?_
      simp only [θ]
      rw [mul_mul_mul_comm, ← exp_add]
      congr 2
      push_cast
      ring
  have hs : Sys (lattice e) (fun a => form (e.symm a)) 3 θ := ⟨isLat e, hth, fun v => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 v)
    exact ⟨q.symm (i, i), by rw [hθ]; exact mul_ne_zero hi hi⟩⟩
  have hi : Function.Injective (fderiv ℂ (AffineConeMap θ) (1, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 0)
    replace hi : P 0 i ≠ 0 := hi
    have h1 : ∀ j, y.1 * (P 0 i * P 0 j) + (P 0 i * fderiv ℂ (fun z => P z j) 0 y.2 +
        P 0 j * fderiv ℂ (fun z => P z i) 0 y.2) = 0 := fun j => by
      have := hs.fd (1, 0) y (q.symm (i, j))
      rw [hy, hθ, fderiv_fun_mul ((hcl i).diff _) ((hcl j).diff _)] at this
      simpa using this.symm
    have h2 : y.2 = 0 := hd _ (-(y.1 * P 0 i + fderiv ℂ (fun z => P z i) 0 y.2) / P 0 i) (by
      have : fderiv ℂ P 0 = _ := fderiv_pi fun j => (hcl j).diff 0
      funext j
      rw [this]
      simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h1 j)
    have h3 := h1 i
    rw [h2] at h3
    exact Prod.ext (by simpa [hi] using h3) h2
  have hspan : Submodule.span ℂ (Set.range θ) = Th (lattice e) (fun a => form (e.symm a)) 3 := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hth)) fun f hf => ?_
    obtain ⟨Q, hQ, hf⟩ := hn f (cl_of_mem he hf)
    rw [funext hf]
    clear hf
    rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, sq, homogeneousSubmodule_one_eq_span_X,
      Submodule.span_mul_span] at hQ
    induction hQ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := h
      exact Submodule.subset_span ⟨q.symm (i, j), by simp [hθ]⟩
    | zero =>
      simp only [map_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ h h' =>
      simp only [map_add]
      exact Submodule.add_mem _ h h'
    | smul c _ _ h =>
      simp only [smul_eval]
      exact Submodule.smul_mem _ c h
  obtain ⟨s, hs', hi'⟩ := Sys.proj M θ hs hi
  obtain ⟨c, k, σ, hf, y, hy, -⟩ := hs'.fib (sieg he hB hτ) hi'
  intro x hx hQ
  have key : ∀ (x : Fin (n + 1) → ℂ) (R : MvPolynomial (Fin M) ℂ), eval x (aeval (fun k => X (q k).1 * X (q k).2) R) =
      eval (fun k => x (q k).1 * x (q k).2) R := fun x R => by
    have := comp_aeval_apply (f := fun k => (X (q k).1 * X (q k).2 : MvPolynomial _ ℂ)) (aeval x) R
    simp only [map_mul, aeval_X] at this
    exact this
  obtain ⟨v, t, ht⟩ := hs'.onto hf hy θ hspan (fun k => x (q k).1 * x (q k).2) fun j R hR h => by
    rw [← key]
    exact hQ _ _ (hR.aeval _ fun k => (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)) fun z => (key _ R).trans (h z)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  refine ⟨v, hx, t * P v i / x i, funext fun j => ?_⟩
  have := ht (q.symm (i, j))
  simp only [hθ, Equiv.apply_symm_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

end ChowTheoremForTori
open ChowTheoremForTori

theorem aChow : StSeries → StBasis → StNoBase → ANormal → ALefschetz → ChowTheoremLevelThree := by
  rintro hS hB hb hN hL g n ⟨τ, u, γ⟩ hn hm
  have hm' : Good ((τ, 0, γ) : Par g n 3) := hm
  have hτ : τ ∈ siegel g := hm.1
  have h1 := fun c => (hS g).2.2 3 c (by norm_num)
  have h2 := fun c => ((h1 c).2 τ hτ).2 0
  have hc := closed (e := (LinearEquiv.ofBijective (periodLinearMap τ) ((h1 0).2 τ hτ).1).toContinuousLinearEquiv) (τ := τ) rfl hB hτ
    (ProjectiveMapComplex (τ, 0, γ)) (fun i => ⟨Differentiable.fun_sum fun c _ => (h2 c).diff.const_mul _,
      fun j z => Finset.sum_congr rfl fun c _ => congrArg _ ((h2 c).one j z), fun j z => by
        simp only [ProjectiveMapComplex, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => (congrArg _ ((h2 c).tau j z)).trans (mul_left_comm _ _ _)⟩)
    (fun i z => Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul
      (AnalyticAt.comp (f := fun z => (τ, z + 0)) ((h1 c).1 (τ, z + 0) hτ)
        (analyticAt_const.prod (analyticAt_id.add analyticAt_const))))
    (hb g n 3 _ (by norm_num) hn hm') (fun f hf => hN g n _ hn hm' 2 f two_pos hf) ((hL g n _ hn hm').2 0)
  have e : ∀ z, ProjectiveMapComplex ((τ, 0, γ) : Par g n 3) z = ProjectiveMapComplex ((τ, u, γ) : Par g n 3) (z - u) := fun z => by
    funext i
    simp [ProjectiveMapComplex]
  intro x hx hQ
  obtain ⟨z, hz⟩ := hc x hx fun d Q h h' => hQ d Q h fun z => by simpa [e] using h' (z + u)
  exact ⟨z - u, e z ▸ hz⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
