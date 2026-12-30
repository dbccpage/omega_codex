import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.VanishingForms

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial DeformA
open scoped Real

namespace Deform
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def AnalyticFunctionAlgebra₃ (U : Set V) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : V → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ u : U, F u = f u}
  add_mem' := by
    rintro _ _ ⟨F, hF, h⟩ ⟨G, hG, h'⟩
    exact ⟨F + G, hF.add hG, fun u => by simp [h, h']⟩
  mul_mem' := by
    rintro _ _ ⟨F, hF, h⟩ ⟨G, hG, h'⟩
    exact ⟨fun v => F v * G v, hF.mul hG, fun u => by simp [h, h']⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

variable {U : Set V}

def mk (F : V → ℂ) (hF : AnalyticOnNhd ℂ F U) : AnalyticFunctionAlgebra₃ U := ⟨fun u => F u, F, hF, fun _ => rfl⟩

def val (u : U) : AnalyticFunctionAlgebra₃ U →+* ℂ := (Pi.evalRingHom _ u).comp (AnalyticFunctionAlgebra₃ U).val.toRingHom

theorem val_mk (F : V → ℂ) (hF : AnalyticOnNhd ℂ F U) (u : U) : val u (mk F hF) = F u := rfl

theorem ext_val {f g : AnalyticFunctionAlgebra₃ U} (h : ∀ u, val u f = val u g) : f = g := Subtype.ext (funext h)

theorem exists_rep (f : AnalyticFunctionAlgebra₃ U) : ∃ F : V → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ u : U, F u = val u f := f.2

theorem val_surjective (u : U) : Function.Surjective (val u) := fun c => ⟨mk (fun _ => c) analyticOnNhd_const, rfl⟩

theorem isDomain (ho : IsOpen U) (hc : IsPreconnected U) (u₀ : U) : IsDomain (AnalyticFunctionAlgebra₃ U) := by
  have : Nontrivial (AnalyticFunctionAlgebra₃ U) := (val u₀).domain_nontrivial
  have : NoZeroDivisors (AnalyticFunctionAlgebra₃ U) := ⟨fun {f g} hfg => by
    obtain ⟨F, hF, h⟩ := exists_rep f
    obtain ⟨G, hG, h'⟩ := exists_rep g
    refine or_iff_not_imp_left.2 fun hf => ext_val fun v => ?_
    obtain ⟨u, hu⟩ : ∃ u : U, F u ≠ 0 := by
      by_contra! h0
      exact hf (ext_val fun u => by rw [← h, h0, map_zero])
    rw [← h', map_zero]
    refine hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc u.2 ?_ v.2
    filter_upwards [(hF u u.2).continuousAt.eventually_ne hu, ho.mem_nhds u.2] with y hy hyU
    have := congrArg (val ⟨y, hyU⟩) hfg
    rw [map_mul, map_zero, ← h, ← h'] at this
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _
end

variable {g n d : ℕ}

theorem analyticOnNhd_thetaSeries_family (hS : StSeries) {l : ℕ} (hl : 0 < l) (c : Fin g → Fin l) (a : HomologyBasisIndex g → ℝ) :
    AnalyticOnNhd ℂ (fun μ : Par g n d => classicalThetaSeries l c μ.1 (pos μ.1 a + μ.2.1)) (dom g n d) := fun μ hμ => by
  have h1 : AnalyticAt ℂ (fun μ : Par g n d => (μ.1.1 : Fin g → Fin g → ℂ)) μ :=
    ((sym g).subtypeL.analyticAt _).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun μ : Par g n d => pos μ.1 a) μ := by
    refine analyticAt_pi_iff.2 fun i => AnalyticAt.add (Finset.analyticAt_fun_sum _ fun j _ => ?_) analyticAt_const
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 i) j).mul analyticAt_const
  have h3 : AnalyticAt ℂ (fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) μ :=
    analyticAt_fst.prod (h2.add (analyticAt_fst.comp analyticAt_snd))
  exact AnalyticAt.comp (g := fun p : sym g × (Fin g → ℂ) => classicalThetaSeries l c p.1 p.2)
    (f := fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) (((hS g).2.2 l c hl).1 _ hμ) h3

theorem analytic_frame (i c) : AnalyticOnNhd ℂ (fun μ : Par g n d => μ.2.2 i c) (dom g n d) := fun μ _ => by
  have h : AnalyticAt ℂ (fun μ : Par g n d => μ.2.2) μ := analyticAt_snd.comp analyticAt_snd
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) c

theorem analytic_Pt (hS : StSeries) (hd : 0 < d) (a : HomologyBasisIndex g → ℝ) (i) :
    AnalyticOnNhd ℂ (fun μ : Par g n d => Pt μ a i) (dom g n d) := fun μ hμ =>
  Finset.analyticAt_fun_sum _ fun c _ => (analytic_frame i c μ hμ).mul (analyticOnNhd_thetaSeries_family hS hd c a μ hμ)

theorem cl_eval (hS : StSeries) (hd : 0 < d) {μ : Par g n d} (hμ : μ ∈ dom g n d) {e : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hq : q.IsHomogeneous e) : IsClassicalThetaFunction (e * d) μ.1 μ.2.1 fun z => eval (ProjectiveMapComplex μ z) q := by
  have h (c : Fin g → Fin d) := (((hS g).2.2 d c hd).2 μ.1 hμ).2 μ.2.1
  refine ⟨?_, fun j z => ?_, fun j z => ?_⟩
  · have h1 (i) : Differentiable ℂ fun z => ProjectiveMapComplex μ z i := Differentiable.fun_sum fun c _ => (h c).diff.const_mul _
    simp only [eval_eq']
    fun_prop
  · have : ProjectiveMapComplex μ (z + Pi.single j 1) = ProjectiveMapComplex μ z := funext fun i => Finset.sum_congr rfl fun c _ => congrArg _ ((h c).one j z)
    rw [this]
  · have : ProjectiveMapComplex μ (z + μ.1.1 j) = exp (-(π * I * d * μ.1.1 j j) - 2 * π * I * d * (z j + μ.2.1 j)) • ProjectiveMapComplex μ z := by
      funext i
      simp only [ProjectiveMapComplex, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [(h c).tau j z]; ring
    rw [this, eval_smul_homog hq, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring

def univ (hS : StSeries) (hd : 0 < d) (a : HomologyBasisIndex g → ℝ) (i : Fin (n + 1)) : AnalyticFunctionAlgebra₃ (dom g n d) := mk _ (analytic_Pt hS hd a i)

theorem val_univ (hS : StSeries) (hd : 0 < d) (a : HomologyBasisIndex g → ℝ) (μ : dom g n d) : val μ ∘ univ hS hd a = Pt μ.1 a := rfl

theorem exists_interp (hS : StSeries) (hB : StBasis) (hd : 0 < d) {e : ℕ} (he : 0 < e) (m : dom g n d) :
    ∃ (pts : (Fin g → Fin (e * d)) → HomologyBasisIndex g → ℝ) (δ : AnalyticFunctionAlgebra₃ (dom g n d)) (w : _), val m δ ≠ 0 ∧ Interp (univ hS hd) e pts δ w := by
  have hl : 0 < e * d := Nat.mul_pos he hd
  obtain ⟨zs, hz⟩ := exists_points (hB g _ m.1.1 m.1.2.1 hl m.2).1
  choose pts hp using fun k => (((hS g).2.2 _ k hl).2 m.1.1 m.2).1.2 (zs k)
  let t (a) (c : Fin g → Fin (e * d)) : AnalyticFunctionAlgebra₃ (dom g n d) := mk _ (analyticOnNhd_thetaSeries_family hS hl c a)
  let Θ : Matrix _ _ (AnalyticFunctionAlgebra₃ (dom g n d)) := .of fun k c => t (pts k) c
  refine ⟨pts, Θ.det, fun a => t a ᵥ* Θ.adjugate, ?_, fun a s hs => ext_val fun μ => ?_⟩
  · rw [RingHom.map_det]
    convert hz using 2
    ext k c
    simp only [Θ, t, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, val_mk, hp]
  · obtain ⟨k, hk⟩ := (hB g _ μ.1.1 μ.1.2.1 hl μ.2).2 _ (cl_eval hS hd μ.2 (isHomogeneous_monomial (1 : ℂ) hs))
    have h1 (b) : val μ (eval (univ hS hd b) (monomial s 1)) = (val μ ∘ t b) ⬝ᵥ k := by
      rw [map_eval', map_monomial, map_one, val_univ, dotProduct_comm]
      exact hk _
    have h2 (c) : val μ ((t a ᵥ* Θ.adjugate) c) = ((val μ ∘ t a) ᵥ* ((val μ).mapMatrix Θ).adjugate) c := by
      rw [RingHom.map_vecMul, ← RingHom.map_adjugate]
      rfl
    simp only [map_mul, map_sum, h1, h2, RingHom.map_det]
    change _ = ((val μ ∘ t a) ᵥ* ((val μ).mapMatrix Θ).adjugate) ⬝ᵥ ((val μ).mapMatrix Θ *ᵥ k)
    rw [← dotProduct_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

theorem exists_det (hn : n + 1 = d ^ g) : ∃ γ : AnalyticFunctionAlgebra₃ (dom g n d), ∀ μ : dom g n d, val μ γ ≠ 0 ↔ Good μ.1 := by
  let u : (Fin g → Fin d) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp [hn])
  refine ⟨(Matrix.of fun k c => mk _ (analytic_frame (u k) c)).det, fun μ => ?_⟩
  rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  exact (linearIndependent_equiv u (f := μ.1.2.2)).trans (and_iff_right μ.2).symm

theorem van_eq (hS : StSeries) (hd : 0 < d) {F : Frame g n d} {m : Par g n d} {T} (h : F.Realises m T) (e : ℕ) :
    F.van e = van (Pt m) e := by
  obtain ⟨hg, -, ⟨-, L, hL⟩, hs⟩ := h
  ext q
  refine and_congr_right fun (hq : q.IsHomogeneous e) => ⟨fun h a => ?_, ?_⟩
  · obtain ⟨-, c, hc⟩ := hs a
    have : eval (F.θ (chg F.Ω T a)) q = 0 := h _ ⟨_, rfl⟩
    rw [hc, eval_smul_homog hq, this, mul_zero]
  · rintro h _ ⟨w, rfl⟩
    obtain ⟨a, ha⟩ := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 m.1 hg.1).1.2 (L.symm w)
    obtain ⟨h0, c, hc⟩ := hs a
    have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hc, zero_smul])
    have := h a
    rw [hc, eval_smul_homog hq, hL, ha, L.apply_symm_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc0)

end Deform
open Deform

theorem deform : AppellHumbertInputs → StSeries → StBasis → StNoBase → StHom → StDeform := by
  intro _ hS hB hN hH ℓ _ g d X M z m T hR
  have hd : 0 < d := by have := M.two; omega
  have hD : 0 < M.eqns.D := by have := M.eqns.two; omega
  let m' : dom g X.n d := ⟨m, hR.1.1⟩
  have ho : IsOpen (dom g X.n d) := (hS g).1.preimage continuous_fst
  have hc : Convex ℝ (dom g X.n d) := fun _ h _ h' _ _ ha hb hab => (hS g).2.1 h h' ha hb hab
  have := isDomain ho hc.isPreconnected m'
  let A := AnalyticFunctionAlgebra₃ (dom g X.n d)
  let 𝔭 : Ideal A := RingHom.ker (val m')
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let O := Localization.AtPrime 𝔭
  let ι : A →+* O := algebraMap A O
  let ρ : O →+* ℂ := IsLocalization.lift (M := 𝔭.primeCompl) (g := val m') fun y => Ne.isUnit y.2
  have hρ (a : A) : ρ (ι a) = val m' a := IsLocalization.lift_eq _ _
  have hsur : Function.Surjective ρ := fun c => (val_surjective m' c).elim fun a ha => ⟨ι a, (hρ a).trans ha⟩
  have : IsLocalHom ρ := IsLocalHom.of_surjective ρ hsur
  let P (a : HomologyBasisIndex g → ℝ) : Fin (X.n + 1) → O := ι ∘ univ hS hd a
  have hP : (fun a => ρ ∘ P a) = Pt m := funext fun a => funext fun i => hρ _
  have step (e : ℕ) (he : M.eqns.D ≤ e) : ∃ (pts : (Fin g → Fin (e * d)) → HomologyBasisIndex g → ℝ) (δ : O) (w : _),
      Interp P e pts δ w ∧ IsUnit δ ∧ Onto (fun k => P (pts k)) e := by
    obtain ⟨pts, δ, w, hδ, h⟩ := exists_interp hS hB hd (hD.trans_le he) m'
    have hu : IsUnit (ρ (ι δ)) := by rw [hρ]; exact hδ.isUnit
    refine ⟨pts, ι δ, _, h.map ι, IsUnit.of_map ρ _ hu,
      Onto.lift ρ hsur (onto_field (P := fun a => ρ ∘ P a) (pts := pts) ((h.map ι).map ρ) hu ?_)⟩
    have := M.eqns.hilb z e he
    rw [Frame.Hilb, van_eq hS hd hR, ← hP] at this
    rw [this]
    simp [P]
  obtain ⟨p₀, δ₀, w₀, i₀, u₀, o₀⟩ := step _ le_rfl
  obtain ⟨p₁, δ₁, w₁, i₁, u₁, o₁⟩ := step _ (Nat.le_succ _)
  have hl := fun q => exists_lift_van ρ hsur i₀ u₀ o₀ (q := q)
  have gen := M.eqns.gen z
  rw [van_eq hS hd hR, van_eq hS hd hR, ← hP] at gen
  obtain ⟨x, hx, hxz, hxe, hxo⟩ := M.eqns.deform O ρ (van P M.eqns.D) (P 0) z hsur (fun p hp => ⟨hp.1, hp.2 0⟩)
    (freePiece i₀ u₀ o₀ (by simp) fun p hp => Ideal.subset_span hp)
    (freePiece i₁ u₁ o₁ (by simp) (van_succ_le ρ hsur hl i₁ u₁ o₁ gen))
    (by
      rw [van_eq hS hd hR, ← hP]
      refine le_antisymm (fun q hq => Submodule.subset_span ((Set.mem_image _ _ _).2 (hl q hq))) (Submodule.span_le.2 ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact map_mem ρ hp)
    (by
      have := hR.2.2.2 0
      rw [chg, mulVec_zero, map_zero, ← hP] at this
      exact this)
  obtain ⟨h, a, ha, hsp⟩ := spread (n := X.n) 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors x
  obtain ⟨γ, hγ⟩ := exists_det M.card
  obtain ⟨H, hH', eH⟩ := exists_rep h.1
  obtain ⟨Γ, hΓ, eΓ⟩ := exists_rep γ
  choose Y hY eY using fun i => exists_rep (a i)
  have hm : val m' h.1 ≠ 0 := h.2
  refine ⟨fun μ => H μ * Γ μ, fun μ i => Y i μ / H μ, hH'.mul hΓ, ?_, ?_, fun μ hμ => ?_, fun μ hμ h0 => ?_⟩
  · exact mul_ne_zero ((eH m').trans_ne hm) ((eΓ m').trans_ne ((hγ m').2 hR.1))
  · funext i
    have := congrArg ρ (ha i)
    rw [map_mul, hρ, hρ] at this
    change Y i m'.1 / H m'.1 = _
    rw [eY i m', eH m', this, mul_div_cancel_left₀ _ hm, ← hxz]
    rfl
  · exact analyticAt_pi_iff.2 fun i => (hY i μ hμ.1).div (hH' μ hμ.1) (left_ne_zero_of_mul hμ.2)
  · let μ' : dom g X.n d := ⟨μ, hμ⟩
    obtain ⟨s1, s2⟩ := hsp (val μ') ((eH μ').symm.trans_ne (left_ne_zero_of_mul h0))
    have hg : Good μ := (hγ μ').1 ((eΓ μ').symm.trans_ne (right_ne_zero_of_mul h0))
    let z' : Pts X := ⟨fun i => val μ' (a i) / val μ' h.1, fun f hf => s1 f (hx f hf)⟩
    have hne (b) : Pt μ b ≠ 0 := hN _ _ _ μ M.two M.card hg _
    obtain ⟨T', hT'⟩ := hH _ _ _ (M.fr z') μ hd hg
      (fun b => M.eqns.points z' _ (hne b) fun j => s2 (univ hS hd b) _ (eval_span (hxe j) b))
      ((M.eqns.origin z' _ (hne 0)).1 fun j => s2 (univ hS hd 0) _ (hxo j))
    exact ⟨z', T', funext fun i => congrArg₂ (· / ·) (eY i μ') (eH μ'), hT'⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
