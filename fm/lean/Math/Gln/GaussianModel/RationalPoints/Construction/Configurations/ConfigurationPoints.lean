import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Kernels
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Factors
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.RiemannRoch

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Filter Topology Finset
open Zeros.ThetaDivisorTraces hiding Test
open Rules (Square Factor)
variable {Z : Flow} {L : Lin} [World L] (T : Tr Z)

theorem exists_pointEnsembleRules_on {C : Square L Z} [C.Wide] [C.Subadditive] [C.Flat] (H : ∀ A : Zeros.ThetaDivisorTraces.Test Z, 0 ≤ A → C.Fin A ∧ C.E A = T.E A)
    (F : ℕ → Factor C) (d : ∀ {i j}, i ≠ j → Disjoint (F i).sites (F j).sites) :
    ∃ P : PointEnsembleRules L T, (∀ i φ, P.K i (F i).width φ = (F i).K φ) ∧ ∀ i A, C.Alg A → P.Γ i (F i).width A = (F i).Γ A := by
  obtain ⟨u, one, exp⟩ : ∃ u : ℕ → ℝ → Z, (∀ i, u i (F i).width = 1) ∧ ∀ i {w}, 0 < w → Z.exp (u i w) = (F i).width / w :=
    ⟨fun i w => scale (w / (F i).width), fun i => by simp [scale], fun i w p => by rw [exp_scale (div_pos p (F i).width_pos), inv_div]⟩
  have sections {i w} {A : L.Sub Unit} (p : 0 < w) (a : C.Alg A) (o : On (F i).sitesᶜ A) (J) {m} (e : C.degree J = Z.exp (u i w) * m) :
      w * rk ((F i).Γ (C.tr (u i w) A) ⊓ (F i).van J) = h0 ⊥ A (w - m) := by
    have x := (F i).rk_sections (C.alg_reg (C.alg_tr (u i w) a)) (C.on_tr a o _) le_rfl J
    have y := C.h0_tr a (u i w) (w - m)
    rw [(F i).T_width, inf_top_eq] at x
    rw [mul_sub, ← e, exp i p, div_mul_cancel₀ _ p.ne', ← x] at y
    have := (F i).width_pos
    field_simp at y; linarith
  refine ⟨{
    C with
    S i := (F i).sites
    disjoint := d
    K i w φ := (F i).K (Z.pullback (u i w) φ)
    Γ i w A := (F i).Γ (C.tr (u i w) A)
    alg_K i _ _ := (F i).alg_K _
    on_K i _ _ := (F i).on_K _
    bdl_K i _ A p := (F i).bundle_kernel_of_finite (fin_pullback (H A p).1 _).1
    const_Γ i _ _ := (F i).const_Γ _
    on_Γ i _ _ _ a o := (F i).on_Γ Set.subset_union_left (On.inr (C.on_tr a o _))
    Γ_inf i _ _ _ a b := by rw [(C.tr _).map_inf a b, Factor.Γ_inf]
    Γ_const {i} _ _ k o := by rw [C.tr_const _ k, (F i).Γ_const k o]
    rk_Γ p a o := by simpa using sections (m := 0) p a o 0 (by simp)
    rk_K i w φ p h := ?_
    K_sup i w φ ψ h k := ?_
    ht_K i w A p l := ?_
    symm {i j} w v A n p := ?_
    leading {y j} w v z ψ f ε n p q pε := ?_
    freeze s w φ X k h := ?_ }, fun i φ => congrArg (F i).K (by ext; simp [one, Flow.pullback]), fun i A a => by simp only [one, C.tr_one a]⟩
  · have pos := (F i).width_pos
    apply mul_left_cancel₀ pos.ne'
    rw [mul_left_comm, (F i).rk_K (h.profile.pullback _), mul_max_of_nonneg _ _ p.le, mul_max_of_nonneg _ _ pos.le, Rules.mass_pullback, exp i p]
    congr 1
    · change _ = _ * (_ - Rules.mass φ); field_simp
    · simp
  · rw [← (F i).K_sup (h.profile.pullback _) (k.profile.pullback _)]
    exact congrArg _ (funext fun _ => mul_max_of_nonneg _ _ (Z.exp_pos _).le)
  · have pw := (μ_nonneg p).trans_lt l
    have pF := (F i).width_pos
    obtain ⟨fin, e⟩ := fin_pullback (H A p).1 (u i w)
    have m : Rules.mass (Z.pullback (u i w) A) = (F i).width / w * μ A := by rw [Rules.mass_pullback, exp i pw]; rfl
    have n : Rules.comass (Z.pullback (u i w) A) = ν A := by rw [pullback_eq, Rules.comass_adj, Rules.mass_shift, Rules.mass_adj]; rfl
    have pos : 0 < (F i).width - Rules.mass (Z.pullback (u i w) A) := by rw [m, sub_pos]; field_simp; exact l
    have := tendsto_nhds_unique ((F i).tendsto_defect fin.1 pos.le (by linarith) ((F i).bundle_kernel_inf_truncation fin (by linarith)).1) (Square.Flat.out fin pos)
    rw [add_sub_cancel, (F i).T_width, inf_top_eq, sub_eq_iff_eq_add, m, n, e, exp i pw, (H A p).2] at this
    apply mul_left_cancel₀ pF.ne'
    rw [mul_left_comm, this, Tr.hgt]; field_simp; ring
  · have h := (fin_pullback (H A p).1 (u i w)).1.1
    rw [Factor.tr_K _ h.profile, Factor.tr_K _ ((isBoundedProfile_of_nonneg (Zeros.ThetaDivisorTraces.Test.star_nonneg p)).profile.pullback _), Factor.symm (d n) (h.shift _), Rules.adj_shift,
      pullback_eq (u i w), Rules.adj_adj, shift_pullback]; rfl
  · have h := (fin_pullback (H ψ p).1 (u j v)).1.1
    obtain ⟨Y, b, o, e, δ, pδ, k⟩ := exists_leading (d n) (h.shift (u y w)) (fin_pullback (H f q).1 (u j v)).1 ((u y w)⁻¹ * z) pε
    refine ⟨Y, b, o, ?_, ?_⟩
    · convert e using 3; ext; simp [Flow.shift, Flow.pullback, Zeros.shift, mul_add, mul_assoc]
    filter_upwards [eventually_add_mul_lt pδ 1, eventually_add_mul_lt pδ (Z.exp (u y w))] with η x x' χ χ' l
    rw [Factor.tr_K _ h.profile]
    convert k _ (Z.pullback (u y w) (χ' - χ)) (l.1.profile.pullback (u y w)) ⟨(l.2.profile.sub l.1.profile l.le).pullback _, fun σ => ?_, fun {σ} n => ?_⟩ using 3
    · ext; simp [Flow.pullback, mul_sub]
    · simp only [Flow.pullback, Pi.sub_apply]; nlinarith [l.thin (u y w * σ), Z.exp_pos (u y w)]
    · rw [← dist_mul_left (u y w), mul_inv_cancel_left]
      linarith [l.near ((l.le _).lt_of_ne' (sub_ne_zero.1 (right_ne_zero_of_mul n)))]
  · obtain ⟨y, dom, e, val⟩ := ((C.eventually_dom (C.const_alg k)).and ((C.val_const k).and (s.eventually_all.2 fun i _ => (F i).val_K))).exists
    have val (i hi) := val i hi _ ((h i hi).2.profile.pullback (u i (w i)))
    have dom' := (C.dom y).finsetInf fun i hi => (val i hi).1
    refine ⟨fun i => (F i).van (C.graph y (Z.pullback (u i (w i)) (φ i))), ?_, fun i hi => ⟨(F i).const_van _, (F i).on_van _, fun A a o => ?_⟩⟩
    · rw [← (C.val y).rk_eq ((C.dom y).inf dom dom'), (C.val y).map_inf dom dom', (C.val y).map_finsetInf fun i hi => (val i hi).1, e,
        Finset.inf_congr rfl fun i hi => (val i hi).2]
    · exact sections (h i hi).1 a o _ (by rw [C.degree_graph y ((h i hi).2.profile.pullback _), Rules.mass_pullback]; rfl)

variable [Sheaves L] [Places L] {c : Curve L Z} {I : Type*} [DecidableEq I] {F : I → Axis c} {s : Finset I}

theorem rk_eq_det_of_tests (H : ∀ A : Zeros.ThetaDivisorTraces.Test Z, 0 ≤ A → c.square.Fin A ∧ c.square.E A = T.E A)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i).sites (F j).sites) {ψ : I → I → Zeros.ThetaDivisorTraces.Test Z} {x : I → Z → ℝ} {m : I → I → ℝ}
    (nonneg : ∀ i j, 0 ≤ ψ i j) (adj : ∀ i j, star (ψ i j) = ψ j i) (self : ∀ i, ψ i i = 0) (p : ∀ i ∈ s, IsBoundedProfile (x i))
    (fits : ∀ i ∈ s, ∀ j ∈ s, T.Fits (ψ i j) (m i j) (m j i)) (room : ∀ i ∈ s, ∑ j ∈ s, m i j < (F i).width - Rules.mass (x i)) :
    (∏ i ∈ s, (F i).width) * rk (states F s (fun i j => ψ i j) ⊓ s.inf fun i => (F i).K (x i)) =
      DeterminantCycleExpansion.det T.tr s fun i j => if i = j then ((F i).width - Rules.mass (x i) - ∑ k ∈ s, Rules.mass (ψ i k)) • 1 else ψ i j := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨o, -⟩
  · simp [states]
  have : Nonempty I := ⟨o⟩
  obtain ⟨e, inj⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  obtain ⟨u, inv⟩ : ∃ u : ℕ → I, ∀ i ∈ s, u (e i) = i := ⟨_, fun _ m => inj.leftInvOn_invFunOn m⟩
  obtain ⟨G, eG, dG⟩ : ∃ G : ℕ → Axis c, (∀ i ∈ s, G (e i) = F i) ∧ ∀ {i j}, i ≠ j → Disjoint (G i).sites (G j).sites := by
    have k := s.countable_toSet.biUnion fun i _ => (F i).countable
    obtain ⟨G, -, new⟩ := Axis.exists_wide c k 0
    obtain ⟨g, copies, -⟩ := exists_copies ℕ k G.countable Set.countable_empty new
    have far (i) (m : i ∈ s) (n) := Set.disjoint_iUnion₂_left.1 (copies.shared n) i m
    refine ⟨fun n => if u n ∈ s ∧ e (u n) = n then F (u n) else G.copy (g n), by simp +contextual [inv], fun {i j} n => ?_⟩
    dsimp only; split_ifs with a b b
    exacts [d _ a.1 _ b.1 (by grind), by simpa using far _ a.1 j, by simpa using (far _ b.1 i).symm, by simpa only [Axis.copy_sites] using copies.pairwise n]
  obtain ⟨P, eK, eΓ⟩ := exists_pointEnsembleRules_on T H (fun i => (G i).factor) dG
  simp only [Axis.factor_width, Axis.factor_Γ] at eK eΓ
  have sum (i) (m : i ∈ s) (f : ℕ → ℝ) : ∑ j ∈ (s.image e).erase (e i), f j = ∑ j ∈ s, f (e j) - f (e i) := by
    rw [sum_erase_eq_sub (mem_image_of_mem _ m), sum_image inj]
  have key := P.rk_of_smaller (s := s.image e) (w := fun i => (G i).width) (n := fun i => Rules.mass (x (u i))) (ψ := fun i j => ψ (u i) (u j))
    (φ := fun i => x (u i)) (fun t _ => P.roch t) ⟨⟨fun _ _ => nonneg _ _, fun _ _ => adj ..⟩, fun i j => m (u i) (u j), by simp +contextual [inv, fits],
      forall_mem_image.2 fun i k => by
        simp +contextual only [sum i k, inv, k, eG]
        linarith [room i k, (fits i k i k).le.1, μ_nonneg (nonneg i i)]⟩ (forall_mem_image.2 fun i k => ⟨by simpa [inv i k] using p i k, le_rfl⟩)
  convert key using 1
  · rw [prod_image inj, PointEnsembleRules.KernelInfimum, inf_image]
    congr 1
    · simp +contextual [eG]
    have K (i) (k : i ∈ s) {φ} (p : IsBoundedProfile φ) : P.K (e i) (G (e i)).width φ = (F i).K φ := by rw [eK, eG i k, Axis.K_eq _ p.profile]
    have D (i) (a : i ∈ s) (j) (b : j ∈ s) : P.Γ (e j) (G (e j)).width (P.K (e i) (G (e i)).width (ψ (u (e i)) (u (e j)))) = (F j).Γ ((F i).K (ψ i j)) := by
      rw [K i a (isBoundedProfile_of_nonneg (nonneg _ _)), eΓ _ _ ((F i).alg_K _), eG j b, inv i a, inv j b]
    congr 2
    · refine eq_of_forall_le_iff fun X => ?_
      simp only [P.le_D, states, Finset.le_inf_iff, forall_mem_image]
      refine forall₄_congr fun j b i a => ?_
      rw [D i a j b, inj.ne_iff a b]
      by_cases q : i = j <;> simp [q, self]
    · exact inf_congr rfl fun i k => by simp only [Function.comp, inv i k, K i k (p i k)]
  refine (DeterminantCycleExpansion.found_det _ inj fun i a j b => ?_).symm
  simp +contextual only [Zeros.ThetaDivisorTraces.mat, Trace.withDiag, inj.eq_iff a b, sum, inv, a, b, eG, self, map_zero, sub_zero]; rfl

end GaussianFoundations.Points.Construction.WeightedConfiguration
