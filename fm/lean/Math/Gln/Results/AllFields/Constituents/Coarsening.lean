import Gln.Results.AllFields.Constituents.InductionInStages

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace SectionsAndComplements.Close.Gs.ZelevinskyInduction
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl BlockInducedRepresentation admissible_IX_of_good exists_tensor_factorization_of_irreducible exists_separating_tensor_contractions subquotient_of_equivariant_family act_single)

section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G} {μ ν lam : Fin n → ℤ}
  {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] {π : Representation ℂ G V} {τ : Representation ℂ G X}

theorem constituent (L : IsLeviIdentification D DM j ν lam μ) (ha : Admis π) {R : Submodule ℂ V} (iR : Inv (π.comp j) R) (cR : cv π (D.U μ) ≤ R)
    (zR : ∀ f, (∀ g, π g f ∈ R) → f = 0) (hi : Irred τ) (s : SubQ π τ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ M W) (B : Submodule ℂ V) (hB : Inv (π.comp j) B)
      (q : B →ₗ[ℂ] W), Smooth σ ∧ Irred σ ∧ Function.Surjective q ∧ EqOn (sub (π.comp j) B hB) σ ⊤ q ∧
        (∀ y : B, y.1 ∈ R → q y = 0) ∧ SubQ (leviInducedRepresentation j (D.U μ) σ) τ := by
  obtain ⟨A, T, hA, hT, e⟩ := s
  obtain ⟨K, -, ⟨hK, RK, TK⟩, mx⟩ := zorn_le_nonempty₀
    {K : Submodule ℂ V | Inv (π.comp j) K ∧ R ≤ K ∧ ∀ f ∈ A, (∀ g, π g f ∈ K) → T f = 0} (fun c hc ch y hy => by
      have ms := fun z => Submodule.mem_sSup_of_directed (z := z) ⟨y, hy⟩ ch.directedOn
      refine ⟨sSup c, ⟨fun g x hx => ?_, (hc hy).2.1.trans (le_sSup hy), fun f hf h => ?_⟩, fun z => le_sSup⟩
      · obtain ⟨K, a, b⟩ := (ms _).1 hx
        exact (ms _).2 ⟨K, a, (hc a).1 g x b⟩
      obtain ⟨K, a, b⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion (f := fun K : Submodule ℂ V => (K : Set V)) ⟨y, hy⟩
        ch.directedOn (s := (orb_fin ha.1 D.K_cpt f).toFinset) (by
          rw [Set.Finite.coe_toFinset]
          rintro _ ⟨k, -, rfl⟩
          obtain ⟨K, a, b⟩ := (ms _).1 (h k)
          exact Set.mem_biUnion a b)
      rw [Set.Finite.coe_toFinset] at b
      refine (hc a).2.2 f hf fun g => ?_
      obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa μ (L.gt.all μ) g
      obtain ⟨l, u, hu, rfl⟩ := L.dec hp
      rw [pi_mul, pi_mul]
      refine (hc a).1 l _ ?_
      simpa using K.add_mem ((hc a).2.1 (cR (action_sub_mem_coinvariantsKer hu (π k f)))) (b ⟨k, hk, rfl⟩))
    R ⟨iR, le_rfl, fun f _ h => by rw [zR f h, map_zero]⟩
  have ad : Admis (L.jac π) := DM.adm_iff.2 ⟨L.jac_smooth ha.1, fun m _ => by
    have := fd_adm (D.jac_adm ha (L.gt.all μ)) ((D.levi μ (L.gt.all μ)).J_open m)
    refine Submodule.finiteDimensional_of_le (S₂ := fx (D.jac π μ) ((D.levi μ (L.gt.all μ)).J m)) fun x hx l hl => ?_
    obtain ⟨l, rfl⟩ := L.eM_surj l
    exact hx l (L.J.1 hl)⟩
  have ad : Admis (quo (π.comp j) K hK) := DM.admissible_of_subquotient ad ⟨⊤, (cv π (D.U μ)).liftQ K.mkQ (by simpa using cR.trans RK), inv_top,
    eq_top_iff.2 fun y _ => by obtain ⟨y, rfl⟩ := K.mkQ_surjective y; exact ⟨Submodule.Quotient.mk y, trivial, rfl⟩,
    fun l y _ => by obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y; rfl⟩
  have : Nontrivial (V ⧸ K) := Submodule.Quotient.nontrivial_iff.2 fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ hi.1 0
    obtain ⟨f, hf, rfl⟩ := hT.ge (Submodule.mem_top (x := y))
    exact hy (TK f hf fun g => z.ge trivial)
  obtain ⟨x, x0⟩ := exists_ne (0 : V ⧸ K)
  obtain ⟨y, -, y0, i⟩ := DM.exists_generatesIrreducible_of_admissible x0 (DM.admissible_of_subquotient ad (subquotient_subrepresentation _))
  set C := gen (quo (π.comp j) K hK) {y}
  have hB : Inv (π.comp j) (C.comap K.mkQ) := (eqOn_mkQ hK).comap (gen_inv _)
  have KB : K ≤ C.comap K.mkQ := fun z hz => by
    rw [Submodule.mem_comap, show K.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).2 hz]; exact zero_mem _
  let A' : Submodule ℂ V := A ⊓ ⨅ g, (C.comap K.mkQ).comap (π g)
  have mA : ∀ f, f ∈ A' ↔ f ∈ A ∧ ∀ g, π g f ∈ C.comap K.mkQ := fun f => by
    simp only [A', Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  have iA : Inv π A' := fun g f hf => (mA _).2 ⟨hA g f hf.1, fun h => by rw [← pi_mul]; exact ((mA _).1 hf).2 _⟩
  have on : A'.map T = ⊤ := (hi.2 _ (e.map iA inf_le_left)).resolve_left fun z => by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective y
    exact y0 ((Submodule.Quotient.mk_eq_zero _).2
      (mx ⟨hB, RK.trans KB, fun f hf h => z.le ⟨f, (mA f).2 ⟨hf, h⟩, rfl⟩⟩ KB (mem_gen' rfl)))
  have qm : IsLeviUnipotentMap (sub π A' iA) j (D.U μ) (sub _ C (gen_inv _)) (K.mkQ.restrict fun f hf => by simpa using ((mA f).1 hf).2 1) :=
    ⟨fun _ _ => rfl, fun u hu f => Subtype.ext ((Submodule.Quotient.eq _).2 (RK (cR (action_sub_mem_coinvariantsKer hu f.1))))⟩
  refine ⟨_, _, _, sub _ C (gen_inv _), _, hB, K.mkQ.restrict fun _ h => h, smooth_sub ad.1 _, i.irr y0, fun ⟨z, hz⟩ => ?_,
    fun _ _ _ => rfl, fun z hz => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (RK hz)),
    LocalHarmonicAnalysis.Jac.IsSubquotientOfQuotient.subquotient_of_ker_le (K := LinearMap.ker (T ∘ₗ A'.subtype)) ⟨⊤, T ∘ₗ A'.subtype, inv_top, by rw [Submodule.map_comp]; simpa using on,
      fun g f _ => e g f.1 f.2.1, fun _ _ h => h⟩ (equivariant_leviFrobeniusMap (smooth_sub ha.1 iA) qm) fun f hf => TK f.1 f.2.1 fun g =>
        (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val ((leviFrobeniusMap_eq_zero_iff _ qm).1 hf g))⟩
  obtain ⟨z, rfl⟩ := K.mkQ_surjective z
  exact ⟨⟨z, hz⟩, rfl⟩
end

variable {x : WeilDeligneTheory.Pt} {n : ℕ} {β : Blocks n} {m : Fin β.r → ℕ}
  {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} {σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)}
  (R : Ref e β' γ o f) (gσ : ∀ i j, (σ i j).Good)
include R gσ

theorem slot {V : Type} [AddCommGroup V] [Module ℂ V] {Y : Representation ℂ (∀ i, GLv (β.B i) x.v) V} (sY : Smooth Y)
    {q1 : V →ₗ[ℂ] ⨂[ℂ] k, (fl f σ k).Y} (h1 : ∀ l M y, γ.HasLeviComponent l (β.levi M) → q1 (Y M y) = act γ (fl f σ) 0 l (q1 y))
    {α : ∀ i, Rp (GLv (β.B i) x.v)} (gα : ∀ i, (α i).Good) {q : V →ₗ[ℂ] ⨂[ℂ] i, (α i).Y} (qs : Function.Surjective q)
    (hq : ∀ M y, q (Y M y) = act β α 0 M (q y)) (hk : ∀ y, (∀ M, q1 (Y M y) = 0) → q y = 0) (i) :
    AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (α i)) := by
  classical
  obtain ⟨N, hN⟩ := R.nest σ
  refine (sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).2 ?_
  let j : GLv (Fin (m i)) x.v →* ∀ i, GLv (β.B i) x.v := (MonoidHom.mulSingle _ i).comp (rx (e i).toEquiv)
  let X : Representation ℂ _ V := ((⟨V, Y.comp j⟩ : Rp _).tw (-β.rho i)).π
  have eX : ∀ h y, X h y = (‖h.val.det‖ : ℂ) ^ (-β.rho i) • Y (Pi.mulSingle i (rx (e i).toEquiv h)) y := fun _ _ => rfl
  have sX : Smooth X := smooth_iff.2 fun y => by
    filter_upwards [smooth_iff.1 (smooth_comp sY j ((continuous_mulSingle
      (A := fun i => GLv (β.B i) x.v) i).comp (continuous_reindexGL₇ _))) y, integralGLSubgroup_open.mem_nhds (one_mem _)] with h a b
    rw [eX, norm_det_integralGLSubgroup b]; simp only [Complex.ofReal_one, Complex.one_cpow, one_smul]; exact a
  obtain ⟨p, p0, hp⟩ := exists_separating_tensor_contractions (fun i => ⨂[ℂ] j, (σ i j).Y) i
  obtain ⟨c, c0, hc⟩ := contr gα i
  let r := fun (a : _ × ∀ i, GLv (β.B i) x.v) => p a.1 ∘ₗ N.symm.toLinearMap ∘ₗ q1 ∘ₗ Y (Function.update a.2 i 1)
  have cm : ∀ (l : ∀ i, GLv (β.B i) x.v) g, Function.update l i 1 * Pi.mulSingle i g = Pi.mulSingle i g * Function.update l i 1 :=
    fun l g => funext fun j => by by_cases e : j = i; (subst e; simp); simp [e]
  have hr : ∀ a L h y, (β' i).HasLeviComponent L h → r a (X h y) = act (β' i) (σ i) 0 L (r a y) := fun a L h y hL => by
    let L' : ∀ i j, GLv ((β' i).B j) x.v := Pi.mulSingle i L
    have hL' : ∀ k, (β' k).HasLeviComponent (L' k) (rx (e k).toEquiv.symm ((Pi.mulSingle i (rx (e i).toEquiv h) : ∀ i, GLv (β.B i) x.v) k)) :=
      fun k => by
        by_cases c : k = i
        · subst c; simp only [L', Pi.mulSingle_eq_same]; exact (rx_rx_symm (e k).toEquiv.symm h).symm ▸ hL
        · simp only [L', Pi.mulSingle_eq_of_ne c, map_one]; exact Blocks.HasLeviComponent.one
    obtain ⟨l, hl⟩ := R.inQ (β.hasLeviComponent_levi _) hL'
    simp only [r, eX, LinearMap.comp_apply, map_smul]
    rw [← pi_mul, cm, pi_mul, h1 l _ _ hl, ← N.apply_symm_apply (q1 _), ← hN _ l _ L' hl (β.hasLeviComponent_levi _) hL']
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hp _ _ fun k c => LinearMap.ext fun y => by simpa [L', c] using act_one _ _ _ y]
    simp [L', det_reindexGL₂, smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _)]
  let T := fun a => (LinearMap.pi fun g => r a ∘ₗ X g).codRestrict (ParabolicInducedSpace (β' i) (σ i) 0) fun y =>
    mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 sX y).mono fun j hj => funext fun g => by simp [rt, hj]),
      fun l p g e => by simp [hr a l p _ e]⟩
  refine subquotient_of_equivariant_family LocalHarmonicAnalysis.GelfandKazhdan.small_GL sX (admissible_IX_of_good (gσ i)) (good_reidx _ (gα i)).2 T
    (fun a g y _ => Subtype.ext (funext fun h => by simp [T, rt])) (P := c ∘ₗ q) (fun h y _ => ?_)
    (fun z => c0 (LinearMap.ext fun y => by obtain ⟨y, rfl⟩ := qs y; exact LinearMap.congr_fun z y)) fun y hy => ?_
  · rw [LinearMap.comp_apply, eX, map_smul, hq, act_single, smul_smul, det_reindexGL₂,
      ← Complex.cpow_add _ _ (norm_det_ne_zero _), neg_add_cancel, Complex.cpow_zero, one_smul]
    exact hc _ _ trivial
  · rw [LinearMap.comp_apply, hk y fun l => N.symm.map_eq_zero_iff.1 (p0 _ fun a => ?_), map_zero]
    have := congrFun (congrArg Subtype.val (hy (a, l))) (rx (e i).toEquiv.symm (l i))
    simp only [T, LinearMap.codRestrict_apply, LinearMap.pi_apply, LinearMap.comp_apply, r, eX, map_smul, rx_rx_symm] at this
    rw [← pi_mul, show Function.update l i 1 * Pi.mulSingle i (l i) = l from funext fun j => by
      by_cases e : j = i; (subst e; simp); simp [e]] at this
    exact (smul_eq_zero.1 this).resolve_left fun z => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 z).1

omit R gσ in
theorem fac_act {W : Type} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (∀ i, GLv (β.B i) x.v) W} (hs : Smooth τ) (hi : Irred τ) :
    ∃ α : ∀ i, Rp (GLv (β.B i) x.v), (∀ i, (α i).Good) ∧ ∃ M : (⨂[ℂ] i, (α i).Y) ≃ₗ[ℂ] W, ∀ l y, M (act β α 0 l y) = τ l (M y) := by
  obtain ⟨α, gα, M, hM⟩ := exists_tensor_factorization_of_irreducible hs hi
  refine ⟨fun i => (α i).tw (-β.rho i), fun i => good_tw (gα i) _, M, fun l y => ?_⟩
  have a : act β (fun i => (α i).tw (-β.rho i)) 0 l = tensorBlockRep α l := by
    rw [act_eq, tensorBlockRep_apply]; congr 1; funext i
    show (‖(l i).val.det‖ : ℂ) ^ _ • ((‖(l i).val.det‖ : ℂ) ^ _ • (α i).π (l i)) = _
    rw [smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
  exact (congrArg M (LinearMap.congr_fun a y)).trans (hM l y)

theorem coarsen_subQ {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (h : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace γ (fl f σ) 0) ρ) :
    ∃ α : ∀ i, Rp (GLv (β.B i) x.v), (∀ i, (α i).Good) ∧ AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β α 0) ρ ∧
      ∀ i, AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (α i)) := by
  let K : Submodule ℂ (ParabolicInducedSpace γ (fl f σ) 0) := ⨅ l, LinearMap.ker (LinearMap.proj (β.levi l) ∘ₗ Submodule.subtype _)
  have mK : ∀ φ, φ ∈ K ↔ ∀ l, φ.1 (β.levi l) = 0 := by simp [K]
  obtain ⟨W, _, _, τ, B, hB, q, a, b, qs, eq, qK, s⟩ := constituent (lv β) (admissible_IX_of_good (π := fl f σ) fun k => good_reidx _ (gσ _ _)) (R := K)
    (fun l φ hφ => (mK _).2 fun l' => (congrArg φ.1 (map_mul _ _ _).symm).trans ((mK _).1 hφ (l' * l)))
    (coinvariantsKer_le₂ fun u hu φ => (mK _).2 fun l => by
      have hu := (glD x.v _).conj_mem_unipotentRadical₂ _ _ ((glD x.v _).L_le _ ((lv β).mem l)) u hu
      have : γ.HasLeviComponent (fun _ => 1) (β.levi l * u * (β.levi l)⁻¹) := Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 fun a b l =>
        mem_unipotentRadicalGL.1 hu a b (by
          simp only [mu, neg_le_neg_iff, Nat.cast_le, Fin.val_fin_le] at l ⊢
          exact not_lt.1 fun k => l.not_gt ((R.h2 _ _).2 (.inl (by rwa [R.o1, R.o1])))))
      have := ((mem_I.1 φ.2).2 _ _ (β.levi l) this).trans (act_one _ _ _ _)
      rw [inv_mul_cancel_right] at this
      exact sub_eq_zero.2 this)
    (fun φ hφ => Subtype.ext (funext fun g => (congrArg φ.1 (by simp)).trans ((mK _).1 (hφ g) 1)))
    g.2 ((sq_iff _).1 h)
  obtain ⟨α, g', M, hM⟩ := fac_act a b
  refine ⟨_, g', ind_mono (smooth_ten g') ⟨⊤, M.toLinearMap, inv_top,
    eq_top_iff.2 fun y _ => ⟨M.symm y, trivial, M.apply_symm_apply y⟩, fun l y _ => ?_⟩ s,
    slot R gσ (smooth_sub (smooth_comp smooth_induced_rep _ (lv β).cont) hB) (q1 := LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ B.subtype)
      (fun l M y hl => (congrArg y.1.1 ((one_mul _).trans (mul_one _).symm)).trans ((mem_I.1 y.1.2).2 l _ 1 hl)) g'
      (q := M.symm.toLinearMap ∘ₗ q) (M.symm.surjective.comp qs) (fun l y => M.injective ?_) fun y hy => ?_⟩
  · exact (congrArg M (nT_eq_act_zero α l y)).trans (hM l y)
  · exact (M.apply_symm_apply _).trans ((eq l y trivial).trans ((hM _ _).trans (congrArg _ (M.apply_symm_apply _))).symm)
  · exact (congrArg M.symm (qK y ((mK _).2 fun l => (congrArg y.1.1 (one_mul _).symm).trans (hy l)))).trans (map_zero _)

end SectionsAndComplements.Close.Gs.ZelevinskyInduction
