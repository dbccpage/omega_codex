import Gln.GaussianModel.Varieties.Product.ThickDiagonalApproximation
import Gln.GaussianModel.Varieties.CycleClasses.Truncation
import Gln.GaussianModel.Varieties.CycleClasses.Ring
import Gln.GaussianModel.Varieties.CycleClasses.Gauge

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology ClassSpace GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Jets GaussianVarieties.Class

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {M : X.Rep R}

theorem exists_scaled (p : e.Positive M) {r : ℝ} (r0 : 0 < r) : ∃ E : X.Rep R, Spaced E ∧ e.Positive E ∧ (∀ v, E.Good (e.unit v)) ∧ E.cl = r • M.cl := by
  obtain ⟨x, -, h⟩ := exists_idempotent R (r := r / ⌈r⌉₊) (by positivity) (div_le_one_of_le₀ (Nat.le_ceil r) (by positivity))
  let V := Fin ⌈r⌉₊ → R ∙ x
  have : Module.Projective R V := .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R))
  have c : (point Qbar).Coherent (point Qbar).O := .of_finite
  have s := Rep.isSheaf_times (R := R) V c
  have ⟨_, _, _, t⟩ := s
  have pol := e.polarises (u := 1) fun _ => one_pos
  let N := (Pairing.sites Qbar R).box M ((point Qbar).O.times R V)
  have sh : N.IsSheaf := isSheaf_box _ p.isSheaf s
  have reg (v) : N.RegularFrom ((X.fst _).deg (e.unit 1)) ((X.fst _).deg (e.unit v)) :=
    Pairing.regularFrom_box _ pol (generated_unit X 1) (polarises_point _ _) .zero (p.regularFrom (generated_unit X 1) (generated_unit X v)) t
  have f (v) := ((reg v).push _ pol (generated_unit X _)).1
  have : Spaced (N.H 0) := ⟨sh.space 0⟩
  refine ⟨(N.H 0).push (X.fst _), inferInstance, fun v => .of_good (f v).good inferInstance inferInstance, (f · |>.good), ?_⟩
  rw [← push_cl _ sh pol (reg 0), ← box_cl _ p.isSheaf s, push_fst_box, cl_times c, ord_O, map_smul, chi_one_point]
  simp [V, realDim_span_singleton, h, mul_div_cancel₀, r0]

theorem ord_sub (J : Ideal X.A) [X.Homog J] : ord R (X.O.sub J) = 1 - ord R (X.O.quot J) :=
  eq_sub_of_add_eq (((isAdditive_ord (X := X) (R := R)).exact (X.O.incl J) (⟨J.mkQ, fun m => ⟨_, m, rfl⟩⟩ : X.O ⟶ X.O.quot J) ⟨.of_finite, Set.subset_univ _⟩ J.injective_subtype (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective).symm.trans ord_O)

def RegularNearSolution (u : S.ι → ℕ) (c a : ℕ) (E : X.Rep R) (t : Option S.Spot → R) : Prop :=
  Spaced E ∧ e.GoodFrom E.toMod (a • e.unit u) ∧ ∃ ρ ≥ 0, ρ * S.vol (u ·) ≤ 1 ∧ Solves u (e.unit ((c + a) • u)) ρ E t

variable (X R) in
theorem eventually_isBundle_prod (c : ℕ) : ∀ᶠ a : ℕ in atTop, ∃ C > 0, ∀ u, (∀ i, 0 < u i) → ∀ N > 0, ∀ (B : (X.prod X).Mod) [Module.Finite (X.prod X).A B],
    IsBundle ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim u u)) c (N / S.vol (u ·)) B → ∀ (M : X.Rep R) D, e.Positive M → M.dimH 0 ((S.width + 1) • e.unit u) < D → ∃ E t, RegularNearSolution u c a E t ∧
      (C * N * D) • E.cl = CorrespondenceSpace.app (twist (X := X.prod X) (a • e.unit u, 0) (ord R ((X.prod X).O.sub (e.thick u)))) (CorrespondenceSpace.app (ord R B) (twist (a • e.unit u) M.cl)) := by
  obtain ⟨a₀, th⟩ := (eventually_thick X).exists
  filter_upwards [eventually_ge_atTop (a₀ + 2 * c * (3 + (X.prod (X.prod X)).width))] with a la
  obtain ⟨A, A0, hA⟩ := exists_dimH_le (X := X) (R := R) (c + a)
  obtain ⟨G, G0, hG⟩ := e.exists_finrank_le fun _ => (c + a : ℕ)
  refine ⟨(G + 1) * A * ((S.prod S).width + 1 + 1) ^ 3, by positivity, fun u pos N N0 B _ b M D p l => ?_⟩
  have v0 : 0 < S.vol (u ·) := S.vol_pos fun i => Nat.cast_pos.2 (pos i)
  have D0 := (M.dimH_nonneg ..).trans_lt l
  obtain ⟨L, split, ⟨⟨v, pres⟩, -⟩, card⟩ := b.exists_complex_frames_card_le (by positivity) 1
  obtain ⟨M', _, p', good, cl⟩ := exists_scaled p (r := ((G + 1) * A * ((S.prod S).width + 1 + 1) ^ 3 * N * D)⁻¹) (by positivity)
  have dimM : Class.dim M' (e.unit ((c + a) • u)) ≤ ((G + 1) * A * ((S.prod S).width + 1 + 1) ^ 3 * N * D)⁻¹ * (A * D) := by
    rw [show Class.dim M' _ = M'.dimH 0 _ from realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part (good _))), ← (p' _).chi, ← chi_twist_cl p'.isSheaf, cl, map_smul, map_smul,
      chi_twist_cl p.isSheaf, (p _).chi, smul_eq_mul]
    grw [hA u M _ p (generated_cast .zero (by rw [unit_nsmul, sub_self])), l]
  have small : (G + 1) * (Fintype.card (L.V 1) * Class.dim M' (e.unit ((c + a) • u)) * S.vol (u ·)) ≤ 1 := by
    grw [dimM, card 1]; apply le_of_eq; simp only [Fintype.card_fin]; push_cast; field_simp
  have ρ0 := mul_nonneg (Nat.cast_nonneg (Fintype.card (L.V 1))) (dim_nonneg M' (e.unit ((c + a) • u)))
  have tw : (c + 2 * c * ((1 : ℕ) - (1 : ℕ)) : ℤ) • e.unit u + a • e.unit u = e.unit ((c + a) • u) := by rw [unit_nsmul]; module
  have H := exists_sheaf p'.isSheaf pos split (B := B) (v := v) ⟨pres.1, pres.2, pres.3, pres.4⟩ (bundle_of b) (a := a • e.unit u)
  simp only [show ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim u u)).deg = (e.unit u, e.unit u) from rfl, tw] at H
  obtain ⟨E, t, sp, sol, g, k⟩ := H (fun w q l => by
    obtain ⟨n, h⟩ := Int.eq_ofNat_of_zero_le (a := c + 2 * c * ((1 : ℕ) - q) + a - a₀) (by zify at l la; nlinarith)
    rw [show (c + 2 * c * ((1 : ℕ) - q) : ℤ) • e.unit u + a • e.unit u = a₀ • e.unit u + e.unit (n • u) by rw [unit_nsmul]; linear_combination (norm := module) h • e.unit u]
    exact ⟨by rw [← unit_nsmul, ← unit_add]; exact good _, by
      convert (th ⟨u, u, pos, le_rfl⟩ (n • u) ((a - a₀) • u + w)).1 using 2
      rw [unit_add, unit_nsmul, ← add_assoc, ← add_smul, Nat.add_sub_cancel' (by omega)]⟩) (by
    erw [tw]
    grw [show (Module.finrank Qbar (X.deg (e.unit ((c + a) • u))) : ℝ) ≤ _ from hG u _ pos (by simp)]; nlinarith [mul_nonneg ρ0 v0.le])
  exact ⟨E, t, ⟨sp, g, _, ρ0, by nlinarith [mul_nonneg ρ0 v0.le], sol⟩, by rw [k, cl, map_smul, map_smul, map_smul, smul_inv_smul₀ (by positivity)]⟩

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

theorem boundedCl_of_honest {c a} {E : ℕ → X.Rep R} {t : ℕ → _} (h : ∀ i, RegularNearSolution (S.units (γ.n i)) c a (E i) (t i)) : γ.BoundedCl fun i => (E i).cl := by
  obtain ⟨C, C0, k⟩ := exists_norm_cl_le R X a
  obtain ⟨D, -, l⟩ := S.exists_finrank_le fun _ => S.width + 1 + a
  refine ⟨C * D, .of_forall fun i => ?_⟩
  obtain ⟨_, g, ρ, -, -, V, j, r, s⟩ := h i
  grw [k _ _ fun v => .of_good (Mod.good_twist.2 (by rw [add_comm, natCast_zsmul]; exact g v)) inferInstance inferInstance, mul_assoc]
  gcongr
  rw [← show Class.dim (E i) _ = (E i).dimH 0 _ from realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part (by convert g ((S.width + 1) • S.units (γ.n i)) using 1; rw [unit_nsmul]; module))),
    Embedded.unit, ← map_zsmul, r.dim]
  grw [realModuleDim_mono (s ∅ _).1, Problem.rdim_sol_le_card_mul, l _ _ (S.units_pos (γ.pos i)) (by simp [-Blocks.cast_units])]
  simp [Blocks.volAt]

variable (X) in
theorem span_sheaves : ∃ c, ∀ᶠ a in atTop, Submodule.span ℝ (insert 1 {x | ∃ (E : (S.ι → ℕ) → X.Rep R) (t : _ → _),
    (∀ i, RegularNearSolution (S.units (γ.n i)) c a (E (S.units (γ.n i))) (t (S.units (γ.n i)))) ∧ γ.LimCl (fun i => (E (S.units (γ.n i))).cl) x}) = ⊤ := by
  let s := γ.stages S
  obtain ⟨c, C, C0, H⟩ := Class.exists_diagonal R X s
  choose r V B B' r0 nil fV fB fB' bV bB bB' diag using H
  obtain ⟨w, ⟨W, W0, hw⟩, iw⟩ := exists_inverse (bundle_mem (R := R) (s := s) (m := 1) C0 r0 bV fun i => generated_cast .zero (by rw [one_smul]; exact (sub_self _).symm)) nil
  obtain ⟨c', C', H⟩ := exists_class_thick X R
  let z (i) : Size S := ⟨_, _, s.pos i, le_rfl⟩
  have z0 (i) : (0 : ℝ) < (z i).rank := Nat.cast_pos.2 (Finset.prod_pos fun _ _ => Nat.choose_pos le_add_self)
  choose J rJ bJ hJ using (H <| z ·)
  have := fun i => (rJ i).finite
  obtain ⟨w', ⟨W', W0', hw'⟩, iw'⟩ := exists_inverse (bundle_mem (R := R) (s := s) (m := 1) (lt_max_of_lt_right one_pos : 0 < max C' 1) z0 (fun i => (bJ i).mono le_rfl (by gcongr; simp))
    fun i => generated_cast .zero (by rw [one_smul]; exact (sub_self _).symm)) fun i => by
      have := (Weil.isNilpotent_ord_sub R (rJ i)).smul ((z i).rank : ℝ)⁻¹
      rwa [smul_sub, ← nsmul_one (A := ClassSpace X R), ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (z0 i).ne'] at this
  refine ⟨c, (eventually_isBundle_prod R X c).mono fun a ⟨A, A0, H⟩ => Submodule.eq_top_iff'.2 fun x => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ kill => ?_⟩
  replace kill := fun x m => (Submodule.mem_dualAnnihilator _).1 kill x (Submodule.subset_span m)
  let f (u) : ClassSpace X R →ₗ[ℝ] ℝ := ℓ ∘ₗ (Λ.exists_frame R X u).choose.toLinearMap
  let Ω (i) := CorrespondenceSpace.app (twist (X := X.prod X) (a • e.unit (s.u i), 0) (ord R ((X.prod X).O.sub (e.thick (s.u i)))))
  have hΩ (i y) : Ω i y = chi (twist (a • e.unit (s.u i)) y) • 1 - ord R (J i) * twist (a • e.unit (s.u i)) y := by
    rw [← CorrespondenceSpace.app_mult, ← hJ, ← push_snd_pull_fst, CorrespondenceSpace.app_def, CorrespondenceSpace.app_def, ← map_sub, ← one_sub_mul, ← ord_sub, pull_twist, twist_mul, mul_comm, ← twist_mul, mul_comm]; rfl
  let y (i) := twist ((-a : ℤ) • e.unit (s.u i)) (w i * twist ((-a : ℤ) • e.unit (s.u i)) (w' i * x.lift i))
  obtain ⟨Y, hy⟩ : γ.BoundedCl y := by
    obtain ⟨T, T0, h⟩ := exists_norm_twist_le R X 1 (-a)
    replace h (u) := h u _ (generated_unit X u) (generated_cast .zero (by simp))
    obtain ⟨Y, k⟩ := x.lim.bounded
    exact ⟨T * (W * (T * (W' * Y))), k.mono fun i (k : e.norm R (s.u i) _ ≤ _) => show e.norm R (s.u i) (twist _ _) ≤ _ by grw [h, hw, h, hw', k]; simp only [mul_assoc, le_rfl]⟩
  suffices ∀ ε > 0, |jetRank S 1 * ℓ x| ≤ ε * (2 * A * C * Y) from (mul_eq_zero_iff_left (jetRank_pos S).ne').1 <| abs_nonpos_iff.1 <|
    ge_of_tendsto (((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall this)
  intro ε ε0
  replace H (i) := H _ (s.pos i) _ (mul_pos C0 (r0 i))
  simp only [mul_div_assoc] at H
  have small : ∀ᶠ i in γ.filter, ∀ E t, RegularNearSolution (s.u i) c a E t → |f (s.u i) E.cl| ≤ ε := by
    have this (u) : ∃ E t, ∀ E' t', RegularNearSolution u c a E' t' → RegularNearSolution u c a E t ∧ (|f u E.cl| ≤ ε → |f u E'.cl| ≤ ε) := by
      by_cases! h : ∃ E t, RegularNearSolution u c a E t ∧ ε < |f u E.cl|
      · exact h.imp fun _ => .imp fun _ h _ _ _ => ⟨h.1, fun l => absurd l h.2.not_ge⟩
      by_cases! k : ∃ (E : X.Rep R) (t : _), RegularNearSolution u c a E t
      exacts [k.imp fun _ => .imp fun _ k _ _ l => ⟨k, fun _ => h _ _ l⟩, ⟨X.O.times R R, 0, fun _ _ l => (k _ _ l).elim⟩]
    choose E t h using this
    have hon (i) : RegularNearSolution (s.u i) c a (E (s.u i)) (t (s.u i)) :=
      have ⟨_, p⟩ := (eventually_positive (Rep.isSheaf_times (R := R) (M := X.O) R .of_finite)).exists
      have ⟨_, _, k, _⟩ := H i _ (bB i) _ _ p (lt_add_one _); (h _ _ _ k).1
    have lim := (boundedCl_of_honest γ hon).lim
    filter_upwards [((ℓ.continuous_of_finiteDimensional.tendsto' _ _ (kill _ (.inr ⟨E, t, hon, lim⟩))).comp lim).abs.eventually_le_const (abs_zero.trans_lt ε0)] with i l _ _ k
    exact (h _ _ _ k).2 l
  have b : γ.BoundedCl fun i => w' i * x.lift i := have ⟨Y, k⟩ := x.lim.bounded; ⟨W' * Y, k.mono fun i k => (hw' i _).trans (by grw [mul_assoc, ← k])⟩
  have T := ((((tendsto_rank S ⟨one_pos, le_rfl⟩).comp γ.tendsto).mul_const (ℓ x)).sub
    (b.lim.chi.mul ((ℓ.continuous_of_finiteDimensional.tendsto' _ _ (kill _ (.inl rfl))).comp (Germs.LimCl.one (X := X) (γ := γ))))).abs
  rw [mul_zero, sub_zero] at T
  refine le_of_tendsto T ((small.and hy).mono fun i ⟨small, hy⟩ => ?_)
  have := r0 i
  have bound (B : (X.prod X).Mod) [Module.Finite (X.prod X).A B] (b : IsBundle (s.axes₂ X i) c (C * (r i / s.vol i)) B) :
      |f (s.u i) (Ω i (CorrespondenceSpace.app (ord R B) (twist (a • e.unit (s.u i)) (y i))))| ≤ ε * (A * (C * r i)) * (Y * S.volAt (γ.n i)) := by
    grw [← hy]
    refine le_norm (normSeminorm ℝ ℝ) (f (s.u i) ∘ₗ (Ω i ∘L CorrespondenceSpace.app (ord R B) ∘L twist _).toLinearMap) (by positivity) (fun M p => ?_) _
    refine ge_of_tendsto (((continuous_const_mul _).tendsto _).mono_left (nhdsWithin_le_nhds (s := .Ioi (M.dimH 0 ((S.width + 1) • e.unit (S.units (γ.n i)))))))
      (eventually_nhdsWithin_of_forall fun D l => ?_)
    obtain ⟨E, t, h, k⟩ := H i B b M D p l
    have := (M.dimH_nonneg ..).trans_lt l
    refine (congrArg (|f (s.u i) ·|) k).ge.trans ?_
    grw [map_smul, smul_eq_mul, abs_mul, small E t h, abs_of_pos (by positivity), mul_comm, ← mul_assoc]
  have key := (abs_sub _ _).trans (add_le_add (bound _ (bB i)) (bound _ (bB' i)))
  have inv {w V : ClassSpace X R} {r : ℝ} (p : 0 < r) (h : w * r⁻¹ • V = 1) (x) : V * (w * x) = r • x := by
    rw [mul_smul_comm, inv_smul_eq_iff₀ p.ne'] at h; rw [← mul_assoc, mul_comm V, h, smul_one_mul]
  have back (x : ClassSpace X R) : twist (a • e.unit (s.u i)) (twist ((-a : ℤ) • e.unit (s.u i)) x) = x := by simp
  rw [← map_sub, ← map_sub, ← sub_apply, ← map_sub, ← diag, CorrespondenceSpace.app_mult, back, inv (r0 i) (congrFun iw i), map_smul, hΩ, back, inv (z0 i) (congrFun iw' i)] at key
  simp only [map_smul, map_sub, smul_eq_mul, show f (s.u i) (x.lift i) = ℓ x from congrArg ℓ (LinearEquiv.apply_symm_apply ..), abs_mul, abs_of_pos this] at key
  simp only [Function.comp_apply, one_mul, Nat.ceil_natCast, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos (γ.volAt_pos S i), div_le_iff₀ (γ.volAt_pos S i)]
  exact (abs_sub_comm ..).trans_le (le_of_mul_le_mul_left (key.trans_eq (by ring)) this)

end GaussianVarieties.Product
