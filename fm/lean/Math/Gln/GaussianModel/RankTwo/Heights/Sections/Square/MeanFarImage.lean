import Gln.GaussianModel.RankTwo.Heights.Sections.Square.WidthOneTestElements
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests
import Gln.GaussianModel.RankTwo.Square.Tilings
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {ε η θ τ c : ℝ} {ξ : Posn} {X D : L.Sub Unit} {Z : Posn → L.Sub Unit} [Q.Crossings]

theorem far_image (w : F.width = 1) (p : 0 < θ) (e : 0 < ε) : ∀ᶠ y in thinStripFilter, ∀ (ξ : Posn) (X : L.Sub Unit),
    y.2 / θ * exc X (F.K (strip ξ y.1 θ)) - Q.taylor (θ * exp ξ.1) ξ (fun _ => X) (probe F y) ≤ area y * ε := by
  obtain ⟨η, e', small⟩ := exists_small (fun η => 4 * η) (min ε 1) (by simpa)
  rw [lt_min_iff] at small
  have s : ∀ᶠ y in thinStripFilter, ∀ χ, Profile χ → mass χ + 2 * (y.1 * θ) ≤ F.width → F.Scales η χ y.1 θ y.2 ⌈θ / (η * y.2)⌉₊ :=
    F.eventually_scales e' (by linarith) p
  filter_upwards [s, fine w e, eventually_testElements_lt (fun y => 2 * (y.1 * θ)) 1] with y s f short ξ X
  specialize s 0 .zero (by simpa [w] using short.le)
  have := f.thick; have a := f.pos
  have lim := (IsFn.const (P := ⊤) (X := X) SubField.top_apply).tendsto_huge (.K_strip (P := ⊤) F y.1 f.thick.le) (mul_pos p (exp_pos ξ.1)) ξ
  have h := ge_of_tendsto (b := F.jets (strip ξ y.1 θ) X ⊥) (((lim.const_mul (area y)⁻¹).add_const (4 * η)).add
    (F.tendsto_layerLoss (χ := 0) (ψ := strip ξ y.1 θ) (N := ⌈θ / (η * y.2)⌉₊) (U := X) (τ := y.2 * exp ξ.1 / 2) le_top SubField.top_apply (by positivity)))
    (Q.eventually_unit.mono fun x u => by
      have m : min ξ.1 (ξ.1 + log x.1) = ξ.1 := by simp [(log_prime_pos _).le]
      simpa [m, w, area] using s.far_image (U := X) (t := ξ + x.1.frob) (ξ := ξ) (n := 1) (τ := y.2 * exp ξ.1 / 2) u (by simp) one_ne_zero (by erw [m]; linarith) (by simp))
  grw [small.1, Factor.jets, mass_strip f.long.le, w, bot_sup_eq, pow_unit] at h
  have := f.long
  unfold area at *; field_simp at h ⊢; linarith

theorem far_spectator (f : Fine G η x) (z : Q.IsFn ⊤ Z) (o : ∀ t, On G.sitesᶜ (Z t)) (d : On G.sitesᶜ D) (p : 0 < θ) (n : 0 ≤ c)
    (h : ∀ X, c * exc X D - Q.taylor θ ξ (fun _ => X) Z ≤ ε) (s X) :
    c * exc X (D ⊔ probe G x s) - Q.taylor θ ξ (fun _ => X) (Z · ⊔ probe G x s) ≤ area x * ε := by
  have k (X : L.Sub Unit) : Q.IsFn ⊤ fun _ => X := .const SubField.top_apply
  have meet := G.K_inf_T_eq_bot (f.profile s) le_rfl (by simp [f.mass_eq, f.width, f.small])
  have join := G.T_sup_K (f.profile s) le_rfl
  have oK := G.on_K (strip s x.1 x.2); have oR := G.on_T (mass (strip s x.1 x.2)); have r := f.rk_eq s
  unfold probe at *
  generalize G.K _ = K at *; generalize G.T _ = R at *
  let P X := c * exc X D - Q.taylor θ ξ (fun _ => X) Z
  have first : Q.taylor θ ξ (fun _ => (K ⊔ X) ⊓ R) Z ≤ Q.taylor θ ξ (fun _ => X) (Z · ⊔ K) := by
    refine le_trans ?_ (by simpa [Q.taylor_of_le (A := fun _ => K) (B := (Z · ⊔ K))] using (z.sup (k K)).taylor_sup_le (ξ := ξ) p K X :
      Q.taylor θ ξ (fun _ => K ⊔ X) (Z · ⊔ K) + (1 - grk Z) * 0 ≤ _)
    refine le_of_tendsto_of_tendsto' ((k _).tendsto_huge z p ξ) (((k _).tendsto_huge (z.sup (k K)) p ξ).add
      (((z.tendsto_rk_huge ξ).const_sub 1).mul (Q.tendsto_loss (X := K) (Y := R) SubField.top_apply SubField.top_apply p))) fun x => ?_
    specialize o (ξ + x.1.frob); generalize Z _ = Y at o
    have a := inf_sup_pow (On.indep_compl oK o) (On.indep_compl oR o); have b := excess_sup_pow₂ (On.indep_compl oK o) (On.indep_compl oR o)
    have c := Q.reductionRankModulo_sup_pow x θ (X := K) (Y := R) (by simpa) (by simpa) o
    simp only [pow_unit, meet, bot_sup_eq] at a b c
    have := Q.reductionRankModulo_inf_le x θ ((K ⊔ X) ⊓ R) (K ⊔ Y) (R ⊔ Y)
    rw [← a, loss, b, c, Q.reductionRankModulo_of_le (Y := R ⊔ Y) _ _ (by order), sup_comm K Y] at this
    unfold loss; linarith [Q.reductionRankModulo_mono x θ (inf_le_left : (K ⊔ X) ⊓ R ≤ _) (le_refl (Y ⊔ K))]
  have step Y : (1 - area x) * P Y ≤ iSup P - (c * exc X (D ⊔ K) - Q.taylor θ ξ (fun _ => X) (Z · ⊔ K)) := by
    obtain ⟨Y', off, e⟩ : ∃ Y', On G.sitesᶜ Y' ∧ P Y' = P Y := by
      obtain ⟨S, cS, on⟩ := z.sites; obtain ⟨T, cT, on'⟩ := exists_on D
      obtain ⟨g, V, fix, -, -, dis, y⟩ := Maass.exists_perm_fresh ((cS.union cT).mono (inter_subset_left (t := G.sitesᶜ))) G.countable Y
      refine ⟨perm g Y, On.mono y (union_subset inter_subset_right dis.subset_compl_left), ?_⟩
      simp only [P]; rw [← Q.taylor_perm g (fun _ => Y), ← (perm g).excess_hom_eq Y, On.fixed (On.inter (On.mono on' subset_union_right) d) fix]
      simp only [fun t => On.fixed (On.inter (On.mono (on t) subset_union_left) (o t)) fix]
    grw [← e, ← le_ciSup ⟨ε, forall_mem_range.2 h⟩ ((K ⊔ X) ⊓ R ⊔ Y' ⊓ K)]
    have a := (k Y').taylor_inf_pow (ξ := ξ) z p (k K) (fun _ => off) o fun _ => oK
    have b := (k (Y' ⊓ K)).taylor_mono (ξ := ξ) z p (k _) (z.inf (k K)) (fun _ => le_rfl) fun _ => inf_le_left
    have i := excess_inf_pow₃ (On.indep_compl oK off).symm (On.indep_compl oK d).symm
    simp only [pow_unit, tendsto_nhds_unique (k K).tendsto_rk tendsto_const_nhds, r] at a i
    have j : exc X (D ⊔ K) + exc (Y' ⊓ K) (D ⊓ K) ≤ exc ((K ⊔ X) ⊓ R ⊔ Y' ⊓ K) D := by
      have := RankLattice.isModular (α := L.Sub Unit)
      have e : (K ⊔ X) ⊓ R ⊔ (D ⊔ K) = X ⊔ (D ⊔ K) := by
        rw [sup_left_comm, inf_sup_assoc_of_le _ le_sup_left, join, inf_top_eq]; ac_rfl
      have m := excess_mono₃ (le_refl ((K ⊔ X) ⊓ R)) (show Y' ⊓ K ⊔ D ≤ D ⊔ K by order)
      rw [excess_eq_rank_sub_rank_inf₂ (Y' ⊓ K), ← inf_inf_distrib_right, inf_right_comm, ← excess_eq_rank_sub_rank_inf₂]
      simp only [exc, e, sup_assoc] at m ⊢; linarith
    simp only [P]; linear_combination first + a + b + c * (j - i) + z.taylor_sup_le (ξ := ξ) p ((K ⊔ X) ⊓ R) (Y' ⊓ K)
  have := (Real.mul_iSup_of_nonneg (sub_nonneg.2 f.small) P).trans_le (ciSup_le step); have _ := f.pos
  linear_combination this + area x * ciSup_le (f := P) h

def classStrip (a : Posn) (θ : ℝ) : Posn → ℝ := (Heights.classBox a).indicator fun _ => θ

theorem profile_classStrip (p : 0 ≤ θ) : Profile (classStrip ξ θ) := by
  rw [classStrip, Heights.classBox_eq, inter_comm, ← indicator_indicator]
  exact (profile_strip p).indicator (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem mass_classStrip : mass (classStrip ξ θ) = θ / rayNum := by
  rw [mass, classStrip, integral_indicator_const _ isOpen_positionBoxOfClasses.measurableSet, measureReal_def, volume_positionBoxOfClasses one_pos]; simp [inv_mul_eq_div]

@[simp] theorem shift_classStrip : shift ξ (classStrip 0 θ) = classStrip ξ θ := by
  classical
  ext σ; simp only [shift, classStrip, Heights.classBox_eq, indicator_apply]; simp [sub_mem_boxAt, sub_eq_zero]

theorem frequently_tiles : ∃ᶠ y in thinStripFilter, ∃ (n : ℕ) (c : Fin n → Posn) (S : Finset (Fin n)), Tiling 1 y.1 c ∧
    ∀ u, Heights.classBox u =ᵐ[volume] ⋃ i ∈ S, boxAt (u + c i) y.1 := by
  have t : Tendsto volOf (𝓝[>] 0) (𝓝[>] 0) := .inf (continuous_volOf.tendsto' _ _ volOf_zero) (tendsto_principal_principal.2 fun _ => volOf_pos)
  refine (frequently_curry_iff _).2 <| (t.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).frequently
    ((eventually_ge_atTop 2).mono fun m o => .of_forall fun _ => ?_).frequently
  obtain ⟨c, T⟩ := exists_tiling_one o
  refine ⟨_, c, Finset.univ.filter fun i => (c i).2.2 = 0, T, fun u => ?_⟩
  rw [Heights.classBox_eq]
  refine ((T.ae_eq u).symm.inter .rfl).trans (.of_eq (Set.ext fun σ => ?_))
  have k i (h : σ ∈ boxAt (u + c i) (volOf (m : ℝ)⁻¹)) := cls_eq_of_mem_boxAt h (by rw [sideOf_volOf (by positivity)]; exact inv_anti₀ two_pos (mod_cast o))
  rw [iUnion_inter, mem_iUnion, mem_iUnion]
  exact exists_congr fun i => by by_cases h : σ ∈ boxAt (u + c i) (volOf (m : ℝ)⁻¹) <;> simp [h, k i]

theorem far_mean (w : F.width = 1) (p : 0 < θ) (e : 0 < ε) (a : Posn) : ∃ᶠ y in thinStripFilter, ∀ (G : Q.Factor) x, Disjoint F.sites G.sites → Fine G η x →
    ∀ s τ (X : L.Sub Unit), θ * exp (a.1 + 1) ≤ τ → area y * (exc X (F.K (classStrip a θ) ⊔ probe G x s) / θ - area x * ε) ≤
      ∫ u in Heights.classBox a, Q.taylor τ u (fun _ => X) (probe F y · ⊔ probe G x s) := by
  have q {a b} : Profile (strip a b θ) := profile_strip p.le
  obtain ⟨δ, small, near⟩ := Metric.continuous_iff.1 (F.continuous_K_shift (profile_classStrip (ξ := 0) p.le)) a _ (mul_pos p (half_pos e))
  refine frequently_tiles.mp ?_
  filter_upwards [far_image w p (half_pos e), fine w e, eventually_testElements_lt (sideOf ·.1) δ] with y far fy short ⟨n, c, S, T, tiles⟩ G x d fx s τ X deep
  have off φ : On G.sitesᶜ (F.K φ) := On.compl (F.on_K φ) d.symm
  have z : Q.IsFn ⊤ (probe F y) := .K_strip F y.1 fy.thick.le
  have k (X : L.Sub Unit) : Q.IsFn ⊤ fun _ => X := .const SubField.top_apply
  have ℓ := fy.long; have := fy.thick; have := fx.pos; have := fy.pos
  have cont := (k X).continuous_taylor (θ := τ) (z.sup (k (probe G x s))) (deep.trans_lt' (by positivity))
  have shifted i := cont.comp' (continuous_add_const (c i))
  rw [setIntegral_congr_set (tiles a), integral_biUnion_finset _ (fun _ _ => measurableSet_boxAt) ((T.disjoint a).set_pairwise _) fun _ _ => cont.integrableOn_boxAt]
  simp only [← integral_boxAt_add]
  rw [← integral_finsetSum _ fun i _ => (shifted i).integrableOn_boxAt, area, mul_assoc, ← integral_boxAt_const (ξ := a) ℓ.le]
  refine setIntegral_mono_on continuous_const.integrableOn_boxAt (continuous_finsetSum _ fun i _ => shifted i).integrableOn_boxAt measurableSet_boxAt fun u m => ?_
  have move := fx.excess_sup_probe_le X (off (classStrip u θ)) (off (classStrip a θ)) s
  grw [excess_le_dist₂ (F.K _), show dist _ _ < θ * (ε / 2) by simpa using near u ((dist_lt_of_mem_boxAt m).trans short)] at move
  have split (S : Finset (Fin n)) : exc X ((S.inf fun i => F.K (strip (u + c i) y.1 θ)) ⊔ probe G x s) ≤ ∑ i ∈ S, exc X (F.K (strip (u + c i) y.1 θ) ⊔ probe G x s) := by
    induction S using Finset.cons_induction with
    | empty => simp [excess_eq_zero₂.2 le_top]
    | cons i S _ h =>
      have := inf_sup_pow (G.indep_K (off (strip (u + c i) y.1 θ)) (strip s x.1 x.2)) (G.indep_K (Class.finsetInf _ (s := S) fun i _ => off (strip (u + c i) y.1 θ)) _)
      rw [pow_unit] at this; grw [Finset.inf_cons, Finset.sum_cons, probe, this, excess_inf_le₂, h]
  specialize split S
  rw [← F.K_sum (fun _ _ => q) fun _ _ _ _ n => strip_inf_strip p.le p.le (T.disjoint u n), ← F.K_congr (profile_classStrip (ξ := u) p.le) (.sum fun _ _ => q)
    ((indicator_ae_eq_of_ae_eq_set (tiles u)).trans (.of_eq (by rw [S.indicator_biUnion _ ((T.disjoint u).set_pairwise _), Finset.sum_fn]; rfl)))] at split
  have all := S.sum_le_sum fun i _ => (sub_le_iff_le_add.1 (far_spectator fx z (fun _ => off _) (off _) (by positivity) (by positivity) (far (u + c i)) s X)).trans
    (add_le_add le_rfl ((k X).taylor_mono_depth (θ' := τ) (z.sup (k (probe G x s))) (by positivity) (by
      grw [← deep]; gcongr; rw [Prod.fst_add]; linarith [T.fst_le i, m.1.2, sideOf_one])))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at all
  grw [S.card_le_univ] at all
  simp only [area] at all move ⊢
  linear_combination (norm := (field_simp; ring_nf; rfl)) all + y.2 / θ * (move + split) + x.1 * x.2 * y.2 * (ε / 2) * T.card_mul

end RankTwoForms.Square.Narrow
