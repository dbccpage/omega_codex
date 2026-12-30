import Gln.GaussianModel.SteinbergForms.Minors.Modules.BundleCycle
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Additivity
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset MeasureTheory
open SteinbergRankThree (AdicField)
open Cell (simplex)

theorem exists_weights (κ : Type) [Fintype κ] (d : ℕ) (w : ℝ) : ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ x ∈ s, w < x) ∧
    ∀ p : MvPolynomial κ ℝ, (∀ k, p.degreeOf k ≤ d) → p.eval 0 = ∑ x ∈ s, c x * p.eval fun _ => x := by
  obtain ⟨s, big, card⟩ := (Set.Ioi_infinite w).exists_subset_card_eq ((∑ _ : κ, d) * 1 + 1)
  refine ⟨s, fun x => (Lagrange.basis s id x).eval 0, big, fun p h => ?_⟩
  have deg := MvPolynomial.aeval_natDegree_le p (m := ∑ _ : κ, d) (Finset.sup_le fun a m => (a.sum_fintype _ fun _ => rfl).trans_le
    (sum_le_sum fun k _ => (MvPolynomial.monomial_le_degreeOf k m).trans (h k))) (fun _ => Polynomial.X (R := ℝ)) fun _ => Polynomial.natDegree_X_le
  have e (x) : (MvPolynomial.aeval (fun _ => Polynomial.X) p).eval x = p.eval fun _ => x := by clear h deg; induction p using MvPolynomial.induction_on <;> simp [*]
  simpa [e, Polynomial.eval_finsetSum, mul_comm] using congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := s) (Set.injOn_id _)
    (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((Nat.lt_succ_of_le deg).trans_eq card.symm))))

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι κ : Type}
  [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Variety Ω G P} (O : Over K S) {r : ℕ} {e : LeafGroup → ℝ} {c : Equiv.Perm (Fin r) → ℝ}

theorem exists_star_le (T : DisjointFramings K (Option Bool)) : ∃ C, ∀ᶠ ψ : Cell 𝔾 in 𝔾.thin, ∀ g : Bool → 𝔾,
    exc T.source.space (univ.sup fun b => (T none).frame.D (T (some b)).frame (ψ.about (g b))) ≤ C * ψ.area ^ 2 := by
  obtain ⟨C, le⟩ := ((Continuous.tendsto (f := fun p : Width => (∏ b, Lam.cellUnit (T b).label.toCuts) *
    𝔾.vol (rate • (∑ b, (T b).w + (Lam.Lists.cost : ℝ) • ∑ _ : Bool, p))) (by fun_prop) 0).comp (Cell.tendsto_peak_thin (G := 𝔾))).isBoundedUnder_le
  obtain ⟨N, n, sparse⟩ := (Lam.eventually_sparse Lam.graphSpread).exists_mem_of_smallSets
  use C
  filter_upwards [eventually_map.1 le, Cell.thin_support (G := 𝔾) n, eventually_all.2 fun v => eventually_all.2 fun j => ((Continuous.tendsto'
    (f := fun p : Width => Lam.unitThicknessEdgeWidthCost * ∑ k : Bool, (Lam.Lists.ray k).deg v * p j) (by fun_prop) 0 0 (by simp)).comp
      (Cell.tendsto_peak_thin (G := 𝔾))).eventually_lt_const ((T v).pos j)] with ψ le small wide g
  have fits : T.Fits Lam.Lists.ray (ψ.about <| g ·) := T.fits_of_sparse Lam.Lists.isForest_ray
    (fun b => (sparse.translate 1 (g b)⁻¹).mono le_rfl fun u h => by simpa using small ((ψ.supp_about_eq _).le h)) (by simpa only [Cell.peak_about] using! wide)
  refine (excess_mono₃ le_rfl (fits.sub_jointKer_le.trans (iSup_le fun b => le_sup_of_le (mem_univ b)
    ((T.sub_ker_graph (Option.some_ne_none b).symm _).trans_le inf_le_right)))).trans ((Lam.Lists.excess_jointKer_le_prod_area T _).trans ?_)
  simp only [Cell.peak_about, Cell.area_about, prod_const]
  exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

theorem Over.exists_joint_le {R : Roots K ι} {R' : Roots K κ} (M : R.At) (V : R'.At) (d : Disjoint (⋃ i, R'.sites i) (⋃ i, R.sites i)) (π : Bool × κ ≃ ι) :
    ∃ C, ∀ᶠ β : Cell G in G.thin, ∀ g A N,
      ‖joint π g (O.tuple V) (O.tuple M) (fun _ => β) (A ⊓ (O.tuple M).space) N / ((O.tuple M).unit * β.area ^ (2 * Fintype.card κ))‖ ≤ C := by
  replace d (k i) := d.mono (Set.subset_iUnion _ k) (Set.subset_iUnion _ i)
  let F (k) (b : Option Bool) := b.elim (V.framings k) fun b => M.framings (π (b, k))
  have apart {j k a b} (n : (a, j) ≠ (b, k)) : Disjoint (F j a).frame.sites (F k b).frame.sites := by
    cases a <;> cases b
    exacts [V.framings.disjoint (by simpa using n), (d ..).mono (V.subset _) (M.subset _), ((d ..).mono (V.subset _) (M.subset _)).symm,
      M.framings.disjoint (by simpa using n)]
  choose C le using fun k => exists_star_le ⟨F k, fun _ _ n => apart (by simpa)⟩
  use (∏ k, C k) / (O.tuple V).unit / (O.tuple M).unit
  filter_upwards [O.f.eventually_thin.1 (eventually_all.2 le), Cell.thin_ne_zero] with β le z g A N
  have := Cell.area_pos.2 z; have := (O.tuple V).unit_pos; have := (O.tuple M).unit_pos
  rw [joint, Real.norm_of_nonneg (div_nonneg (div_nonneg (exc_nonneg ..) (by positivity)) (by positivity)), ← div_div, div_le_iff₀ (by positivity),
    div_mul_eq_mul_div, div_mul_eq_mul_div, pow_mul, ← card_univ, ← prod_const, ← prod_mul_distrib]
  gcongr
  simp only [O.f.area_push] at le
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun k _ => le k fun b => O.f (turn g (b, k)))
  have sub (k) := Set.subset_iUnion (F k · |>.frame.sites)
  simp only [Lam.DisjointFramings.space_eq]
  rw [← excess_finsetInf (s := univ) (X := fun k => ⨅ b, (F k b).source.space)
    (Y := fun k => univ.sup fun b => (F k none).frame.D (F k (some b)).frame ((O.f.push β).about (O.f (turn g (b, k)))))
    (R := fun k => ⋃ b, (F k b).frame.sites) (fun _ _ n => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => apart (by simp [n]))
    fun k _ => ⟨on_iInf fun b => On.mono (F k b).frame.on_space (sub k b), Class.finsetSup _ fun _ _ => on_D (sub k _) (sub k _)⟩, ← O.emb.excess_hom_eq]
  simp only [Hom.map_finsetInf, Hom.map_finsetSup, Emb.map_iInf, fun k i => O.D_eq V M (d k i), O.f.push_about]
  exact excess_mono₃ (Finset.le_inf fun k _ => le_iInf (Option.rec (inf_le_of_right_le ((Tuple.space_le _ k).trans_eq (O.frame_space ..))) fun b =>
    inf_le_of_left_le (inf_le_of_right_le ((Tuple.space_le _ (π (b, k))).trans_eq (O.frame_space ..)))))
    (Finset.sup_le fun k _ => Finset.sup_le fun b _ => le_sup_of_le_right (le_sup_of_le (mem_univ (b, k)) le_rfl))

variable (e c) in
def relationSolutions : Submodule ℝ (Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ) where
  carrier := {k | (∀ π, Integrable fun u => (∏ i, e (u i)) * k π u) ∧ ∑ π, c π * ∫ u, (∏ i, e (u i)) * k π u = 0}
  zero_mem' := by simp
  add_mem' a b := by
    simp only [Set.mem_ofPred, Pi.add_apply, mul_add, integral_add (a.1 _) (b.1 _), sum_add_distrib, a.2, b.2]; exact ⟨fun π => (a.1 π).add (b.1 π), add_zero _⟩
  smul_mem' t _ a := by
    simp only [Set.mem_ofPred, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul, ← mul_sum, a.2]; exact ⟨(a.1 · |>.const_mul t), mul_zero _⟩

theorem Relates.of_tendsto (h : Relates e c) (i : Integrable e) {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] 
    {k : I → Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ} {f : Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ}
    (t : ∀ π u, Tendsto (k · π u) l (𝓝 (f π u))) (bound : ∀ π, ∃ C, ∀ᶠ n in l, ∀ u, ‖k n π u‖ ≤ C) (cycle : ∀ᶠ n in l, ∃ χ, ∃ a ≠ 0, IsCycle χ ∧
      ∀ π : Equiv.Perm (Fin r), NearNumbers χ (fun i => ![Sum.inl i.1, .inr (π i.1)] i.2) (a * k n π ·)) : f ∈ relationSolutions e c := by
  choose C bound using bound
  have int : Integrable fun u : Fin r → LeafGroup => ∏ j, e (u j) := .fintype_prod fun _ => i
  have all : ∀ᶠ n in l, (∀ π, Continuous (k n π)) ∧ ∑ π, c π * ∫ u, (∏ i, e (u i)) * k n π u = 0 := by
    filter_upwards [cycle, eventually_all.2 bound] with n ⟨χ, a, z, cycle, near⟩ le
    replace near (π) := (near π).hasNumbers cycle (by simp)
    refine ⟨fun π => by simpa [z] using (near π).1.const_mul a⁻¹, ?_⟩
    simpa [mul_left_comm _ a, integral_const_mul, ← mul_sum, z] using h χ _ cycle (near · |>.2) fun π =>
      ⟨(near π).1.measurable, _, fun u => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (le π u) (abs_nonneg a))⟩
  refine ⟨fun π => ?_, tendsto_nhds_unique (tendsto_finsetSum _ fun π _ => .const_mul _ <| tendsto_integral_filter_of_dominated_convergence _
    (all.mono fun n h => int.1.mul (h.1 π).aestronglyMeasurable) ((bound π).mono fun n h => .of_forall fun u => norm_mul_le_of_le le_rfl (h u))
      (int.norm.mul_const _) (.of_forall fun u => (t π u).const_mul _)) (tendsto_const_nhds.congr' (all.mono fun _ h => h.2.symm))⟩
  obtain ⟨n, lim, all⟩ := exists_seq_forall_of_frequently all.frequently
  exact int.mul_bdd (aestronglyMeasurable_of_tendsto_ae atTop (fun j => ((all j).1 π).aestronglyMeasurable) (.of_forall fun u => (t π u).comp lim))
    (.of_forall fun u => le_of_tendsto (t π u).norm ((bound π).mono fun _ h => h u))

def pairs (π : Equiv.Perm (Fin r)) : Bool × Fin r ≃ Fin r ⊕ Fin r := (Equiv.boolProdEquivSum _).trans (.sumCongr (.refl _) π)

theorem Over.eventually_relationSolutions [S.Smooth] [Tight S] (adic : SteinbergRankThree.Picard.Adic O.emb) {lift : LeafGroup → G} (onto : ∀ u, O.f (lift u) = LeafGroup.toTranslationGroup u) (i : Integrable e)
    (h : Relates e c) {Y : Sheaf Ω G P (Fin r ⊕ Fin r)} {d : ℕ+} {U} (s : Splits S Y fun _ _ => d / 2) (y : Y.LiesOn U) (u : U.Countable) : ∀ᶠ w : ℝ in atTop,
    ∀ T, Fresh S U T (fun _ _ => w) → (fun π u => Y.number T ((pairs π).symm · |>.2) (turn (lift <| u ·) <| (pairs π).symm ·)) ∈ relationSolutions e c := by
  have pos := rate_pos; have d0 : (0 : ℝ) < d := by positivity
  let p : ℕ := 2 * G.m * Fintype.card (Fin r ⊕ Fin r) + 1
  filter_upwards [eventually_gt_atTop (2 * (base 0 + (d + p * d)))] with W big T fresh
  obtain ⟨w, rfl⟩ : ∃ w, 2 * (base 0 + (w + p * d)) = W := ⟨W / 2 - base 0 - p * d, by ring⟩
  replace big : d < w := by linarith
  obtain ⟨R, M, off, width⟩ := O.exists_at (w := fun (_ : Fin r ⊕ Fin r) _ => (w + p * d) / rate) (fun _ _ => by have := d0.trans big; positivity) u
  replace width (i) : rate • M.w i = fun _ => w + p * d := by ext; simp [width, mul_div_cancel₀ _ pos.ne']
  obtain ⟨R', V, far, size⟩ := O.exists_at (w := fun (_ : Fin r) _ => 2 * (rate⁻¹ + (1 + 1))) (fun _ _ => by positivity) (u.union (Set.countable_iUnion R.countable))
  have v : Fresh S _ (O.tuple V) fun _ => base + base := ⟨far.mono_right (O.sites_subset V), O.tuple_mem V, fun _ => by ext; simp [O.width_eq, size, base]; ring⟩
  have := neBot_thin 𝔾
  have slim : ∃ᶠ β in G.thin, ∃ b, O.IsThinSimplex b ∧ (O.f.pull (simplex b).star).star = β :=
    (O.tendsto_pull.comp Cell.tendsto_simplex_thin).frequently <| Eventually.frequently <| by
      have small := Cell.thin_support O.X.nhd_mem
      filter_upwards [Cell.tendsto_simplex_thin.eventually (small.and (Cell.tendsto_star_thin.eventually small)),
        (SteinbergRankThree.tendsto_peak_thin.const_mul O.X.bound).eventually_le_const (u := 1) (by simp)] with b x z using ⟨b, ⟨x.1, x.2, z⟩, star_pull ..⟩
  obtain ⟨β, thin, slim⟩ := exists_seq_forall_of_frequently slim
  refine (Submodule.smul_mem_iff _ Y.unit_pos.ne').1 <| h.of_tendsto i (fun π g => (tendsto_joint (w := fun _ _ => w + p * d) (pairs π) (lift <| g ·) u
    ⟨off.mono_right (O.sites_subset M), O.tuple_mem M, fun i => (O.width_eq ..).trans (width i)⟩ (v.mono (Set.union_subset_union_right _ (O.sites_subset M)))
    { fresh with width _ := by ext; simp [fresh.width, base]; ring } y s.fits fun i a => (s.wide i a).trans (le_add_of_le_of_nonneg (by linarith) (by positivity))).comp thin)
    (fun π => (O.exists_joint_le M V (far.symm.mono_right Set.subset_union_right) (pairs π)).imp fun _ h => (thin.eventually h).mono fun _ h g =>
      h (lift <| g ·) Y.space (rels Y (O.tuple M))) ?_
  filter_upwards [thin.eventually Cell.thin_ne_zero] with n z
  obtain ⟨b, slim, eq⟩ := slim n
  obtain ⟨χ, cycle, -, near⟩ := BundleWithWideSections.exists_cycle
    ⟨Y, U, R, M, b, fun _ _ => d, fun _ _ => w, y, u, off, slim, s, fun _ _ => big, width⟩ onto adic v
  have a := (mul_pos (O.tuple M).unit_pos (pow_pos (Cell.area_pos.2 z) (2 * Fintype.card (Fin r)))).ne'
  refine ⟨χ, _, mul_ne_zero (pow_ne_zero (Fintype.card (Fin r)) apex_ne_zero) a, cycle, fun π => ?_⟩
  simp only [Function.comp_apply, mul_assoc (apex ^ _), mul_div_cancel₀ _ a]
  exact eq ▸ near (pairs π) _ fun _ => ⟨rfl, rfl⟩

end SteinbergForms.Minors.Modules
