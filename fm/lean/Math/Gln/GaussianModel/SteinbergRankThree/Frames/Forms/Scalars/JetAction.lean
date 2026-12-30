import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.ConvergentSums
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Cuts Matrix Kronecker
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] {f f' : σ → P → Cl}

omit [Datum] in
theorem _root_.SteinbergRankThree.Bop.prod_two {S : Fin 2 → Set Site} {x : Fin 2 → Bop K} (d : Pairwise fun a b => Disjoint (S a) (S b)) (o : ∀ a, (x a).On (S a)) :
    Bop.prod .univ x = x 0 * x 1 := by
  rw [Finset.univ_fin2, Bop.prod_insert d o (by simp)]; simp [Bop.prod]

theorem commute_ordOp_of_blocks {U V W : σ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (V i)]
    [∀ i, DecidableEq (W i)] {R : Chart U} {S : Chart V} {T : Chart W} (d e) (k : Disjoint S.sites T.sites) (s : ordOp K S (fun _ => 1) = 1)
    (t : ordOp K T (fun _ => 1) = 1) {A : ∀ i, Matrix (U i × V i) (U i × V i) Cl} {B : ∀ i, Matrix (U i × W i) (U i × W i) Cl} (a : Ordinary A)
    (b : Ordinary B) (h : ∀ i v v' w w', Commute ((A i).submatrix (·, v) (·, v')) ((B i).submatrix (·, w) (·, w'))) :
    Commute (ordOp K (R.tens S d) A) (ordOp K (R.tens T e) B) := by
  have d' : Disjoint (R.tens S d).sites T.sites := by simp [e, k]
  have e' : Disjoint (R.tens T e).sites S.sites := by simp [d, k.symm]
  have r : ((R.tens S d).tens T d').Renames ((R.tens T e).tens S e') fun _ =>
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩ :=
    ⟨Finset.union_right_comm .., fun _ _ _ _ _ => by simp only [Chart.joins_tens]; exact and_right_comm⟩
  rw [← ordOp_kronecker_one (ordOp_eq_one.1 t) d' a, ← ordOp_kronecker_one (ordOp_eq_one.1 s) e' b, ← ordOp_renames r, commute_iff_eq,
    ← ordOp_mul _ (a.kronecker .one) ((b.kronecker .one).submatrix _ _), ← ordOp_mul _ ((b.kronecker .one).submatrix _ _) (a.kronecker .one)]
  congr 1; ext i x y
  simpa [mul_apply, Fintype.sum_prod_type, one_apply] using congrFun₂ (h i x.1.2 y.1.2 x.2 y.2).eq x.1.1 y.1.1

namespace Jets

variable (J : Jets K P)

def Lower : Prop := ∀ i u, ∀ d ≤ J.deg i u, ∃ v, J.deg i v = d

open Classical in
def toeplitz (i) (F : MvPowerSeries (Var P) Cl) : Matrix (J.Idx i) (J.Idx i) Cl :=
  .of fun u v => if J.deg i v ≤ J.deg i u then F.coeff (J.deg i u - J.deg i v) else 0

def value (f : σ → P → Cl) (z : P) : Bop K := ordOp K J.chart fun i => J.toeplitz i (taylor z (f i))

namespace Lower

variable {J} (h : J.Lower)
include h

theorem sum_toeplitz (i) (F G : MvPowerSeries (Var P) Cl) (u) :
    ∑ v, J.toeplitz i F u v * G.coeff (J.deg i v) = (F * G).coeff (J.deg i u) := by
  classical
  simp only [toeplitz, of_apply, ite_mul, zero_mul, ← Finset.sum_filter, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun v _ => (J.deg i u - J.deg i v, J.deg i v)) (by simp +contextual [tsub_add_cancel_of_le]) (by simp) (fun d m => ?_) (by simp)
  replace m : d.1 + d.2 = J.deg i u := by simpa using m
  obtain ⟨v, e⟩ := h i u d.2 (m ▸ le_add_self)
  exact ⟨v, by simp [e, ← m], by simp [e, ← m]⟩

theorem commute (i F G) : Commute (J.toeplitz i F) (J.toeplitz i G) := by
  have e (F u v) : J.toeplitz i F u v = (F * .monomial (J.deg i v) 1).coeff (J.deg i u) := by simp [toeplitz, MvPowerSeries.coeff_mul_monomial]
  ext u v; simp only [Matrix.mul_apply, e _ _ v, h.sum_toeplitz, mul_left_comm]

theorem toeplitz_mem (i z f u v) : J.toeplitz i (taylor z f) u v = 0 ∨ ∃ w, J.toeplitz i (taylor z f) u v = J.jet i z f w := by
  obtain ⟨w, e⟩ := h i u (J.deg i u - J.deg i v) tsub_le_self
  rw [toeplitz, of_apply, ← e]; split; exacts [.inr ⟨w, rfl⟩, .inl rfl]

theorem toeplitz_le {R t z} (k : ∀ i, IsFn ⊥ (f i)) (b : SizeLe f R t) (m : z ∈ region P R) :
    ∀ᶠ i in σ.𝒰, ∀ u v, ‖J.toeplitz i (taylor z (f i)) u v‖ ≤ ((ℓ : ℝ) ^ (t + Fintype.card (Var P) * (R + 1))) ^ σ.N i := by
  filter_upwards [b] with i b u v
  rw [← Real.rpow_mul_natCast (by simp), ← coe_size, size_add]
  obtain e | ⟨w, e⟩ := h.toeplitz_mem i z (f i) u v <;> rw [e]
  exacts [norm_zero.trans_le (NNReal.coe_nonneg _), (nnnorm_le_pi_nnnorm _ w).trans (J.jet_le ⟨k i, b⟩ m)]

theorem ordinary (m : IsMult f) (k : ∀ i, IsFn ⊥ (f i)) (z) : Ordinary fun i => J.toeplitz i (taylor z (f i)) := by
  obtain ⟨⟨𝕜, c⟩, R, r⟩ := And.intro (Coef.eventually_has z).exists (exists_region z)
  refine .of_le 𝕜 ((h.toeplitz_le k (m.le R).choose_spec r).mono fun i b u v => ⟨?_, b u v⟩)
  obtain e | ⟨w, e⟩ := h.toeplitz_mem i z (f i) u v <;> rw [e]
  exacts [zero_mem _, ((k i).mono bot_le).coeff_mem c _]

theorem mul_apply (m : IsMult f) (k : ∀ i, IsFn ⊥ (f i)) (s : J.Fun) (z) : J.mul f s z = J.value f z * s z :=
  app_apply m.isOper (h.ordinary m k z) (.of_forall fun i g a => funext fun u => by
    rw [jet, (k i).taylor_mul a, ← h.sum_toeplitz]; rfl) s

end Lower

theorem Lower.pi {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → Jets K P} (h : ∀ a, (J a).Lower) (d) : (pi J d).Lower := fun i u d l => by
  choose v e using fun a => h a i (u a) (d.split a) fun v => (d.split_apply ..).trans_le (l ⟨a, v⟩)
  exact ⟨v, Finsupp.ext fun v => (DFunLike.congr_fun (e v.1) v.2).trans (d.split_apply ..)⟩

theorem commute_value {f f' : σ → (Fin 2 → P) → Cl} {J : Fin 2 → Jets K P} (h : ∀ a, (J a).Lower) (d) {g : Equiv.Perm Site} (e : ∀ s ∈ (J 0).chart.sites, g s = s)
    (n : Disjoint (J 1).chart.sites ((J 1).chart.move g).sites) (m : IsMult f) (k : ∀ i, IsFn ⊥ (f i)) (m' : IsMult f') (k' : ∀ i, IsFn ⊥ (f' i)) (z z') :
    Commute ((pi J d).value f z) (g • (pi J d).value f' z') := by
  let p (i) := piFinTwoEquiv fun a => (J a).Idx i
  have a {g : Equiv.Perm Site} (e : ∀ s ∈ (J 0).chart.sites, g s = s) : ∃ c, ∀ A, g • ordOp K (pi J d).chart A =
      ordOp K ((J 0).chart.tens ((J 1).chart.move g) c) fun i => (A i).submatrix (p i).symm (p i).symm := by
    have s : (J 0).chart.sites.image g = (J 0).chart.sites := (Finset.image_congr e).trans Finset.image_id
    refine ⟨s ▸ (Finset.disjoint_image g.injective).2 (d (by simp)), fun A => ?_⟩
    rw [perm_ordOp, ← ordOp_renames (R := (pi J d).chart.move g) (e := p) ⟨?_, fun i u v x y => ?_⟩]
    · simp
    · simp [Finset.univ_fin2, Finset.image_union, s]
    rw [Chart.joins_move, Chart.joins_tens, Chart.joins_move]
    refine (Chart.joins_pi _ d).trans (Fin.forall_fin_two.trans (and_congr (exists_congr fun c => ?_) .rfl))
    simp +contextual [Set.EqOn, e, p]
  have b (i F v w) : ∃ G, (((pi J d).toeplitz i F).submatrix (p i).symm (p i).symm).submatrix (·, v) (·, w) = (J 0).toeplitz i G := by
    classical
    refine ⟨fun c => if (J 1).deg i w ≤ (J 1).deg i v then
      F.coeff (Finsupp.equivFunOnFinite.symm fun x => ![c, (J 1).deg i v - (J 1).deg i w] x.1 x.2) else 0, Matrix.ext fun x y => ?_⟩
    refine .trans ?_ (ite_and ..)
    refine if_congr (Sigma.forall.trans Fin.forall_fin_two) (congrArg F (Finsupp.ext (Sigma.forall.2 (Fin.forall_fin_two.2 ?_)))) rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨⟨c, r⟩, c', r'⟩ := And.intro (a (g := 1) fun _ _ => rfl) (a e)
  rw [← one_smul (Equiv.Perm Site) (value _ f z), value, value, r, r']
  refine commute_ordOp_of_blocks c c' (by simpa using n) ?_ ?_ (((Lower.pi h d).ordinary m k z).submatrix _ _)
    (((Lower.pi h d).ordinary m' k' z').submatrix _ _) fun i v v' w w' => ?_
  iterate 2 rw [← perm_ordOp, (J 1).chart_one, smul_one]
  obtain ⟨⟨G, x⟩, G', y⟩ := And.intro (b i (taylor z (f i)) v v') (b i (taylor z' (f' i)) w w')
  rw [x, y]; exact (h 0).commute ..

end Jets

variable [TopologicalSpace H] [MeasureSpace H]

namespace Terms

def value (Q : Terms σ P H) (L : Cuts K P H) (z : P) : Bop K := ∑' a, L.cut (Q.Z a) * L.value (Q.f a) z

theorem on_value (Q : Terms σ P H) (L : Cuts K P H) (z) : (Q.value L z).On L.allSites := by
  by_cases h : Summable fun a => L.cut (Q.Z a) * L.value (Q.f a) z
  · exact (Bop.isClosed_on _).mem_of_tendsto h.hasSum (.of_forall fun _ => Bop.On.sum fun _ _ =>
      (L.cut_on_allSites _).mul ((on_ordOp ..).mono Set.subset_union_right))
  · simp [value, tsum_eq_zero_of_not_summable h]

theorem hasSum_value [OpensMeasurableSpace H] (Q : Terms σ P H) {L : Cuts K P H} (h : L.Lower) (z) :
    HasSum (fun a => L.cut (Q.Z a) * L.value (Q.f a) z) (Q.value L z) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε p => ?_)).hasSum
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨t, l⟩ := ((tendsto_rpow_atBot_of_base_gt_one (ℓ : ℝ) one_lt_ell).eventually_lt_const p).exists
  filter_upwards [Q.small R (t - Fintype.card (Var P) * (R + 1)) L.bounded] with a s
  obtain e | n := (Q.Z a ∩ L.window).eq_empty_or_nonempty
  · have o : L.cut ∅ = 0 := by simpa using L.cut_union .empty .empty (by simp)
    rwa [← Set.inter_univ (Q.Z a), L.cut_inter (Q.measurable a) .univ, ← L.cut_window, ← L.cut_inter (Q.measurable a) L.isOpen_window.measurableSet,
      e, o, zero_mul, norm_zero]
  have b := h.toeplitz_le (Q.isFn a) (s (n.mono (Set.inter_subset_inter_right _ subset_closure))) r
  rw [sub_add_cancel] at b
  exact (norm_mul_le_of_le (L.norm_cut _) (norm_ordOp_le _ (by positivity) b)).trans_lt (by simpa)

theorem op_apply [OpensMeasurableSpace H] (Q : Terms σ P H) {L : Cuts K P H} (h : L.Lower) (s : L.Fun) (z) : Q.op L s z = Q.value L z * s z :=
  (Q.isScalar.hasSum_apply s z).unique (by
    simpa only [only_apply, h.mul_apply (Q.isMult _) (Q.isFn _), mul_assoc] using (Q.hasSum_value h z).mul_right (s z))

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {L : Fin 2 → Label K P Γ H} (d : Apart L)

theorem eval_op_apply (Q : Terms σ P H) (h : (L 0).Lower) {s} (e : (Label.pi L d).only .univ s = s) (z) :
    (Q.eval 0).op (Label.pi L d).toCuts s z = Q.value (L 0).toCuts (z 0) * s z := by
  lamination_instances P Γ H
  have k := Q.isScalar.hasSum_apply (L := (L 0).toCuts) (d.slice 0 z s) (z 0)
  rw [← op, Q.op_apply h, d.slice_apply, Function.update_eq_self] at k
  refine ((Q.eval 0).isScalar.hasSum_apply s z).unique (k.congr_fun fun a => ?_)
  rw [only_mul _ (Q.isMult a), ← d.slice_only 0 z (Q.measurable a) e, Jets.mul.eq_1 (L 0).toJets, ← d.slice_app 0 z (Q.isMult a).isOper, d.slice_apply,
    Function.update_eq_self, only_mul _ ((Q.eval 0).isMult a), Jets.mul]
  congr 3; ext; simp [onFactor]

def OnBoxes (Q : Terms σ (Fin 2 → P) (Fin 2 → H)) : Prop := ∀ a, ∃ Z : Fin 2 → Set H, (∀ b, MeasurableSet (Z b)) ∧ Q.Z a = .pi .univ Z

theorem commute_value {Q : Terms σ (Fin 2 → P) (Fin 2 → H)} (b : Q.OnBoxes) (h : ∀ a, (L a).Lower) {g : Equiv.Perm Site}
    (e : ∀ s ∈ (L 0).allSites, g s = s) (n : Disjoint (L 1).allSites (g '' (L 1).allSites)) (z z') :
    Commute (Q.value (Label.pi L d).toCuts z) (g • Q.value (Label.pi L d).toCuts z') := by
  lamination_instances P Γ H
  have s := (Q.hasSum_value (L := (Label.pi L d).toCuts) (Jets.Lower.pi h d.charts) z').map (DistribSMul.toAddMonoidHom (Bop K) g)
    (AddMonoidHomClass.isometry_of_norm _ (Bop.norm_perm g)).continuous
  rw [← show _ = g • Q.value _ z' from s.tsum_eq]
  refine .tsum_left _ fun a => .tsum_right _ fun a' => ?_
  obtain ⟨⟨Z, m, p⟩, Z', m', p'⟩ := And.intro (b a) (b a')
  have k {x a b} (u : x ∈ (L a).allSites) (v : g x ∈ (L b).allSites) : g x = x := by
    fin_cases a; exact e x u
    fin_cases b; exacts [g.injective (e _ v), (n.notMem_of_mem_left v ⟨x, u, rfl⟩).elim]
  have k' {S S' : Set Site} (u : S ⊆ (Label.pi L d).allSites) (v : S' ⊆ (Label.pi L d).allSites) (n : Disjoint S S') : Disjoint S (g '' S') := by
    rw [d.allSites_pi] at u v
    refine Set.disjoint_right.2 (Set.forall_mem_image.2 fun x a b => n.notMem_of_mem_right a ?_)
    rwa [k (Set.mem_iUnion.1 (v a)).choose_spec (Set.mem_iUnion.1 (u b)).choose_spec] at b
  rw [Function.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_mul']
  refine .mul_left (.mul_right ?_ ?_) (.mul_right ?_ ?_)
  · have r (x : Fin 2 → Set H) : Bop.prod .univ (fun a => (L a).cut (x a)) = (L 0).cut (x 0) * (L 1).cut (x 1) :=
      Bop.prod_two d fun a => (L a).cut_on_allSites _
    rw [p, p', d.cut_pi m, d.cut_pi m', r, r, smul_mul', ((L 0).cut_on_allSites _).fixed e]
    have c (Z Z') := ((L 0).cut_on_allSites Z).commute ((L 1).cut_on_allSites Z') (d (by simp))
    refine .mul_left (.mul_right ?_ ?_) (.mul_right (c ..).symm (((L 1).cut_on_allSites _).commute (((L 1).cut_on_allSites _).perm g) n))
    · rw [commute_iff_eq, ← (L 0).cut_inter (m 0) (m' 0), Set.inter_comm, (L 0).cut_inter (m' 0) (m 0)]
    · rw [← ((L 0).cut_on_allSites (Z 0)).fixed e, commute_iff_eq, ← smul_mul', ← smul_mul', c]
  · exact ((Label.pi L d).on_cut _).commute ((on_ordOp ..).perm g) (k' Set.subset_union_left Set.subset_union_right (Label.pi L d).disjoint)
  · exact (on_ordOp ..).commute (((Label.pi L d).on_cut _).perm g) (k' Set.subset_union_right Set.subset_union_left (Label.pi L d).disjoint.symm)
  exact Jets.commute_value h d.charts (fun s m => e s (.inr m))
    (by simpa [← Finset.disjoint_coe] using n.mono Set.subset_union_right (Set.image_mono Set.subset_union_right))
    (Q.isMult a) (Q.isFn a) (Q.isMult a') (Q.isFn a') z z'

end Terms

theorem Label.lower_of [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {Z : Set H} (L : Labelling P K Γ Z) (o b n) :
    (Label.of L o b n).Lower := fun _ u d l => ⟨⟨d, (Finsupp.degree_mono l).trans_lt u.2⟩, rfl⟩

end SteinbergRankThree.Lam
