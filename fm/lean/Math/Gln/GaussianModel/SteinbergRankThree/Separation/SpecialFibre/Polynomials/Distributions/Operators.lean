import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.PolynomialMultiplication

set_option linter.unusedSectionVars false
noncomputable section
namespace SteinbergRankThree.Separation.JetDual
open GaussianFoundations Maass Maass.Adic Coordinates Filter Matrix
open scoped Kronecker

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {𝒜 : Adic σ F K} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] (T : JetDual 𝒜) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z)
  (g : Addrˣ) {w w' t : ℝ} {c : Set Addr} {f f' : ∀ i, Matrix (ι i) (ι i) (Pol F)} (R : Chart ι) (d : Disjoint R.sites T.chart.sites)
  {x : Unit → K.M}

theorem op_renumber {R : Chart ι} {R' : Chart κ} (e : ∀ i, κ i ≃ ι i) (k : ∀ i, R'.Copy i ≃ R.Copy i) (s : R'.sites = R.sites)
    (h : ∀ i u c, Set.EqOn (R'.emb i u c) (R.emb i (e i u) (k i c)) R.sites) {a b} (ab : ∀ i u v, a i (e i u) (e i v) = b i u v) :
    𝒜.op R' b = 𝒜.op R a := by
  classical
  refine if_congr (by simp only [Bounded, ← ab, ← (e _).forall_congr_right]) (congrArg _ (Chart.kernel_eq (e ·) (fun i u v x y => ?_) ab (by simp))) rfl
  simp only [Chart.Links, s]
  exact and_congr_right' ((k i).exists_congr fun _ => and_congr ⟨(·.trans (h _ _ _)), (·.trans (h _ _ _).symm)⟩ ⟨(·.trans (h _ _ _)), (·.trans (h _ _ _).symm)⟩)

theorem proj_mul (c c' t t') : T.proj g c t * T.proj g c' t' = T.proj g (c ∩ c') (min t t') := by
  simp only [proj, ← op_mul _ _ (T.bounded_projMat ..) (T.bounded_projMat ..)]
  congr! with i
  simp only [projMat, diagonal_mul_diagonal]
  congr! 2
  have := min_mul_of_nonneg t t' (Nat.cast_nonneg (σ.N i))
  grind

theorem mem_proj : x ∈ (T.proj g c t).range ↔ T.proj g c t x = x :=
  ⟨fun m => by obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m; simp only [← Lin.Map.mul_apply, proj_mul, Set.inter_self, min_self],
    fun e => Lin.Map.mem_image.2 ⟨x, trivial, e⟩⟩

theorem proj_inf (c c' t t') : (T.proj g c t).range ⊓ (T.proj g c' t').range = (T.proj g (c ∩ c') (min t t')).range := by
  have l (c c' t t') : (T.proj g (c ∩ c') (min t t')).range ≤ (T.proj g c t).range := by
    rw [← proj_mul, Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  refine le_antisymm (fun x m => ?_) (le_inf (l ..) (by simpa only [Set.inter_comm, min_comm] using l c' c t' t))
  simp only [Lin.Sub.mem_inf, mem_proj] at m ⊢
  rw [← proj_mul, Lin.Map.mul_apply, m.2, m.1]

theorem proj_union (c c' t) : (T.proj g (c ∪ c') t).range = (T.proj g c t).range ⊔ (T.proj g c' t).range := by
  have l {c c'} (h : c ⊆ c') : (T.proj g c t).range ≤ (T.proj g c' t).range := by rw [← inf_eq_left, proj_inf, min_self, Set.inter_eq_left.2 h]
  have e : T.proj g (c ∪ c') t = T.proj g c t + T.proj g (c' \ c) t := by
    simp only [proj, ← op_add _ _ (T.bounded_projMat ..) (T.bounded_projMat ..)]
    congr! with i
    simp only [projMat, diagonal_add]
    congr! 2
    grind
  exact le_antisymm (e ▸ (Lin.Map.image_add_le ..).trans (sup_le_sup_left (l Set.sdiff_subset) _)) (sup_le (l le_sup_left) (l le_sup_right))

theorem proj_eq_zero (h : c = ∅ ∨ t = 0) : T.proj g c t = 0 := by
  refine .trans (congrArg (𝒜.op T.chart) (funext fun i => ?_)) (op_zero 𝒜 T.chart)
  refine diagonal_eq_zero.2 (funext fun p => ite_eq_right ?_)
  obtain rfl | rfl := h <;> simp

theorem act_one_eq [∀ i, DecidableEq (ι i)] : T.act z R d (fun _ => 1) = 𝒜.op R fun _ => 1 := by
  simp only [act, mulMat_one, ← one_kronecker_one, op_kronecker _ _ _ _ .one .one]
  exact Lin.Map.ext fun x => congrArg (𝒜.op R _) (op_one _ _ (T.full ▸ trivial))

theorem act_one [∀ i, DecidableEq (ι i)] (t : 𝒜.top R = ⊤) : T.act z R d (fun _ => 1) = 1 :=
  (T.act_one_eq R d).trans (Lin.Map.ext fun _ => op_one _ _ (t ▸ trivial))

theorem act_op_one [∀ i, DecidableEq (ι i)] (f) : T.act z R d f * 𝒜.op R (fun _ => 1) = T.act z R d f := by
  rw [← T.act_one_eq (z := z) R d]
  by_cases b : Bounded fun i => T.mulMat z (i := i) (f i)
  · simp only [act, mulMat_one, ← op_mul _ _ b .one, mul_one]
  · simp [act, op_eq_zero _ _ b]

theorem perm_act {p : Equiv.Perm Site} (h : ∀ s ∈ T.chart.sites, p s = s) (d') : (perm p).onMap (T.act z R d f) = T.act z (R.move p) d' f := by
  simp only [act, perm_op]
  refine op_renumber (𝒜 := 𝒜) (R' := (R.tens _ d).move p) (R := (R.move p).tens _ d') (fun _ => .refl _) (fun _ => .refl _)
    (by simp [Finset.image_union, Finset.image_congr (g := id) h]) (fun i u c s m => ?_) fun _ _ _ => rfl
  obtain ⟨s, rfl⟩ := p.surjective s
  change R.sites.piecewise (R.emb i u.1 c.1) (T.chart.emb i u.2 c.2) (p.symm (p s)) =
    (R.sites.image p).piecewise (fun s => R.emb i u.1 c.1 (p.symm s)) (T.chart.emb i u.2 c.2) (p s)
  by_cases r : s ∈ R.sites
  · simp [r]
  · simpa [r] using congrArg _ (p.injective (h _ (by simpa [r] using m))).symm

include hz

theorem act_mul (h : IsPolyMatrix z w f) (k : IsPolyMatrix z w' f') : T.act z R d (fun i => f i * f' i) = T.act z R d f * T.act z R d f' := by
  simp only [act, mulMat_mul, op_mul _ _ (T.bounded_mulMat hz h) (T.bounded_mulMat hz k)]

theorem act_mem_proj (h : IsPolyMatrix z w f) (m : x ∈ (T.proj g c t).range) : T.act z R d f x ∈ (T.proj g c t).range := by
  classical
  have b := T.bounded_mulMat hz h
  have p := (Bounded.one (α := ι)).kronecker (T.bounded_projMat g c t)
  have e := congrArg (𝒜.op (R.tens T.chart d)) (funext fun i => T.proj_mulMat z g (f i) c t)
  rw [op_mul _ _ p (b.mul p), op_mul _ _ b p, op_kronecker _ _ _ _ .one (T.bounded_projMat ..), ← mul_assoc (𝒜.op (R.tens _ d) _), ← act,
    act_op_one, op_comm _ _ _ d] at e
  exact Lin.Map.mem_image.2 ⟨_, trivial, congr($e x).trans (congrArg (T.act z R d f) ((T.mem_proj g).1 m))⟩

theorem act_mem_null (h : IsPolyMatrix z w f) (m : x ∈ T.null z (w' + w)) : T.act z R d f x ∈ T.null z w' := by
  classical
  obtain ⟨b, bb, e⟩ := T.exists_pairing hz h w'
  rw [← act_op_one]
  refine ((ker_right 𝒜 R T.chart d (T.bounded_pairing hz w')).le (op_mem_ker _ _ (T.bounded_mulMat hz h)
    (isCond_kills (Bounded.one.kronecker (T.bounded_pairing hz w'))) (fun y _ k => ?_)
    ((ker_right 𝒜 R T.chart d (T.bounded_pairing hz (w' + w))).ge ⟨op_mem_top .., op_mem _ _ _ (On.compl (on_ker ..) (by simpa)) m⟩))).2
  exact (bb.null k).congr (e.mono fun i e => by simp only [mulVec_mulVec]; exact congrArg (· *ᵥ y i) e.symm)

theorem act_tens (R' : Chart κ) (d') (r : Disjoint R.sites R'.sites) {f'} (h : IsPolyMatrix z w f) (k : IsPolyMatrix z w' f') :
    T.act z R d f * T.act z R' d' f' = T.act z (R.tens R' r) (by simp [d, d']) fun i => f i ⊗ₖ f' i := by
  classical
  have D : Disjoint (R.tens R' r).sites T.chart.sites := by simp [d, d']
  have b := T.bounded_mulMat hz h
  have b' := T.bounded_mulMat hz k
  have z0 (i p q) : T.scalar z (i := i) 0 p q = 0 := by simp [scalar]
  have u (i p q) : T.mulMat z (i := i) (f i ⊗ₖ (1 : Matrix (κ i) (κ i) _)) p q =
      (1 : Matrix (κ i) (κ i) F) p.1.2 q.1.2 * T.mulMat z (f i) (p.1.1, p.2) (q.1.1, q.2) := by
    by_cases e : p.1.2 = q.1.2 <;> simp [mulMat_apply, one_apply, e, z0]
  have v (i p q) : T.mulMat z (i := i) ((1 : Matrix (ι i) (ι i) _) ⊗ₖ f' i) p q =
      (1 : Matrix (ι i) (ι i) F) p.1.1 q.1.1 * T.mulMat z (f' i) (p.1.2, p.2) (q.1.2, q.2) := by
    by_cases e : p.1.1 = q.1.1 <;> simp [mulMat_apply, one_apply, e, z0]
  have bu := (Bounded.one (α := κ)).kronecker b
  have bv := (Bounded.one (α := ι)).kronecker b'
  let s (i) : κ i × ι i × T.Jet i ≃ (ι i × κ i) × T.Jet i := (Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).prodCongr (.refl _))
  have x := op_renumber (𝒜 := 𝒜) (R := (R.tens R' r).tens _ D) (R' := R'.tens (R.tens _ d) (by simp [r.symm, d'])) s
    (fun _ => (Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).prodCongr (.refl _))) (by simp [Finset.union_left_comm])
    (fun i u c s _ => by
      have : s ∈ R.sites → s ∉ R'.sites := (Finset.disjoint_left.1 r ·)
      simp only [Chart.tens, Finset.piecewise, Finset.mem_union]; split_ifs <;> first | rfl | tauto)
    (a := fun i => T.mulMat z (f i ⊗ₖ 1)) (b := fun i => (1 : Matrix (κ i) (κ i) F) ⊗ₖ T.mulMat z (f i)) fun i _ _ => u ..
  have y := op_renumber (𝒜 := 𝒜) (R := (R.tens R' r).tens _ D) (R' := R.tens (R'.tens _ d') (by simp [r, d])) (fun _ => (Equiv.prodAssoc ..).symm)
    (fun _ => (Equiv.prodAssoc ..).symm) (by simp)
    (fun i u c s _ => by
      simp only [Chart.tens, Finset.piecewise, Finset.mem_union]; split_ifs <;> first | rfl | tauto)
    (a := fun i => T.mulMat z (1 ⊗ₖ f' i)) (b := fun i => (1 : Matrix (ι i) (ι i) F) ⊗ₖ T.mulMat z (f' i)) fun i _ _ => v ..
  have e := congr($x * $y)
  rw [← op_mul _ ((R.tens R' r).tens _ D) ((bu.submatrix (s · |>.symm) (s · |>.symm)).congr (.of_forall fun i => (Matrix.ext (u i)).symm))
    ((bv.submatrix (fun _ => Equiv.prodAssoc ..) fun _ => Equiv.prodAssoc ..).congr (.of_forall fun i => (Matrix.ext (v i)).symm)),
    op_kronecker _ _ _ _ .one b, op_kronecker _ _ _ _ .one b', ← mul_assoc, mul_assoc (𝒜.op R' _), ← act, act_op_one, act,
    op_comm _ R' _ (by simp [r.symm, d']), mul_assoc, ← T.act_one_eq (z := z) R' d'] at e
  simp only [act, mulMat_one, ← op_mul _ _ .one b', ← mulMat_mul, ← mul_kronecker_mul, one_mul, mul_one] at e
  exact e

theorem act_comm (R' : Chart κ) (d') (r : Disjoint R.sites R'.sites) {f'} (h : IsPolyMatrix z w f) (k : IsPolyMatrix z w' f') :
    Commute (T.act z R d f) (T.act z R' d' f') := by
  rw [commute_iff_eq, T.act_tens hz R d R' d' r h k, T.act_tens hz R' d' R d r.symm k h]
  refine op_renumber (fun _ => (Equiv.prodComm ..).prodCongr (.refl _)) (fun _ => (Equiv.prodComm ..).prodCongr (.refl _))
    (by simp [Finset.union_left_comm]) (fun i u c s _ => ?_) fun i u v => congrArg (T.scalar z · u.2 v.2) (mul_comm ..)
  have : s ∈ R.sites → s ∉ R'.sites := (Finset.disjoint_left.1 r ·)
  simp only [Chart.tens, Finset.piecewise, Finset.mem_union]; split_ifs <;> first | rfl | tauto

end SteinbergRankThree.Separation.JetDual
