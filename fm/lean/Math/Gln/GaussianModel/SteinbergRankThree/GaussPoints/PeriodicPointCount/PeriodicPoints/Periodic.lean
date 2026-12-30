import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.LatticeReturns
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FixedSpecialPoints

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open GaussianFoundations.Motives Filter Topology MeasureTheory Finset Special
open scoped MatrixGroups Pointwise

variable [Datum] {p : ℕ} [P : Fact p.Prime] {ι : Qbar →+* PadicAlgCl p} {s : Split ℚ_[p]} {n : ℕ}

variable (s) in
def conjMat (g : Gt) : Addr →+* M3 ℚ_[p] := s.mat.comp (MulSemiringAction.toRingHom _ Addr (ConjAct.toConjAct g.1))

theorem conjMat_apply (g x) : conjMat s g x = s.mat (g.1.1 * x * g.1⁻¹.1) := rfl

theorem conjMat_algebraMap (g r) : conjMat s g (algebraMap Scal _ r) = algebraMap _ _ (s.val r) := by
  rw [conjMat_apply, ← Algebra.commutes, Units.mul_inv_cancel_right, s.mat_algebraMap]

theorem eval₂_corner {g δ} (c : Commute (conjMat s g (addr δ)) (Matrix.single 0 0 1)) :
    (poly δ).eval₂ (s.val.comp (algebraMap E Scal)) (conjMat s g (addr δ) 0 0) = 0 := by
  rw [← det_eq_eval₂ _ _ (conjMat_algebraMap g)]
  simp [Matrix.det_fin_three, commute_single_iff.1 c]

theorem exists_periodic (e : ∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) {δ : Γ} (i : Inert δ.1.1) {u m : G}
    (c : Commute (s.slAt m).1 (Matrix.single 0 0 1)) (h : u * Γ.toG δ * u⁻¹ = m * (s.sl (Separation.slope p ^ n))⁻¹) :
    ∃ x : Special, δ.1.1 ∈ x.pt.field ∧ Periodic ι s n m⁻¹ (G.toGt u • x.point) := by
  have inv {m : G} (c : Commute (s.slAt m).1 (Matrix.single 0 0 1)) : Commute (s.slAt m⁻¹).1 (Matrix.single 0 0 1) :=
    Commute.units_inv_left (u := s.glAt m) c
  have k : Commute (conjMat s (G.toGt u) (addr δ.1.1)) (Matrix.single 0 0 1) := by
    show Commute (s.slAt (u * Γ.toG δ * u⁻¹)).1 _
    rw [h, map_mul]
    exact c.mul_left (inv (by rw [s.slAt_sl, val_slope_pow, commute_single_iff]; simp))
  obtain ⟨β, v, r⟩ := exists_root_eq ι embE (monic_poly δ.1.1).ne_zero (c := algebraMap ℚ_[p] _ (conjMat s (G.toGt u) (addr δ.1.1) 0 0)) (by
    rw [show ι.comp embE = (algebraMap ℚ_[p] _).comp (s.val.comp (algebraMap E Scal)) from RingHom.ext e, ← Polynomial.hom_eval₂, eval₂_corner k, map_zero])
  obtain ⟨x, ⟨a, d, rfl⟩, -⟩ := i.existsUnique_special r
  have f := d ▸ x.incl_mem a
  rw [← d] at i k v
  refine ⟨x, f, CMPoint.ordinary_of_generator i.1 k e v, inv c, ?_⟩
  rw [← mul_smul, ← map_mul, show _ * m⁻¹ * u = u * (Γ.toG δ)⁻¹ by rw [← eq_mul_inv_iff_mul_eq.1 h]; group, map_mul, mul_smul, smul_left_cancel_iff,
    map_inv, inv_smul_eq_iff, (smul_point_eq_iff (g := G.toGt (Γ.toG δ))).2 ⟨δ, f, rfl⟩]

theorem commute_of_ordinary {y : CMPoint} {z : G} (o : y.Ordinary ι s) (o' : (G.toGt z • y).Ordinary ι s) : Commute z (s.sl (Separation.slope p ^ n)) := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨a, i⟩ := x.exists_generator
  have k {g : Gt} (o : (g • x.point).Ordinary ι s) : ∃ c b₁ b₂ b₃ b₄, conjMat s g (addr (x.incl a)) = !![c, 0, 0; 0, b₁, b₂; 0, b₃, b₄] ∧
      ι (x.emb a) = algebraMap _ _ c ∧ (c - b₁) * (c - b₄) - b₂ * b₃ ≠ 0 := by
    obtain ⟨c, v⟩ := CMPoint.ordinary_iff.1 o a
    have d := derivative_ne_zero i.1 (eval₂_corner c)
    rw [← trace_eq_eval₂ _ _ (conjMat_algebraMap g)] at d
    rw [← conjMat_apply] at c v
    generalize conjMat s g _ = m at c v d ⊢
    rw [commute_single_iff] at c
    exact ⟨_, m 1 1, m 1 2, m 2 1, m 2 2, by simpa only [c] using m.eta_fin_three, v, by simpa [Matrix.adjugate_fin_three, Matrix.trace_fin_three, c] using d⟩
  rw [← mul_smul] at o'
  obtain ⟨c, b₁, b₂, b₃, b₄, e, v, d⟩ := k o
  obtain ⟨c', a₁, a₂, a₃, a₄, e', v', d'⟩ := k o'
  obtain rfl := RingHom.injective _ (v.symm.trans v')
  have r : conjMat s (G.toGt z * g) (addr (x.incl a)) * (s.slAt z).1 = (s.slAt z).1 * conjMat s g (addr (x.incl a)) := by
    simp only [conjMat_apply, s.val_slAt, ← map_mul]; congr 1; simp [mul_assoc]
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, s.conj_sl]
  refine congrArg _ (mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_))
  simp only [Matrix.SpecialLinearGroup.coe_mul, val_slope_pow]
  generalize (s.slAt z).1 = m at r ⊢
  rw [e, e', ← Matrix.ext_iff] at r
  have r := And.intro (r 0 1) (And.intro (r 0 2) (And.intro (r 1 0) (r 2 0)))
  simp [Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul] at r
  have : m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 1 0 = 0 ∧ m 2 0 = 0 := by clear * - r d d'; grind
  rw [m.eta_fin_three]; simp [this, mul_comm]

theorem exists_injOn {F : Set Γ} (f : F.Finite) : ∃ N, ∀ (t : Finset Γ) (x : Γ → Special), (∀ δ ∈ t, δ.1.1 ∈ (x δ).pt.field) →
    (∀ δ ∈ t, ∀ δ' ∈ t, x δ = x δ' → δ * δ'⁻¹ ∈ F) → ∃ t' ⊆ t, Set.InjOn x t' ∧ #t ≤ #t' + N := by
  classical
  lift F to Finset Γ using f
  obtain ⟨X, m⟩ := ((F.erase 1).finite_toSet.biUnion fun γ m => finite_mem_field (mt Γ.eq_one_of_mem_bot (ne_of_mem_erase m))).exists_finset
  refine ⟨#F * #X, fun t x a b => ⟨{δ ∈ t | x δ ∉ X}, filter_subset .., fun δ h δ' h' e => ?_, ?_⟩⟩
  · simp only [mem_coe, mem_filter] at h h'
    refine by_contra fun n => h.2 ((m _).2 (Set.mem_biUnion (mem_erase.2 ⟨mt mul_inv_eq_one.1 n, b δ h.1 δ' h'.1 e⟩) ?_))
    exact (x δ).smul_eq_iff.1 (mul_mem (s := MulAction.stabilizer Dˣ (x δ)) ((x δ).smul_eq_iff.2 (a δ h.1)) (inv_mem ((x δ).smul_eq_iff.2 (e ▸ a δ' h'.1))))
  rw [← t.card_filter_add_card_filter_not (x · ∈ X), add_comm, add_le_add_iff_left]
  refine card_le_mul_card_image_of_maps_to (f := x) (by simp) _ fun y _ => ?_
  obtain e | ⟨δ', h⟩ := eq_empty_or_nonempty {δ ∈ {δ ∈ t | x δ ∈ X} | x δ = y}
  · simp [e]
  refine card_le_card_of_injOn (· * δ'⁻¹) (fun δ k => ?_) (mul_left_injective _).injOn
  simp only [mem_coe, mem_filter] at h k
  exact b δ k.1.1 δ' h.1.1 (k.2.trans h.2.symm)

variable (ι s) in
def Weighs (I : Set SL(3, ℚ_[ℓ])) (O : Set G) (f : G → ℝ) (A : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∃ (t : Finset Γ) (x : Γ → Special) (u γ : Γ → G), Set.InjOn x t ∧
  (∀ δ ∈ t, x δ ∈ fixedBy I ∧ u δ ∈ O ∧ Periodic ι s n (γ δ) (G.toGt (u δ) • (x δ).point) ∧ 0 < f (γ δ)) ∧ A * p ^ (6 * n) ≤ ∑ δ ∈ t, f (γ δ)

theorem weighs (e : ∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) {I} (i : IsInertCompactOpen I) {Θ f : G → ℝ} (b : Bump Θ) {j} (h : Within s Θ j)
    {J : Set SL(3, ℚ_[p])} (o : IsOpen J) (int : J ⊆ integers p) (big : ∀ w ∈ tsupport Θ, s.slAt w ∈ cell J)
    (le : ∀ w, ∀ c ∈ J, ∀ d ∈ J, Θ w ≤ f ((s.sl c)⁻¹ * w * s.sl d)⁻¹) {T W O : Set G} (t : IsCompact T) (c : IsCompact W)
    (w : ∀ g ∈ T, ∀ k ∈ integers p, g * s.sl k ∈ W) (v : 0 < volume.real T) (mem : ∀ g ∈ T, ∀ c ∈ J, (g * s.sl c)⁻¹ ∈ O) {A : ℝ}
    (lt : A * (p ^ (2 * j) * volume.real W / volume.real T) < (∫ g, Θ g) * (volume.real I / volume.real Γ.domain)) : Weighs ι s I O f A := by
  classical
  obtain neg | pos := le_total A 0
  · exact .of_forall fun n => ⟨∅, Classical.ofNonempty, 1, 1, by simp, by simp, mul_nonpos_of_nonpos_of_nonneg neg (by positivity)⟩
  obtain ⟨B, more, lt⟩ := (((continuous_mul_const _).tendsto A).eventually_lt_const lt).exists_gt
  have K := isCompact_integers.image s.continuous_sl
  have C := ((t.mul b.compact).mul K).mul c.inv
  obtain ⟨N, inj⟩ := exists_injOn (Γ.finite (C.mul C.inv) (i.isCompact.mul i.isCompact.inv))
  obtain ⟨z, top⟩ := b.continuous.exists_forall_ge_of_hasCompactSupport b.compact
  filter_upwards [exists_mul_pow_le_sum i b h t c w v (pos.trans more.le) lt, closing o (b.compact.isCompact.image s.continuous_slAt) (Set.image_subset_iff.2 big),
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (n := 6) (Nat.one_lt_cast.2 P.out.one_lt) (by simp))).const_mul_atTop
      (sub_pos.2 more)).eventually_ge_atTop (N * Θ z)] with n ⟨t, g, m, sum⟩ close large
  obtain ⟨r, R⟩ : ∃ r : Γ → G, ∀ δ, (g δ)⁻¹ * Γ.toG δ * g δ * s.sl (Separation.slope p ^ n) = r δ := ⟨_, fun _ => rfl⟩
  simp only [R] at m sum
  choose! c cJ d dJ swap levi using fun δ (h : δ ∈ t) => close _ ⟨_, subset_tsupport Θ (m δ h).2.2, rfl⟩
  replace swap (δ) (h : δ ∈ t) : s.sl (d δ) = (s.sl (Separation.slope p ^ n))⁻¹ * (s.sl (c δ) * s.sl (Separation.slope p ^ n)) := by
    rw [← map_mul, swap δ h, map_mul, inv_mul_cancel_left]
  choose! x fix per using fun δ (h : δ ∈ t) => exists_periodic e (i.inert (m δ h).1) (n := n) (u := (g δ * s.sl (c δ))⁻¹)
    (m := (s.sl (c δ))⁻¹ * r δ * s.sl (d δ)) (by simpa only [map_mul, map_inv, s.slAt_sl] using levi δ h) (by rw [swap δ h, ← R]; group)
  obtain ⟨t', sub, inj, card⟩ := inj t x fix fun δ h δ' h' eq => by
    refine ⟨?_, Γ.toSL.map_mul_inv .. ▸ Set.mul_mem_mul (m δ h).1 (Set.inv_mem_inv.2 (m δ' h').1)⟩
    have k (δ) (h : δ ∈ t) := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (m δ h).2.1 (subset_tsupport Θ (m δ h).2.2))
      (Set.mem_image_of_mem s.sl (int (dJ δ h)))) (Set.inv_mem_inv.2 (w _ (m δ h).2.1 _ (int (cJ δ h))))
    have comm := commute_of_ordinary (n := n) (z := (g δ * s.sl (c δ))⁻¹ * (g δ' * s.sl (c δ'))) (per δ' h').ordinary (by
      rw [← mul_smul, ← map_mul, mul_inv_cancel_right, ← eq]; exact (per δ h).ordinary)
    convert Set.mul_mem_mul (k δ h) (Set.inv_mem_inv.2 (k δ' h')) using 1
    rw [swap δ h, swap δ' h', ← R, ← R, map_mul_inv]
    convert congrArg (Γ.toG δ * g δ * s.sl (c δ) * · * (Γ.toG δ' * g δ' * s.sl (c δ'))⁻¹) comm.symm.mul_inv_cancel.symm using 1 <;> group
  refine ⟨t', x, fun δ => (g δ * s.sl (c δ))⁻¹, fun δ => ((s.sl (c δ))⁻¹ * r δ * s.sl (d δ))⁻¹, inj, fun δ h => ?_, ?_⟩
  · replace h := sub h
    exact ⟨⟨δ, (m δ h).1, fix δ h⟩, mem _ (m δ h).2.1 _ (cJ δ h), per δ h, ((b.nonneg _).lt_of_ne' (m δ h).2.2).trans_le (le _ _ (cJ δ h) _ (dJ δ h))⟩
  refine le_trans ?_ (sum_le_sum fun δ h => le _ _ (cJ δ (sub h)) _ (dJ δ (sub h)))
  have := (sum_le_card_nsmul (t \ t') _ _ fun δ _ => top (r δ)).trans
    (nsmul_le_nsmul_left (m := N) (b.nonneg z) (by rw [card_sdiff_of_subset sub]; omega))
  rw [nsmul_eq_mul, sum_sdiff_eq_sub sub] at this
  rw [← pow_mul] at large
  linarith

end SteinbergRankThree.Gauss.Count.Points
