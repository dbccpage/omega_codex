import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.Newton

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Samp Points Finset
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {F Z : Samp K.Res Q.P} {M : Samp K Q.P} {X : Sys (Fun K)} {U U' : Set Lattices.Lat} {p : ℝ × ℝ} {a x r α β α' β' ε δ Λ : ℝ}
  {C : Type} {c : Lattices.Lat → C} {t t' : Multiset Member}

theorem rect_mono (h : Q.HasRect F x U a p α β δ) (l : α' ≤ α) (l' : β' ≤ β) (e : δ ≤ ε) (a0 : 0 ≤ a) : Q.HasRect F x U a p α' β' ε :=
  h.imp fun _ h => ⟨h.1.trans e, h.2.mono (by gcongr) (by gcongr)⟩

theorem rect_mul (h : Q.HasRect F x U a p α β ε) (h' : Q.HasRect Z r U a p α' β' δ) : Q.HasRect (F * Z) (x * r) U a p (α + α') (β + β') (ε + δ) := by
  obtain ⟨⟨η, s, h⟩, η', s', h'⟩ := And.intro h h'
  exact ⟨η + η', by linarith, (h.mul h').mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

theorem rect_subset (h : Q.HasRect F x U a p α β ε) (i : U' ⊆ U) : Q.HasRect F x U' a p α β ε := by
  obtain ⟨e, small, k, Y, s, c, k', Z, s', c', g⟩ := h
  have ⟨m0, m0', e0⟩ := And.intro (Q.above U).mass_nonneg (And.intro (Q.above U').mass_nonneg g.nonneg)
  have le (φ) (b : Bdd φ) (p : ∀ z, 0 ≤ φ z) : Q.above U' φ ≤ (Q.above U').mass / (Q.above U').mass * Q.above U φ := by
    obtain z | z := eq_or_ne (Q.above U').mass 0
    · have ⟨B, k⟩ := b
      exact ((Q.above U').mono fun z => (le_abs_self _).trans (k z)).trans (by rw [Weight.const, z]; simp)
    · rw [div_self z, one_mul]; exact Q.w.restrict_le_restrict (Set.preimage_mono i) φ b p
  have rank {F : Samp K.Res Q.P} {x} (k : F.RankLE (Q.above U) x) : F.RankLE (Q.above U') x :=
    le_antisymm ((le _ (by fun_prop) fun _ => posPart_nonneg _).trans (mul_eq_zero_of_right _ k).le) (surplus_nonneg ..)
  refine ⟨e * (Q.above U).mass / (Q.above U').mass, ?_, rank k, Y, s, (c.of_weight le).mono le_rfl (le_of_eq ?_), rank k', Z, s',
    (c'.of_weight le).mono le_rfl (le_of_eq ?_), g.pos, by positivity, rank g.rankLE, (le _ (by fun_prop) fun _ => posPart_nonneg _).trans ?_⟩
  · linear_combination small + e * (Q.above U).mass * div_self_le_one (Q.above U').mass
  iterate 2 simp only [(hasRank_block ..).mean_eq]; ring
  exact (mul_le_mul_of_nonneg_left g.shortfall_le (by positivity)).trans_eq (by ring)

theorem rect_zero (g : F.Generates Q.w x ε) : Q.HasRect F x U a p 0 0 ε := rect_subset ⟨ε, by simp [Quadrics.above],
  by simpa [Quadrics.above] using (g.hasCut (V := Q.blockFibre p a 0) (by simp)).hasDoubleCut (V' := Q.blockFibre p 0 a) (by simp)⟩ U.subset_univ

variable (Q c) in
abbrev cell (i : C) : Weight Q.P := Q.above (c ⁻¹' {i})

variable (Q c) in
def Separator (t : Multiset Member) (ε : ℝ) (i : C) : Prop := ∃ J : Samp K.Res Q.P, J.IsSub ((Q.plain t).map red) ∧
  (Q.w fun z => |2 ^ t.card * J.rank z - (c ⁻¹' {i}).indicator 1 (Q.plane z)|) ≤ ε

theorem Separator.mono {i} (h : Separator Q c t δ i) (l : t ≤ t') (e : δ ≤ ε) : Separator Q c t' ε i := by
  obtain ⟨u, rfl⟩ := exists_add_of_le l
  obtain ⟨J, s, h⟩ := h
  refine ⟨J * (Q.plain u).map red, by simpa using s.mul_right _, le_trans (le_of_eq ?_) (h.trans e)⟩
  congr! 4; simp [pow_add]; field_simp

theorem rank_members (Q : Quadrics S f) (t) : (sysOver S f (S.prod t)).rank = (1 / 2) ^ t.card := by
  rw [← (Q.isLattice_plain Q.w t).mean_rank Q.generic]
  simpa using (HasRank.of_forall (w := Q.w) fun _ => Q.rank_plain (s := t)).mean_eq

variable [Fintype C]

variable (Q) in
theorem exists_separator (m : ∀ i, MeasurableSet (c ⁻¹' {i})) (e : 0 < ε) : ∃ t, Member.total t ≤ Fintype.card C * ε ∧ ∀ i, Separator Q c t ε i := by
  choose t small h using fun i => Q.separate (m i) e
  refine ⟨∑ i, t i, le_trans (le_of_eq ?_) (by simpa using sum_le_sum (s := univ) fun i _ => small i), fun i =>
    Separator.mono (h i) (single_le_sum (by simp) (mem_univ i)) le_rfl⟩
  exact map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Member.size)) t univ

theorem sum_hull_le (h : ∀ i, Separator Q c t ε i) (k : Z.RankLE Q.w r) {μ : C → ℝ} {W : Weight Q.P} (p : ∀ i, 0 ≤ μ i) (l : ∀ i, (cell Q c i).scale (μ i) (p i) ≤ W) :
    (1 / 2) ^ t.card * (∑ i, Z.hull (cell Q c i) (μ i) - Fintype.card C * ε * r * ∑ i, μ i) ≤ ((Q.plain t).map red * Z).hull W 1 := by
  classical
  choose J s h using h
  have r0 : 0 ≤ r := by simpa using (Z.mean_rank_nonneg _).trans k.mean_le
  have main := mul_sum_hull_le_of_separate (s := univ) (Λ := 1) (fun i _ => l i) s Z ((1 / 2) ^ t.card)
  simp only [hull_scale, one_mul] at main
  rw [mul_sub, sub_le_iff_le_add, ← mul_assoc, mul_sum _ μ]
  refine main.trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  set φ := fun z => ∑ j, |2 ^ t.card * (J j).rank z - (c ⁻¹' {j}).indicator 1 (Q.plane z)|
  have : Bdd φ := .sum _ fun j => (Bdd.sub (by fun_prop) (((Bdd.const 1).indicator _).comp Q.plane)).abs
  have small : Q.w φ ≤ Fintype.card C * ε := by simpa [φ] using sum_le_sum (s := univ) fun i _ => h i
  rw [Weight.scale_apply, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left ((k.mean_mul_le (f := φ) fun _ => by positivity).trans (by gcongr)) (by positivity))) (p i)
  rw [← Q.w.const_mul, Weight.restrict_apply]
  refine Q.w.mono fun z => Set.indicator_apply_le' (fun (m : c (Q.plane z) = i) => ?_) fun _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (by simp))
  have e (u : ℝ) : (1 / 2 : ℝ) ^ t.card * (2 ^ t.card * u) = u := by simp
  rw [← mul_assoc, mul_sum, ← add_sum_erase _ _ (mem_univ i)]
  refine mul_le_mul_of_nonneg_right (add_le_add (max_le ?_ (by positivity)) (sum_le_sum fun j n => ?_)) (by simp)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity))
    simp [m, mul_sub]
  · simp [m, (ne_of_mem_erase n).symm, le_abs_self]

theorem sum_hull_le_hull (h : ∀ i, Separator Q c t ε i) (k : Z.RankLE Q.w r) (l : 0 ≤ Λ) :
    (1 / 2) ^ t.card * (∑ i, Z.hull (cell Q c i) Λ - Fintype.card C ^ 2 * ε * r * Λ) ≤ ((Q.plain t).map red * Z).hull Q.w Λ := by
  have := sum_hull_le h k (fun _ => l) (W := Q.w.scale Λ l) fun i φ b p => by simpa using mul_le_mul_of_nonneg_left (Q.w.restrict_le _ φ b p) l
  simp only [hull_scale, one_mul, sum_const, card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_hull_le_generic (h : ∀ i, Separator Q c t ε i) (l : Q.IsLattice Q.w X M) (x : 0 < X.rank) {μ : C → ℝ} (p : ∀ i, 0 ≤ μ i) :
    ∑ i, (M.map red).hull (cell Q c i) (μ i) - Fintype.card C * ε * X.rank * ∑ i, μ i ≤
      X.rank * (X * sysOver S f (S.prod t)).hull (Fun.const K).range (∑ i, μ i * (cell Q c i).mass) := by
  have k := sum_hull_le h ((l.hasRank Q.generic).map red).le p (W := ∑ i, (cell Q c i).scale _ (p i)) fun i φ b q => by
    rw [Weight.sum_apply]; exact single_le_sum (f := fun i => (cell Q c i).scale _ (p i) φ) (fun _ _ => Weight.nonneg _ q) (mem_univ i)
  have e := rank_members Q t
  have l := l.mul (Q.isLattice_plain Q.w t)
  have v : 0 ≤ ∑ i, μ i * (cell Q c i).mass := sum_nonneg fun i _ => mul_nonneg (p i) (Weight.mass_nonneg _)
  refine le_of_mul_le_mul_left (k.trans ?_) (by positivity)
  rw [← mul_assoc, ← e, mul_comm _ X.rank, ← Sys.rank_mul, ← l.hull_eq Q.generic (by rw [Sys.rank_mul, e]; positivity), ← Samp.map_mul, mul_comm _ M]
  refine (hull_map_le _ _ _).trans (le_hull_of_forall_isSub_for_cost fun L i => (i.cost_hull_le_of_isSub₂ _).trans (le_of_eq ?_))
  obtain ⟨Y, y, -⟩ := l.exists_sys_sub i
  simp only [Weight.sum_apply, Weight.scale_apply, ((y.hasRank Q.generic).restrict _).mean_eq, y.mean_rank Q.generic, one_mul, sum_mul, mul_assoc]

end RankTwoForms.Descent.Volumes
