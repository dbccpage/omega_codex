import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Runge

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {f : Pt n → Cl} {s : Stage} {C : ℝ≥0} {k : ℝ}

theorem _root_.SteinbergForms.Leaf.vertical_log (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖Roots.log z.base‖₊ := by
  refine (Vertical.of_leading (f := fun z : Pt n => Roots.sharp Roots.unity (Roots.fn z.base)) (fun Y y => ⟨_, Roots.blur_lt_one Roots.unity_ne, fun ε e => ?_⟩) q).congr
    fun z _ => by rw [Roots.nnnorm_sharp, Roots.leg_unity]
  have o := Roots.unity_ne (K := ℂ_[ℓ]); generalize (Roots.unity : Roots ℂ_[ℓ]) = u at o
  obtain ⟨g, G, d, ⟨s, D⟩, j, H⟩ := (Family.const (A := analytic Y) (Y := Y) u).approx (norm_pos_iff.2 o) (fun _ _ => le_rfl) (f := fun z => Roots.fn z.base)
    (Algebra.subset_adjoin ⟨_, y.1.family_base, rfl⟩) e
  refine ⟨g * d⁻¹, (analytic Y).mul_mem G ⟨s, D.inv (pow_pos (nnnorm_pos.2 o) j) fun z m => NNReal.coe_le_coe.1 (by simp [(H z m).1])⟩, fun z m => ?_⟩
  rw [← nnnorm_neg]; simpa [div_eq_mul_inv] using (H z m).2

variable (L f k) in
def root : L.End := L.mul fun i => f ^ ⌈σ.N i / k⌉₊

omit [NeZero n] in
private theorem root_le (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) {r : ℝ≥0} (l : 1 < r) : ∀ᶠ i in σ.𝒰, ∀ z, ‖(f ^ ⌈σ.N i / k⌉₊) z‖₊ ≤ (r * ‖f z‖₊ ^ k⁻¹) ^ σ.N i := by
  filter_upwards [σ.tendsto_N.eventually ((tendsto_pow_atTop_atTop_of_one_lt l).eventually_ge_atTop (max 1 C))] with i h z
  have o : 0 ≤ σ.N i / k := by positivity
  have u := sub_nonneg.2 (Nat.le_ceil (σ.N i / k))
  rw [Pi.pow_apply, nnnorm_pow, ← NNReal.rpow_natCast, ← sub_add_cancel (⌈_⌉₊ : ℝ) (σ.N i / k), NNReal.rpow_add_of_nonneg _ u o, mul_pow, ← NNReal.rpow_mul_natCast, inv_mul_eq_div]
  refine mul_le_mul_left ((NNReal.rpow_le_rpow ((b z).trans (le_max_right 1 C)) u).trans ((NNReal.rpow_le_rpow_of_exponent_le le_sup_left ?_).trans ((NNReal.rpow_one _).trans_le h))) _
  linarith [Nat.ceil_lt_add_one o]

omit [NeZero n] in
theorem isRow_root (m : f ∈ s.fns n) (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) : IsRow s fun (i : σ) (_ : Unit) => f ^ ⌈σ.N i / k⌉₊ :=
  ⟨.of_forall fun _ _ => pow_mem m _, 2 * C ^ k⁻¹, (root_le b p one_lt_two).mono fun i h _ z => by grw [h, b]⟩

omit [NeZero n] in
theorem Fun.IsBoundedByPow.root {φ : L.Fun} {Z Y w} (h : φ.IsBoundedByPow Z Y w) (m : f ∈ s.fns n) (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) :
    (L.root f k φ).IsBoundedByPow Z Y fun z => ‖f z‖₊ ^ k⁻¹ * w z := .of_forall_pos fun ε e => by
  obtain ⟨D, l⟩ := φ.exists_le
  obtain ⟨δ, d, o⟩ := exists_pos_mul_lt e (C ^ k⁻¹ * D)
  refine ((h.inf (l.mono le_top le_top fun _ _ => le_rfl)).mul (isRow_root m b p) ((root_le b p (lt_add_of_pos_right 1 d)).mono fun _ h z _ => h z)).mono (by simp) le_rfl fun z _ => ?_
  rw [Pi.mul_apply, mul_assoc, one_add_mul, Pi.inf_apply]; exact add_le_add (by grw [min_le_left]) (by grw [min_le_right, b, mul_comm, o])

variable (L) in
theorem exists_bump (three : 3 ≤ n) (m : f ∈ s.fns n) (b : ∀ z, ‖f z‖₊ ≤ C) (p : 0 < k) (supp : Bounded f.support) : ∃ B, Bounded B ∧
    ∀ (A : Annulus) W c c' μ (v w u : Pt n → ℝ≥0), 0 < c → c < c' → 0 < μ → (∀ k, ∃ l, (k, l) ∈ W) → IsPeriod (A.zone 0 W c) u → Above (A.zone 0 W c) u →
      (∀ z ∈ A.zone 0 W c, v z * w z ≤ u z) →
      (∀ Ω ⊆ A.zone 0 W c, Affinoid Ω → ∃ t : Finset (Set (Pt n)), Ω ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ (Analytic V f ∨ ∀ z ∈ V, ‖f z‖₊ ≤ v z ^ k)) →
      ∃ θ₀, ∀ T : L.Fun, T.IsSection (A.zone 0 W c ∩ B) θ₀ → T.IsBoundedByPow .univ (A.zone 0 W c ∩ B) w → ∀ Z Y, MeasurableSet Z → Bounded Y → Y ⊆ A.zone μ W c' → ∀ θ : ℝ, ∀ ε > 0,
        ∃ (x : Bop K) (S : L.Fun), Shrinks x ε ∧ S.IsSection Y θ ∧ (op x • L.only Z (L.root f k T)).HasSeries Y u S := by
  have ⟨r, l, d, d0, bd⟩ := supp
  obtain ⟨⟨q, rq, q1⟩, j, -, jd⟩ := And.intro (exists_negPower_between (Real.toNNReal_lt_one.2 l)) (exists_negPower_between (a := 0) (b := ⟨d, d0.le⟩) d0)
  have v₁ : Vertical fun z : Pt n => max (pw (q + 1 : ℚ)) ‖z.entry‖₊ := (Runge.vertical_apart (.torsion Cl 0) (q + 1)).congr fun z _ => by
    rw [show (Shtuka.torsion Cl 0 : Pt n).entry = 0 from funext₂ fun _ _ => zero_smul ℚ_[ℓ] _, sub_zero]
  have v₂ := vertical_log (n := n) (j + 1)
  let B := {z : Pt n | ‖z.entry‖₊ ≤ pw q} ∩ {z | pw j ≤ ‖Roots.log z.base‖₊}
  have int {z} (h : f z ≠ 0) : ‖z.entry‖₊ < pw q ∧ pw j < ‖Roots.log z.base‖₊ := ⟨lt_of_le_of_lt ((bd z h).1.trans r.le_coe_toNNReal) rq, jd.trans_le (bd z h).2⟩
  refine ⟨B, ⟨_, q1, _, negPower_pos j, fun _ => id⟩, fun A W c c' μ v w u c0 cc μ0 sides per ⟨a, a0, low⟩ le cov => ?_⟩
  obtain ⟨δ, d, o⟩ := exists_pos_mul_lt a0 (C ^ k⁻¹)
  obtain ⟨t, l⟩ := exists_nat_negPower_le d
  refine ⟨t, fun T sec up Z Y mZ bY iY θ ε e => ?_⟩
  have zero : (L.root f k T).IsBoundedByPow .univ f.supportᶜ 0 := (T.exists_le.choose_spec.root m b p).mono le_top le_top fun z h => by simp [not_not.1 h, p.ne']
  refine hartogs three c0 cc μ0 sides per ⟨a, a0, low⟩ ⟨_, supp, zero.only mZ⟩
    (.only (.cover (s := univ) (V := ![B, {z | pw q ≤ ‖z.entry‖₊}, {z | ‖Roots.log z.base‖₊ ≤ pw j}]) fun z _ => ?_) mZ) bY iY θ e
  obtain x | x := le_total (pw q) ‖z.entry‖₊
  · exact ⟨1, mem_univ _, x, by simpa [zero_lt_one.not_ge] using (Vertical.pw q).special v₁, (zero.of_zero le_rfl fun _ m h => (int h).1.not_ge m.2).near.locally⟩
  obtain y | y := le_total ‖Roots.log z.base‖₊ (pw j)
  · exact ⟨2, mem_univ _, y, by simpa using v₂.special (.pw j), (zero.of_zero le_rfl fun _ m h => (int h).2.not_ge m.2).near.locally⟩
  refine ⟨0, mem_univ _, ⟨x, y⟩, by simpa [zero_lt_one.not_ge] using (v₁.special (.pw q)).inter ((Vertical.pw j).special v₂), fun Ω i aff => ?_⟩
  obtain ⟨t, c, H⟩ := cov Ω (i.trans Set.inter_subset_left) aff
  refine cover_bind c fun V x => ⟨{Ω ∩ V}, by simp, fun _ h => mem_singleton.1 h ▸ ⟨aff.inter (H V x).1, ?_⟩⟩
  obtain ⟨s', an⟩ | sm := (H V x).2; swap
  · exact ((up.root m b p).mono le_top (Set.inter_subset_left.trans i) fun z h => (mul_le_mul_left ((NNReal.rpow_inv_le_iff p).2 (sm z h.2)) _).trans (le z (i h.1).1)).near
  obtain ⟨χ, X, N⟩ := sec.near Ω i aff
  exact ⟨L.root f k χ, (X.subset Set.inter_subset_left).mul (isRow_root (Stage.functions_mono le_sup_left m) b p)
    (.of_forall fun _ => ((an.mono le_sup_right).subset Set.inter_subset_right).pow _),
    map_sub (L.root f k) .. ▸ (N.root m b p).mono le_top Set.inter_subset_left fun z h => by grw [b, l, o, low z (i h.1).1]⟩

end SteinbergForms.Leaf.Setting
