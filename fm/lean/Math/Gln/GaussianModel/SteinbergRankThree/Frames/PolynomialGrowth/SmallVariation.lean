import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Generators
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Equicontinuity

namespace SteinbergRankThree
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Finset

variable {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] [IsRich K'] {H : HaarGroup} {P P' : Type} [MulAction H P] [MulAction H P']
  {S : Surface K H P} {S' : Surface K' H P'} {e : S.Ext S'} {v : S'.Var} {w μ c : ℝ} {α β : Profile H} {R Z : Set Site}

theorem plateau_inGraphs (α : Profile H) {t δ : ℝ} (p : 0 ≤ t) (l : t < δ) : ∀ᶠ β in plateau H t, InGraphs α β (α.lower δ) := by
  filter_upwards [plateau_bounds, plateau_support (inv_mem_nhds_one H (α.inside_lower (sub_pos.2 l)).eventually_about)] with β b s u g x y
  have h := Divisor.le_def.1 (Divisor.Inside.le (s (subset_tsupport β x.ne'))) (g * u⁻¹)
  have := b.2 u
  rw [Divisor.about_group_apply, mul_inv_cancel_right] at h
  rw [Divisor.lower_apply] at h y ⊢
  grind

theorem Surface.Var.acts_mix_sorted (b : S'.IsCell β) {n : ℕ} {Q : Maass.Partition K' (Fin n)} (k : Q.In v.const.toClass) {X : ℕ → K'.Sub Unit}
    (x : ∀ j, v.field (X j)) (h : ∀ j, v.acts β (X j) (X j) ≤ c) :
    v.acts β (Q.mix fun k => sorted X n (k + 1)) (Q.mix fun k => sorted X n (k + 1)) ≤ n * c := by
  let f (A : K'.Sub Unit) := v.acts β A A
  have a (k) : v.field (sorted X n k) := sorted_induction (v.field ·) v.field.top v.field.bot v.field.sup v.field.inf (fun j _ => x j) k
  have q (j) : v.const ((Q j).pow Unit) := v.const.pow (k j)
  have m (j : Fin n) := v.field.inf (a (j + 1)) (v.const_le (q j))
  have sub {A B} (a : v.field A) (c : v.field B) : f (A ⊔ B) + f (A ⊓ B) ≤ f A + f B := v.acts_sup_add_inf b a c A B
  have zero {A} (a : v.const A) : f A = 0 := (v.acts_const_left b (v.const_le a) a).trans (by simp)
  have add (s : Finset (Fin n)) : f (s.sup fun j => sorted X n (j + 1) ⊓ (Q j).pow Unit) ≤ ∑ j ∈ s, f (sorted X n (j + 1)) := by
    induction s using cons_induction with
    | empty => exact (zero (Class.bot _)).le
    | cons j s _ h =>
      rw [sup_cons, sum_cons]
      refine ((le_add_of_nonneg_right (v.acts_nonneg ..)).trans (sub (m j) (v.field.finsetSup fun j _ => m j))).trans (add_le_add ?_ h)
      exact ((le_add_of_nonneg_left (v.acts_nonneg ..)).trans (sub (a _) (v.const_le (q j)))).trans (by rw [zero (q j), add_zero])
  refine (add _).trans ?_
  rw [← sum_range fun j => f (sorted X n (j + 1))]
  exact (sum_sorted_le (v.field ·) f (Class.sup _) (Class.inf _) sub fun j _ => x j).trans ((sum_le_sum fun j _ => h j).trans (by simp))

namespace Surface.Ext.Under
variable [Datum] (u : e.Under v) (p : Coordinates.Pattern K) (z : Z.Countable) (r : R.Countable) (d : Disjoint Z R) (l : p.label.In (On R))
include u z r d l

theorem exists_sorted_acts {I : P → K.Sub Unit} (h : S.Built w α I μ) (n : ℕ) [NeZero n] :
    ∃ B A, e.HasValue v B A ∧ (∀ x, dist (B x) (p.label.integral (shadow Z (.ind (I x)))) ≤ √(n : ℝ)⁻¹) ∧
      ∀ {β φ θ}, S'.IsCell β → φ ≤ α → InGraphs α β φ → 0 ≤ θ → (1 - θ) * α.area ≤ φ.area → v.acts β A A ≤ n * (θ * μ) := by
  obtain ⟨U, c, o⟩ := Site.exists_large h.eventually_on
  obtain ⟨g, k, f⟩ := exists_copies ℕ z (c.mono (Set.sdiff_subset (t := Z))) r Set.disjoint_sdiff_right
  replace o (x) : On (Z ∪ U \ Z) (I x) := On.mono (o x) (by simp)
  have off (x j) : On Rᶜ (perm (g j) (I x)) := On.mono (On.image (o x) (g j)) <| by
    rw [Set.image_union, Site.image_of_fix (k.fix j)]; exact Set.union_subset d.subset_compl_right (f j).subset_compl_left
  obtain ⟨A, i, b⟩ := h.exists_value u
  refine ⟨_, _, u.hasValue_mix (p.slots n) fun k => u.hasValue_sorted (fun j => i.copy (g j)) n (k + 1), fun x => p.dist_mix_sorted k (o x) l d (off x) n,
    fun {β φ θ} s t q pθ a => Var.acts_mix_sorted s (fun _ => u.const ⟨_, trivial, rfl⟩) (fun _ => (i.copy _).field) fun j => ?_⟩
  refine (((b (v.jetGauge w β) (2 * θ) (by positivity) fun T m f j => (j ▸ v.jetGauge_K m f q t).mono ?_).copy _).mono (mul_assoc ..).le).acts_le s
  nlinarith [T.unit_pos]

theorem holderClass {B : P → K.Sub Unit} {A} (a : e.HasValue v B A) (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (α : Profile H) (I : _),
    (1 - ε ^ 3) * α.area ≤ (α.lower (ε ^ 12)).area ∧ S.Built w α I μ ∧ ∀ᶠ x in S.generic, dist (p.label.integral (shadow Z (.ind (I x)))) (B x) ≤ ε) :
    v.holderClass 13 A := by
  refine ⟨a.field, 4 + 2 * μ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε ⟨α, I, t, b, c⟩ ⟨q, one⟩
  have large : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ q.le one.le)
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, (ε ^ 2)⁻¹ ≤ n ∧ n ≤ 2 * (ε ^ 2)⁻¹ := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.1 (mod_cast large.trans lo)⟩
  have root : √(n : ℝ)⁻¹ ≤ ε := Real.sqrt_le_iff.2 ⟨q.le, inv_le_of_inv_le₀ (by positivity) lo⟩
  obtain ⟨B', A', i, j, k⟩ := u.exists_sorted_acts p z r d l b n
  have near := i.dist_le a (c.mono fun x c => (dist_triangle ..).trans (add_le_add ((j x).trans root) c))
  filter_upwards [Var.plateau_cell S' _, plateau_inGraphs α (pow_pos q 13).le (pow_lt_pow_right_of_lt_one₀ q one (Nat.lt_succ_self 12))] with β s g
  have k := k s (α.lower_le_self _) g (pow_pos q 3).le t
  have := b.nonneg
  have m : n * (ε ^ 3 * μ) ≤ 2 * μ * ε := by grw [hi]; apply le_of_eq; field_simp
  linarith [(abs_le.1 (v.abs_acts_sub_le s i.field a.field A' A)).1]

end Surface.Ext.Under
end SteinbergRankThree
