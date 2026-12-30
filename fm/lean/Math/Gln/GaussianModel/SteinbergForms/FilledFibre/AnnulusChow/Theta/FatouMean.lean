import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.GenericPointColumns
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Rim)
open Weight (IsLoeb)

section
variable {I : Type} {P : I → Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {f : ℕ → (∀ i, P i) → ℝ} {C : ℝ}

theorem exists_limsup (h : ∀ n, IsLoeb 𝒰 w (f n)) (b : ∀ n x, |f n x| ≤ C) : ∃ G, IsLoeb 𝒰 w G ∧ (∀ x, |G x| ≤ C) ∧ (∀ x c, (∀ᶠ n in atTop, f n x ≤ c) → G x ≤ c) ∧
    (∀ x c, (∀ᶠ n in atTop, c ≤ f n x) → c ≤ G x) ∧ ∀ c > Weight.ulim 𝒰 w G, ∀ᶠ n in atTop, Weight.ulim 𝒰 w (f n) ≤ c := by
  let g (n x) := ⨆ k, f (k + n) x
  have le {n k} (l : n ≤ k) (x) : f k x ≤ g n x := le_ciSup_of_le ⟨C, forall_mem_range.2 fun _ => le_of_abs_le (b ..)⟩ (k - n) (by rw [Nat.sub_add_cancel l])
  have bd (n x) : |g n x| ≤ C := abs_le.2 ⟨(neg_le_of_abs_le (b n x)).trans (le le_rfl x), ciSup_le fun _ => le_of_abs_le (b ..)⟩
  have t (x) := tendsto_atTop_ciInf (f := (g · x)) (fun _ _ l => ciSup_le fun _ => le (by omega) x) ⟨-C, forall_mem_range.2 fun _ => neg_le_of_abs_le (bd ..)⟩
  obtain ⟨loeb, lim⟩ := (Weight.isSigma_ulim_isLoeb 𝒰 w).lim (fun n => IsLoeb.iSup (fun k => h (k + n)) fun _ => b _) bd t
  exact ⟨_, loeb, fun x => le_of_tendsto' (t x).abs (bd · x),
    fun x c k => le_of_tendsto (t x) ((eventually_forall_ge_atTop.2 k).mono fun _ k => ciSup_le fun _ => k _ (by omega)),
    fun x c k => ge_of_tendsto (t x) (k.mono fun _ k => k.trans (le le_rfl x)),
    fun c l => (lim.eventually_le_const l).mono fun n => (Weight.mono _ (le le_rfl) ⟨C, b n⟩ ⟨C, bd n⟩).trans⟩

end

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {m : ℕ} {G I : Type} [Group G] [TopologicalSpace G] [MeasureTheory.MeasureSpace G]
  {θ α κ β ε N C M : ℝ} {a e y z π : Bop K}

theorem len_add_len_le (f : Deep 0 a) (d : Deep 0 y) (e : Bop K) (θ) : (a * e).len θ + (e * y).len θ ≤ (a * e * y).len θ + e.len θ := by
  have := len_mono_left (X := (e * y).val.act (ball 0 ⊓ (a * (e * y)).val.submodulePreimage (ball θ))) (Y := e.val.act (ball 0 ⊓ (a * e).val.submodulePreimage (ball θ)))
    ((act_comp ..).trans_le (act_mono _ (le_inf ((act_mono _ inf_le_left).trans (Bop.deep_iff.1 d))
      (act_le_iff.1 ((act_comp ..).ge.trans (act_le_iff.2 (mul_assoc a e y ▸ inf_le_right))))))) (ball θ)
    ((Within.of_le (act_mono _ inf_le_left)).trans (e.lattice_within_ball θ))
  rw [mul_assoc]; linarith [Discs.len_kernel f e θ, Discs.len_kernel f (e * y) θ]

theorem len_mem (d : Deep 0 a) (p : 0 ≤ θ) : a.len θ ∈ Icc 0 θ := ⟨a.len_nonneg θ, by grw [d.len_le p, sub_zero, Bop.count_le_rank, a.rank_le_one, mul_one]⟩

theorem len_through (f : Deep 0 a) (d : Deep 0 y) (z : Bop K) (θ) : (a * y).len θ ≤ (a * z).len θ + ((1 - z) * y).len θ := by
  refine (Bop.len_le_add θ _ (a * z * y)).trans (add_le_add (d.len_mul_right _) ?_)
  rw [mul_assoc, ← mul_sub, ← one_sub_mul]; exact f.len_mul_left _

theorem len_reverse (h : IsProj π) (k : IsProj z) (θ) : ((1 - z) * π).len θ + z.len θ ≤ π.len θ + 2 * ((1 - π) * z).len θ := by
  have a := len_add_len_le k.compl.deep k.deep π θ; have b := Bop.len_le_add θ z (π * z)
  rw [show (1 - z) * π * z = -((1 - z) * ((1 - π) * z)) by simp [mul_sub, sub_mul, k.idem, mul_assoc], Bop.len_neg] at a; rw [← one_sub_mul] at b
  linarith [k.compl.deep.len_mul_left (θ := θ) (t := θ) ((1 - π) * z)]

namespace Problem
variable {Q : Problem K (m + 1) G} {x : G × Pt (m + 1)} {S : Set Site} {Y : Set (Pt (m + 1))}

theorem Affords.smallColumnsAt_of_le (h : Q.Affords C N θ M 0 x a) (d : Deep 0 a) (pN : 0 ≤ N) (p : 0 ≤ θ) {B M'} (l : B ≤ C) (k : M ≤ M') : Q.SmallColumnsAt B N θ M' x a := fun Λ i => by
  replace h := h Λ (Q.mono l i); rw [pair, mul_one, sub_zero, add_one_mul] at h
  exact (cost_latticeLength_add_le_twist (Q.ball_le i) (Bop.deep_iff.1 Q.isProj.compl.deep) (Bop.deep_iff.1 d) p (mul_nonneg pN p)).trans (h.trans k)

theorem Column.perm {T} {g : Equiv.Perm Site} (h : Q.Column S a) (f : ∀ s ∈ Q.sites, g s = s) (o : (g • a).On T) : Q.Column T (g • a) :=
  ⟨o.inter ((h.off.perm g).mono (forall_mem_image.2 fun s n i => n (by rwa [← g.injective (f _ (Q.subset i))]))), h.deep.perm g,
    by rw [← Q.on_new.fixed fun s i => f s i.1, ← smul_mul', h.new]⟩

theorem Fills.exists_family (h : Q.Fills univ α κ) (b : Leaf.Bounded Y) (pN : 0 ≤ N) (C) : ∃ F S, S.Countable ∧ ∀ Θ (x : G × Pt (m + 1)), ∃ z, IsProj z ∧ Q.Column S z ∧
    (x.2 ∈ Y → α ≤ z.rank ∧ ∀ θ ∈ Ioc 0 Θ, Q.Affords C N θ ((N + 1) * κ * θ + F) 0 x z) := by
  obtain ⟨⟨F, h⟩, T, cT, iT, dT⟩ := And.intro (h Y (subset_univ _) (tame_of_bounded b) C) (Stage.exists_room Q.countable)
  refine ⟨F, _, Q.countable.union cT, fun Θ x => ?_⟩
  by_cases i : x.2 ∈ Y; swap; · exact ⟨0, ⟨.zero, mul_zero _⟩, ⟨.zero, .zero, mul_zero _⟩, (i · |>.elim)⟩
  obtain ⟨U, u, r, p, h⟩ := h ((N + 1) * Θ)
  obtain ⟨z, proj, new, off, rank, h⟩ := h x.1 _ i
  obtain ⟨R, cR, o⟩ := z.exists_on
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := T) Q.countable cR (by rwa [dT.symm.sdiff_eq_left])
  refine ⟨_, proj.perm g, Column.perm ⟨o.inter off, proj.deep, new⟩ fix ((o.perm g).mono (into.trans (union_subset_union_left _ inter_subset_right))),
    fun _ => ⟨by simpa, fun θ l => Affords.perm (fun Λ k => ?_) fix⟩⟩
  have := h 1 (mem_of_mem_nhds u) _ i (by simp [p.le]) ((N + 1) * θ) ⟨by have := l.1; positivity, by grw [l.2]⟩ Λ (by rwa [mul_one])
  rw [pair, mul_one, sub_zero]
  exact (len_mono_left (sup_le_sup_left (by simpa using twist_le_twist (mul_nonneg pN l.1.le) (le_refl z.lattice)) _) _
    (cost_bounded_by_twist_of_ball_le (Q.ball_le k) (.of_le (sup_le (Bop.deep_iff.1 Q.isProj.compl.deep) (Bop.deep_iff.1 proj.deep))) _)).trans (this.trans (by linarith))

variable {P : I → Type} {𝒰 : Ultrafilter I} [grows : Unbounded (𝒰 : Filter I)] {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {V : ValuedPow 𝒰 1 K} [IsScaled V]
  {pt : ∀ i, P i → G × Pt (m + 1)}

omit grows in
theorem limited_column {a : I → Bop K} (c : S.Countable) (h : ∀ i, Q.Column S (a i)) : Limited 𝒰 a :=
  ⟨⟨S, c, fun i => (h i).on.mono sdiff_subset⟩, _, .of_forall (h · |>.deep)⟩

omit grows in
variable (V) in
theorem integral_lim {a : I → Bop K} (h : ∀ i, Deep 0 (a i)) : Deep 0 (limitBoundedOperator V a) := norm_limitBoundedOperator_le V (.of_forall h)

variable (fills : Q.Fills univ α κ) (bd : Leaf.Bounded Y) (mem : ∀ᶠ i in 𝒰, ∀ l, (pt i l).2 ∈ Y) (pN : 0 ≤ N) (pβ : 0 ≤ β) {π : (∀ i, P i) → Bop V.K} (proj : ∀ j, IsProj (π j))
  (pin : ∀ᶠ j in (Weight.ulim 𝒰 w).ae, (π j).rank ≤ α + ε ∧ Q.Pinned V N κ β ε (fun i => pt i (j i)) (π j))
include fills bd mem pN pβ proj pin

omit pin in
variable (w ε) in
theorem exists_measurable {a : ∀ i, P i → Bop K} (c : S.Countable) (col : ∀ i l, Q.Column S (a i l)) (p : 0 < θ) : ∃ g, IsLoeb 𝒰 w g ∧ (∀ j, |g j| ≤ 1) ∧
    ∀ j, (π j).rank ≤ α + ε ∧ Q.Pinned V N κ β ε (fun i => pt i (j i)) (π j) →
      g j * θ - ((1 - π j) * limitBoundedOperator V fun i => a i (j i)).len θ ∈ Icc (-ε * θ) (3 * ε * θ) := by
  choose F T cT z pz cz h using fun C : ℕ => fills.exists_family bd pN C
  obtain ⟨n, top⟩ := grows.out
  replace top := (tendsto_natCast_atTop_atTop (R := ℝ)).comp top
  have lz (C) (j : ∀ i, P i) : Limited 𝒰 fun i => z C (n i) (pt i (j i)) := limited_column (cT C) fun _ => cz ..
  have la (j : ∀ i, P i) : Limited 𝒰 fun i => a i (j i) := limited_column c fun _ => col ..
  have Z (C j) := isProj_lim V (lz C j) fun _ => pz ..
  have d (j : ∀ i, P i) := integral_lim V fun i => (col i (j i)).deep
  have b (C) (j : ∀ i, P i) : |((1 - limitBoundedOperator V fun i => z C (n i) (pt i (j i))) * limitBoundedOperator V fun i => a i (j i)).len θ / θ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Bop.len_nonneg ..) p.le), div_le_one p]; exact (len_mem ((Z C j).compl.deep.mul (d j)) p.le).2
  obtain ⟨g, loeb, one, hi, lo, -⟩ := exists_limsup (w := w) (fun C => .of_tendsto (f := fun i l => ((1 - z C (n i) (pt i l)) * a i l).len θ / θ) (fun j => by
    have x := (Limited.const 1).sub (lz C j)
    rw [← limitBoundedOperator_one V, ← limitBoundedOperator_sub V (.const 1) (lz C j), ← limitBoundedOperator_mul V x (la j)]; exact (tendsto_len_limitBoundedOperator V θ (x.mul (la j))).div_const θ) ⟨1, b C⟩) b
  refine ⟨g, loeb, one, fun j ⟨rank, C₀, pin⟩ => ?_⟩
  have near : ∀ᶠ C in atTop, ((1 - π j) * limitBoundedOperator V fun i => z C (n i) (pt i (j i))).rank ≤ ε ∧ ((1 - limitBoundedOperator V fun i => z C (n i) (pt i (j i))) * π j).rank ≤ 3 * ε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C₀] with C l
    have k := ((pin (F C)).and (eventually_gt_atTop 0)).mono fun t ⟨k, q⟩ => And.intro q <| k _ (lz C j) (fun _ => ⟨(cz ..).on.mono (by gcongr; simp), (cz ..).deep, (cz ..).new⟩) <| by
      filter_upwards [mem, top.eventually_ge_atTop t] with i x y
      exact ((h C _ _ (x _)).2 t ⟨q, y⟩).smallColumnsAt_of_le (cz ..).deep pN q.le l (by linarith [mul_nonneg pβ q.le])
    constructor <;> refine le_of_tendsto (Bop.tendsto_len _) (k.mono fun t ⟨q, k⟩ => (div_le_iff₀ q).2 ?_); · exact k
    have x := len_reverse (proj j) (Z C j) t
    have y : t * α ≤ (limitBoundedOperator V fun i => z C (n i) (pt i (j i))).len t := ge_of_tendsto (tendsto_len_limitBoundedOperator V t (lz C j))
      (mem.mono fun i x => (mul_le_mul_of_nonneg_left (h C _ _ (x _)).1 q.le).trans ((pz ..).len q.le).ge)
    grw [(proj j).len q.le, rank] at x; linarith
  have le {a : Bop V.K} {r} (d : Deep 0 a) (l : a.rank ≤ r) : a.len θ ≤ θ * r := by grw [d.len_le p.le, sub_zero, Bop.count_le_rank, l]
  rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, ← div_le_iff₀ p, ← le_div_iff₀ p]
  refine ⟨lo j _ (near.mono fun C k => ?_), hi j _ (near.mono fun C k => ?_)⟩ <;> refine div_le_div_of_nonneg_right ?_ p.le
  · linarith [len_through (proj j).compl.deep (d j) (limitBoundedOperator V fun i => z C (n i) (pt i (j i))) θ, le ((proj j).compl.deep.mul (Z C j).deep) k.1]
  · linarith [len_through (Z C j).compl.deep (d j) (π j) θ, le ((Z C j).compl.deep.mul (proj j).deep) k.2]

theorem eventually_mean (e : 0 < ε) : ∀ᶠ B : ℕ in atTop, ∀ᶠ θ : ℕ in atTop, ∀ (S : Set Site) (a : ∀ i, P i → Bop K), S.Countable → (∀ i l, Q.Column S (a i l)) →
    (∀ᶠ i in 𝒰, ∀ l, Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 (pt i l) (a i l)) →
      (Weight.ulim 𝒰 w fun j => ((1 - π j) * limitBoundedOperator V fun i => a i (j i)).len θ) ≤ 6 * ε * θ := by
  by_contra! h; simp only [frequently_atTop] at h
  choose B lB h using h
  choose θ lθ S a c col cheap bad using fun n => h n (n + 1)
  have p (n) : (0 : ℝ) < θ n := mod_cast n.succ_pos.trans_le (lθ n)
  choose g loeb one near using fun n => exists_measurable ε w fills bd mem pN pβ proj (c n) (col n) (p n)
  obtain ⟨F, -, b, hi, -, lim⟩ := exists_limsup loeb one
  have : Weight.ulim 𝒰 w F ≤ Weight.ulim 𝒰 w fun _ => 4 * ε := Weight.mono_ae _ (pin.mono fun j ⟨rank, C, pin⟩ => hi j _ <| by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono lθ (tendsto_add_atTop_nat 1))).eventually (pin 0),
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono lB tendsto_id)).eventually_ge_atTop C] with n k l
    replace k := k _ (limited_column (c n) fun i => col n i (j i)) (fun _ => ⟨(col ..).on.mono (by gcongr; simp), (col ..).deep, (col ..).new⟩)
      ((cheap n).mono fun i h => (h _).smallColumnsAt_of_le (col ..).deep pN (p n).le l (by simp))
    exact le_of_mul_le_mul_right (by dsimp only [Function.comp] at k; linarith [(near n j ⟨rank, C, pin⟩).2]) (p n)) ⟨1, b⟩
  obtain ⟨n, l⟩ := (lim (5 * ε) (by simp at this; linarith)).exists
  have bg : Bdd (g n) := ⟨1, one n⟩
  have := (bad n).trans_le (Weight.mono_ae _ (g := fun j => θ n * g n j + ε * θ n) (pin.mono fun j h => by linarith [(near n j h).1])
    (.of_mem fun j => len_mem ((proj j).compl.deep.mul (integral_lim V fun i => (col n i (j i)).deep)) (p n).le))
  rw [Weight.map_add, Weight.const_mul] at this; simp only [Weight.const, Weight.IsMean.mass_eq] at this; linarith [mul_le_mul_of_nonneg_left l (p n).le]

end Problem
end SteinbergForms.Filling.Chow
