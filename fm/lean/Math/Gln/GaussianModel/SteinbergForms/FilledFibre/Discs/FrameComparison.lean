import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.FrameProduct
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.MatrixCounts

noncomputable section
namespace SteinbergForms.Filling.Discs
open GaussianFoundations Maass RankTwoForms ValuedField Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop hiding count count_nonneg count_mono count_le_add
open Matrix (diagonal)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {α ι κ J : Type} [Fintype α] [Fintype ι] [Fintype κ] {T Z : Set Site} {π : α → Bop K}
  {p s : J → Bop K} {r : J → α → Bop K} {U V : Bop K} {t θ δ ε η ζ μ : ℝ} {f g : Matrix ι κ (Bop K)}

theorem count_diagonal [DecidableEq κ] (t) (a : κ → Bop K) : count t (diagonal a) ≤ ∑ j, (a j).count t :=
  (count_le_sum ..).trans <| Finset.sum_le_sum fun j _ => (Fintype.sum_eq_single j fun k n => by
    rw [Matrix.diagonal_apply_ne' _ n]; exact ((count_le_rank t 0).trans (by simp)).antisymm (Bop.count_nonneg ..)).trans_le (by simp)

theorem count_sides {a : ι → Bop K} {b : κ → Bop K} {x y : ℝ} (h : ∀ i, Deep x (a i)) (k : ∀ j, Deep y (b j)) (e : ∀ i j, g i j = a i * f i j * b j)
    (l : θ ≤ t + x + y := by linarith) : count θ g ≤ count t f := by
  classical
  rw [show g = diagonal a * f * diagonal b from Matrix.ext (by simpa)]
  refine (count_right (s := y) (t := t + x) (fun i j => ?_) _).trans (count_left (s := x) (fun i j => ?_) _) <;> rw [Matrix.diagonal_apply] <;> split
  exacts [k i, .zero, h i, .zero]

theorem count_columns {b : κ → Bop K} {x : ℝ} (h : ∀ i j, Deep x (f i j)) (e : ∀ i j, g i j = f i j * b j) (l : θ ≤ t + x := by linarith) :
    count θ g ≤ ∑ j, (b j).count t := by
  classical
  rw [show g = f * diagonal b from Matrix.ext (by simpa)]; exact (count_left h _).trans (count_diagonal ..)

theorem count_ranks {a : ι → Bop K} {b : κ → Bop K} {f f' : ι → κ → Bop K} (e : ∀ i j, g i j = a i * f i j + f' i j * b j) (t) :
    count t g ≤ ∑ i, (a i).rank + ∑ j, (b j).rank := by
  classical
  have d (f : ι → κ → Bop K) : ∃ x, ∀ i j, Deep x (f i j) := Filter.Eventually.exists (f := Filter.atBot) <| Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    let ⟨x, h⟩ := (f i j).exists_deep; (Filter.eventually_le_atBot x).mono fun _ l => h.mono l
  obtain ⟨⟨x, h⟩, y, k⟩ := And.intro (d f) (d f')
  have A := (count_right (w := Matrix.of f) (θ := t) (t := t - x) h (diagonal a)).trans (count_diagonal ..)
  have B := count_columns (g := g - diagonal a * Matrix.of f) (f := Matrix.of f') (b := b) (θ := t) (t := t - y) k (by simp [e])
  exact (count_le_add t g _).1.trans (add_le_add (A.trans (Finset.sum_le_sum fun _ _ => count_le_rank ..)) (B.trans (Finset.sum_le_sum fun _ _ => count_le_rank ..)))

variable (T Z π p s r δ μ) in
structure FrameComparisonHypotheses : Prop where
  left : T.Countable
  right : Z.Countable
  disjoint : Disjoint T Z
  blocks : Blocks Z π
  nonneg : 0 ≤ δ
  proj (j) : IsProj (p j) ∧ (p j).On T
  cell (j i) : Deep (-δ) (r j i) ∧ (r j i).On T ∧ (r j i).rank ≤ μ
  cell_mul (j i) : r j i * p j = r j i
  read (j) : Deep 0 (s j) ∧ (s j).On Z ∧ (∑ i, π i) * s j = s j

variable (T Z θ δ η) in
def Takes (a u A x y : Bop K) : Prop := a.On (T ∪ Z)ᶜ ∧ Small (-δ) η a ∧ ∃ c : Bop K, c.On Tᶜ ∧ (1 - c).rank ≤ η ∧ Deep θ (x * (c * (a * u)) - y * (c * (A * u)))

variable (F : FrameComparisonHypotheses T Z π p s r δ U.rank)
include F

theorem FrameComparisonHypotheses.exists_values {a : α → Bop K} {u A n : Bop K} {j k} (h : ∀ i, Takes T Z θ δ η (a i) u A (r j i) (r k i)) (oA : A.On Zᶜ) (o : u.On Zᶜ) (l : (1 - u).rank ≤ ζ) (v : n.On Z)
    (d : Deep (-δ) n) (e : n * V = n) : ∃ b : α → Bop K, (∀ i, (b i).On (T ∪ Z)ᶜ ∧ Deep (-δ) (b i)) ∧ (mix π a - mix π b).rank ≤ (∑ i, π i).rank * η ∧
      Small (θ - δ) (3 * η * U.rank * (∑ i, π i).rank + ζ * V.rank) ((mix π b * mix π (r j) - mix π (r k) * A) * n) := by
  choose oa sa c oc rc h using h
  choose b ob db rb using fun i => (sa i).exists_off (F.left.union F.right) (oa i)
  have z {a : Bop K} (h : a.On (T ∪ Z)ᶜ) : a.On Zᶜ := h.mono (by simp)
  have w (j i) := (F.cell j i).2.1.mono F.disjoint.subset_compl_right
  have rk (j i) {c : Bop K} (o : c.On Tᶜ) (l : c.rank ≤ η) (x) : Small θ (η * U.rank) (r j i * c * x) := small_of_rank <| by
    have := c.rank_nonneg; have := U.rank_nonneg
    grw [rank_mul_le_left, (F.cell j i).2.1.rank_mul o disjoint_compl_right, (F.cell j i).2.2, l, mul_comm]
  refine ⟨fun i => a i - b i, fun i => ⟨(oa i).sub (ob i), db i⟩, by simpa [mix_sub] using F.blocks.rank_le (z <| ob ·) rb, ?_⟩
  have A' := F.blocks.small (θ := θ) (z := fun i => (r j i * (a i - b i) - r k i * A) * u) (η := fun _ => 3 * η * U.rank) F.right
    (fun i => (((w j i).mul (z ((oa i).sub (ob i)))).sub ((w k i).mul oA)).mul o) fun i =>
      (((((h i).small le_rfl).add (rk j i (On.one.sub (oc i)) (rc i) (a i * u))).sub (rk k i (On.one.sub (oc i)) (rc i) (A * u))).sub
        (rk j i ((ob i).mono (by simp)) (rb i) u)).mono.of_eq (by noncomm_ring)
  simp only [fun i => ((F.cell j i).2.1.commute ((oa i).sub (ob i)) (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_left)).eq] at A'
  rw [← Finset.mul_sum, ← F.blocks.rank_sum, ← mix_mul, ← mix_sub, ← F.blocks.mix_mul_mix fun i => z ((oa i).sub (ob i)), ← mix_mul] at A'
  generalize mix π _ * mix π (r j) - mix π (r k) * A = x at A'
  refine ((A'.mul_right d).add (small_of_rank (a := x * ((1 - u) * n)) ?_)).of_eq (by noncomm_ring)
  have := n.rank_nonneg; have := (rank_nonneg _).trans l
  grw [rank_mul_le_right, (On.one.sub o).rank_mul v disjoint_compl_left, l, ← e, rank_mul_le_right]

variable (B : Bridge T Z π p s r U V θ δ ε)
include B

theorem Bridge.source {n : Bop K} (o : n.On Z) (e : n * V = n) (j) :
    IsProj (V * p j) ∧ (V * p j).rank = V.rank * (p j).rank ∧ mix π (r j) * n * (V * p j) = mix π (r j) * n :=
  ⟨B.right.1.mul (F.proj j).1 (B.right.2.commute (F.proj j).2 F.disjoint.symm), B.right.2.rank_mul (F.proj j).2 F.disjoint.symm, by
    rw [← mul_assoc, mul_assoc _ n, e, (o.commute (F.proj j).2 F.disjoint.symm).right_comm, mix_mul]; simp only [F.cell_mul]⟩

theorem Bridge.count_le (j) (l : t + δ < θ) : (1 - ε) * U.rank * (s j).count t ≤ (1 + ε) * (V.rank * (p j).rank) := by
  obtain ⟨z, n, hz, ⟨o, -, e⟩, h⟩ := B.out
  obtain ⟨⟨M, -, h⟩, -, a, b⟩ := And.intro (h j) (B.source F o e j)
  grw [mul_count_le_mix F.blocks F.left F.disjoint (fun i => ⟨(hz i).1, (hz i).2.2.2⟩) ((F.read j).2.1.mono F.disjoint.subset_compl_left) (F.read j).2.2,
    Bop.count_le_add _ _ (mix π (r j) * n * M), h.count_le l, count_le_rank, rank_mul_le_left, ← b, rank_mul_le_right, a]
  linarith

theorem Bridge.compare {D : κ → J} {E : ι → J} {a : ι → κ → α → Bop K} {u : κ → Bop K} {A : Matrix ι κ (Bop K)}
    (h : ∀ i j l, Takes T Z θ δ η (a i j l) (u j) (A i j) (r (D j) l) (r (E i) l)) (hu : ∀ j, (u j).On Zᶜ ∧ (1 - u j).rank ≤ ζ)
    (hA : ∀ i j, (A i j).On Zᶜ ∧ Deep (-δ) (A i j) ∧ p (E i) * A i j = A i j ∧ A i j * p (D j) = A i j) (l : t + 9 * δ < θ) (pt : 0 ≤ t) (hε : ε ∈ Set.Icc 0 1) :
    let Y := Matrix.of fun i j => mix π (a i j) * s (D j)
    let err := ε * V.rank * ∑ j, (p (D j)).rank + Fintype.card ι * Fintype.card κ * (4 * η * U.rank * (∑ i, π i).rank + ζ * V.rank)
    let d j := (1 + ε) * (V.rank * (p j).rank) - (1 - ε) * U.rank * (s j).count δ
    (1 - ε) * U.rank * count t Y ≤ V.rank * count (t + 4 * δ) A + err ∧ V.rank * count t A ≤ U.rank * count (t + 8 * δ) Y + err + (∑ i, d (E i) + ∑ j, d (D j)) := by
  intro Y err d
  obtain ⟨z, n, hz, ⟨on, dn, en⟩, k⟩ := B.out
  choose M dM k using k; choose oz dz ez cz using hz; choose oA dA lA rA using hA; choose pP rP eP using B.source F on en
  choose b hb rb sb using fun i j => F.exists_values (h i j) (oA i j) (hu j).1 (hu j).2 on dn en
  have pδ := F.nonneg; have pμ := B.left.2.2; have pν := V.rank_nonneg; have sub := F.disjoint.subset_compl_left
  have cs (j t) := mul_count_le_mix F.blocks F.left F.disjoint (fun i => ⟨oz i, cz i⟩) ((F.read j).2.1.mono sub) (F.read j).2.2 t
  have bZ (i j l) : (b i j l).On Zᶜ := (hb i j l).1.mono (by simp)
  have bT (i j l) : (b i j l).On Tᶜ := (hb i j l).1.mono (by simp)
  let Y' := Matrix.of fun i j => mix π (b i j) * s (D j)
  let P := Matrix.of fun i j => mix π (r (E i)) * n * A i j * M (D j)
  have oY (i j) : (Y' i j).On Tᶜ := (On.sum fun l _ => ((F.blocks.on l).mono sub).mul (bT i j l)).mul ((F.read _).2.1.mono sub)
  have near (t) : count t (Y - Y') ≤ Fintype.card ι * (Fintype.card κ * ((∑ i, π i).rank * η)) := (count_le_sum ..).trans <| by
    simpa using Finset.sum_le_sum (s := .univ) fun i _ => Finset.sum_le_sum (s := .univ) fun j _ =>
      (count_le_rank t ((Y - Y') i j)).trans (le_trans (by simpa [Y, Y', sub_mul] using rank_mul_le_left (mix π (a i j) - mix π (b i j)) (s (D j))) (rb i j))
  have diff {t} (l : t + 2 * δ < θ) : count t (mix π z • Y' - P) ≤
      ε * V.rank * ∑ j, (p (D j)).rank + Fintype.card ι * (Fintype.card κ * (3 * η * U.rank * (∑ i, π i).rank + ζ * V.rank)) := by
    refine (count_le_add t _ (.of fun i j => mix π (b i j) * (mix π z * s (D j) - mix π (r (D j)) * n * M (D j)))).1.trans (add_le_add ?_ ((count_le_sum ..).trans ?_))
    · refine (count_columns (f := .of fun i j => mix π (b i j)) (t := t + δ) (fun i j => F.blocks.deep (hb i j · |>.2)) fun _ _ => rfl).trans ?_
      simpa only [Finset.mul_sum, mul_assoc ε] using Finset.sum_le_sum fun j _ => (k (D j)).count_le (t := t + δ)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Small.count_le (θ := θ - 2 * δ) (((sb i j).mul_right (dM (D j))).of_eq ?_)).trans (by simp [mul_add])
    have c : Commute (mix π z) (mix π (b i j)) := by
      rw [Commute, SemiconjBy, F.blocks.mix_mul_mix (bZ i j), F.blocks.mix_mul_mix fun l => (oz l).mono F.disjoint.subset_compl_right]
      simp only [fun l => ((oz l).commute (bT i j l) disjoint_compl_right).eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Y', P, smul_eq_mul, c.left_comm, (on.commute (oA i j) disjoint_compl_right).right_comm]; noncomm_ring
  have cV (i j) := B.right.2.commute (oA i j) disjoint_compl_right
  constructor
  · have x := count_mix (f := Y') F.blocks F.left F.disjoint (fun i => ⟨oz i, cz i⟩) oY (Matrix.ext fun i j => by
      simp only [Y', Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc]; congr 1; simpa [mix] using F.blocks.sum_mul_sum 1 (b i j)) t
    have y := count_sides (g := P) (f := V • A) (θ := t + δ) (t := t + 4 * δ) (fun i => (F.blocks.deep (F.cell (E i) · |>.1)).mul dn le_rfl) (dM <| D ·)
      (by simp [P, ← mul_assoc, mul_assoc _ n V, en])
    rw [count_smul B.right.1 B.right.2 oA] at y
    have u := (count_le_add t Y Y').1; have v := count_nonneg t (Y - Y')
    linarith [(count_le_add (t + δ) (mix π z • Y') P).1, diff (t := t + δ) (by linarith), mul_le_mul_of_nonneg_left u (mul_nonneg (sub_nonneg.2 hε.2) pμ.le),
      mul_le_mul_of_nonneg_left (near t) pμ.le, mul_nonneg (mul_nonneg hε.1 pμ.le) v]
  have big (j) : (V * p j).rank - d j ≤ (mix π (r j) * n * M j).count (δ + δ) := by
    linarith [cs j δ, rP j, Bop.count_le_add (δ + δ) (mix π z * s j) (mix π (r j) * n * M j), (k j).count_le (t := δ + δ)]
  have all (a : Bop K) : a.On ∅ᶜ := a.exists_on.choose_spec.2.mono (by simp)
  choose β dβ rβ using fun j => exists_left_inverse (pP j) (eP j) (3 * δ)
  choose γ _ dγ _ rγ using fun j => exists_near_inverse (p := V * p j * M j) (pP j) (by rw [← mul_assoc, (pP j).idem]) Set.countable_empty (all _) (all _) (4 * δ)
  let R := Matrix.of fun i j => β (E i) * P i j * γ (D j)
  have x := count_sides (g := R) (f := P) (θ := t) (t := t + 7 * δ) (dβ <| E ·) (dγ <| D ·) fun _ _ => rfl
  have y := count_ranks (g := V • A - R) (a := fun i => V * p (E i) - β (E i) * (mix π (r (E i)) * n)) (b := fun j => V * p (D j) - V * p (D j) * M (D j) * γ (D j))
    (f := A) (f' := fun i j => β (E i) * (mix π (r (E i)) * n * A i j)) (fun i j => by
      have : mix π (r (E i)) * n * A i j * (V * p (D j)) = mix π (r (E i)) * n * A i j := by rw [mul_assoc _ (A i j), ← (cV i j).left_comm, rA, ← mul_assoc, mul_assoc _ n V, en]
      rw [sub_mul, mul_assoc V, lA, mul_assoc (β _) (_ * A i j), mul_sub, mul_assoc (V * _), ← mul_assoc _ (V * _), this]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, R, P, smul_eq_mul]; noncomm_ring) t
  replace y := y.trans (add_le_add (Finset.sum_le_sum (g := (d <| E ·)) fun i _ => by
    linarith [rβ (E i), big (E i), (dM (E i)).count_mul_right (θ := δ + δ) (t := 3 * δ) (mix π (r (E i)) * n)]) (Finset.sum_le_sum (g := (d <| D ·)) fun j _ => by
    have := ((F.blocks.deep (F.cell (D j) · |>.1)).mul dn le_rfl).count_mul_left (θ := δ + δ) (t := 4 * δ) (V * p (D j) * M (D j))
    rw [← mul_assoc, eP] at this; linarith [rγ (D j), big (D j)]))
  have w := count_sides (g := mix π z • Y') (f := U • Y') (θ := t + 7 * δ) (t := t + 8 * δ) (fun _ => F.blocks.deep dz) (fun _ => .one) fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_one, ← mul_assoc, mix_mul π z U, ez]
  have v := (count_le_add t (V • A) R).1
  rw [count_smul B.left.1 B.left.2.1 oY] at w; rw [count_smul B.right.1 B.right.2 oA] at v
  linarith [(count_le_add (t + 7 * δ) (mix π z • Y') P).2, diff (t := t + 7 * δ) (by linarith),
    mul_le_mul_of_nonneg_left ((count_le_add (t + 8 * δ) Y Y').2.trans (add_le_add le_rfl (near _))) pμ.le]

end SteinbergForms.Filling.Discs
