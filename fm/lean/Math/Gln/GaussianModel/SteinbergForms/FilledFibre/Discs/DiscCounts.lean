import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.FrameComparison
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.DiagonalExistence

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

theorem act_diagonal_ball [DecidableEq κ] (n : κ → Bop K) : (toMap (diagonal n)).act (ball 0) = directSum₄ (n · |>.lattice) := by
  have k (x i) : sub.onMap (toMap (diagonal n)) x i = sub.onMap (Bop.val (n i)) (fun _ => x i) () := by
    rw [Bop.onMap_toMap_apply, Fintype.sum_eq_single i fun v h => by simp [h.symm]]; simp
  rw [← directSum_ball]; ext x; simp only [mem_act, mem_directSum_mod, Bop.lattice]
  refine ⟨fun ⟨a, p, e⟩ i => ⟨_, p i, funext fun _ => (k ..).symm.trans (congrFun e i)⟩, fun h => ?_⟩
  choose a p e using h
  exact ⟨(a · ()), p, funext fun i => (k ..).trans (congrFun (e i) ())⟩

def matrixLatticeCount (t : ℝ) (f : ι → κ → Bop K) (n : κ → Bop K) : ℝ := Discs.count t (.of fun i j => f i j * n j)

theorem act_lattices (f : ι → κ → Bop K) (n : κ → Bop K) : (toMap (.of fun i j => f i j * n j)).act (ball 0) = (toMap (.of f)).act (directSum₄ (n · |>.lattice)) := by
  classical rw [← act_diagonal_ball, ← act_comp, ← Bop.toMap_mul]; congr 2; ext1; simp

theorem tally_mono {f : ι → κ → Bop K} {n y : κ → Bop K} (l : ∀ j, (n j).lattice ≤ (y j).lattice) (o : t ≤ θ) : matrixLatticeCount t f n ≤ matrixLatticeCount θ f y := by
  simp only [matrixLatticeCount, Discs.count, act_lattices]; exact rk_mono (lead_mono o (act_mono _ (directSum_mod_mono l)))

theorem tally_le {f : ι → κ → Bop K} {n y : κ → Bop K} (l : ∀ j, (n j).lattice ≤ (y j).lattice) (i : ∀ j, Deep 0 (y j)) (s : ∀ i j, Small (-δ) η (f i j)) (p : 0 ≤ δ)
    (o : 0 ≤ t) : matrixLatticeCount t f y ≤ matrixLatticeCount (t + δ) f n + ∑ j, ((y j).count (t + δ + δ) - (n j).count δ + Fintype.card ι * η) := by
  choose c dc h using fun j => exists_factor (l j) (i j) p (add_nonneg o p)
  choose b d r using s
  let A := Matrix.of fun i j => f i j * y j; let B := Matrix.of fun i j => f i j * n j * c j; let C := Matrix.of fun i j => (f i j - b i j) * (y j - n j * c j)
  have x := count_sides (g := B) (f := .of fun i j => f i j * n j) (θ := t) (t := t + δ) (fun _ => .one) dc (by simp [B])
  have u := (count_columns (g := C) (f := .of fun i j => f i j - b i j) (θ := t) (t := t + δ) d fun _ _ => rfl).trans (Finset.sum_le_sum fun j _ => h j)
  have v := (count_le_sum t (A - B - C)).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (g := fun _ => η) fun j _ => by
    grw [Bop.count_le_rank, ← r i j, ← Bop.rank_mul_le_left (b i j) (y j - n j * c j)]; exact (congrArg _ (by simp [A, B, C]; noncomm_ring)).le)
  simp only [matrixLatticeCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at v ⊢
  linarith [(count_le_add t A B).1, (count_le_add t (A - B) C).1]

theorem exists_row {n : α → Bop K} (h : ∀ c, Deep 0 (n c)) : ∃ y : Bop K, Deep 0 y ∧ (∀ t, y.count t = Discs.count t (.of fun _ : Unit => n)) ∧
    (∀ c, (n c).lattice ≤ y.lattice) ∧ (∑ c, n c).lattice ≤ y.lattice := by
  classical
  obtain ⟨y, e⟩ := Bop.exists_lattice ((toMap (.of fun _ : Unit => n)).act (ball 0)) (Bop.act_toMap_within _)
  have k {w : α → Bop K} (d : ∀ c, Deep 0 (w c)) : (∑ c, n c * w c).lattice ≤ y.lattice := by
    have := act_mono (toMap (.of fun _ : Unit => n)) (Bop.act_toMap_le (a := .of fun c (_ : Unit) => w c) fun c _ => d c)
    rwa [← e, ← act_comp, ← Bop.toMap_mul, Bop.toMap_unit] at this
  exact ⟨y, Bop.deep_iff.2 (e.trans_le (Bop.act_toMap_le (a := .of fun _ : Unit => n) fun _ => h)), by simp [Bop.count, Discs.count, e],
    fun c => by simpa using k (w := fun a => if a = c then 1 else 0) fun _ => by split <;> simp, by simpa using k fun _ => .one⟩

theorem matrixLatticeCount_sum_le (f : ι → κ → Bop K) (n : α → κ → Bop K) (t) : matrixLatticeCount t f (fun j => ∑ c, n c j) ≤ ∑ c, matrixLatticeCount t f (n c) := by
  rw [matrixLatticeCount, show (Matrix.of fun i j => f i j * ∑ c, n c j) = ∑ c, Matrix.of fun i j => f i j * n c j by ext1; simp [Matrix.sum_apply, Finset.mul_sum]]
  refine Finset.le_sum_of_subadditive (Discs.count (K := K) (ι := ι) (κ := κ) t) ?_ (fun f g => ?_) _ _
  · exact (count_le_sum ..).trans (Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => (Bop.count_le_rank t 0).trans (by simp))
  · simpa using (count_le_add t (f + g) f).1

theorem sum_matrixLatticeCount_le {π : α → Bop K} (o : Bop.Orth π) {f : ι → κ → Bop K} {n : α → κ → Bop K} {y : κ → Bop K} (h : ∀ c i j, π c * (f i j * n c j) = f i j * n c j)
    (l : ∀ c j, (n c j).lattice ≤ (y j).lattice) (t) : ∑ c, matrixLatticeCount t f (n c) ≤ matrixLatticeCount t f y := by
  classical
  have d (p : Prop) [Decidable p] : Deep 0 (if p then 1 else 0 : Bop K) := by split; exacts [.one, .zero]
  refine (sum_count (f := .of fun i (p : α × κ) => f i p.2 * n p.1 p.2) o (fun c => Matrix.ext (h c))
    (fun c => ⟨.of fun p j => if p = (c, j) then 1 else 0, fun _ _ => d _, by ext1; simp [Matrix.mul_apply]⟩) t).trans (rk_mono (lead_mono le_rfl fun x i => ?_))
  obtain ⟨a, p, rfl⟩ := (mem_act _).1 i
  rw [← directSum_ball, mem_directSum_mod] at p; rw [act_lattices f y]
  convert sum_mem (t := .univ) fun c _ => ((act_lattices f (n c)).trans_le (act_mono _ (directSum_mod_mono (l c))))
    ((mem_act _).2 ⟨fun j => a (c, j), by rw [← directSum_ball]; exact mem_directSum_mod.2 fun j => p (c, j), rfl⟩) using 1
  ext; simp [Bop.onMap_toMap_apply, Fintype.sum_prod_type]

structure Close (f : ι → κ → Bop K) (s : ι ⊕ κ → Bop K) (v : ι ⊕ κ → ℝ) (ρ lo hi t δ ε : ℝ) : Prop where
  bound (j) : (s j).count (t + 14 * δ) ≤ (1 + 7 * ε) * ρ * v j
  upper : matrixLatticeCount (t + δ) f (s ∘ .inr) ≤ ρ * (hi + 10 * ε * ∑ j, v j)
  lower : ρ * lo + ∑ j, (s j).count δ ≤ matrixLatticeCount (t + 9 * δ) f (s ∘ .inr) + (1 + 11 * ε) * ρ * ∑ j, v j

theorem close_sum {π : α → Bop K} (o : Bop.Orth π) {f : ι → κ → Bop K} {s : α → ι ⊕ κ → Bop K} {v} (h : ∀ c, Close f (s c) v (ρ / Fintype.card α) lo hi t δ ε)
    (n : Fintype.card α ≠ 0) (e : ∀ c i j, π c * (f i j * s c (.inr j)) = f i j * s c (.inr j)) (d : ∀ c j, Deep 0 (s c j)) (sm : ∀ i j, Small (-δ) η (f i j))
    (err : ∀ j, Fintype.card ι * η ≤ ε * ρ * v j) (full : ∀ j, (1 - ε) * ρ * v j ≤ (∑ c, s c j).count δ) (pδ : 0 ≤ δ) (pt : 0 ≤ t) (pη : 0 ≤ η) :
    (∀ j, (∑ c, s c j).count (t + 14 * δ) ≤ (1 + 7 * ε) * ρ * v j) ∧ matrixLatticeCount (t + δ) f (fun j => ∑ c, s c (.inr j)) ≤ ρ * (hi + 10 * ε * ∑ j, v j) ∧
      ρ * (lo - 21 * ε * ∑ j, v j) ≤ matrixLatticeCount (t + 9 * δ + δ) f fun j => ∑ c, s c (.inr j) := by
  have sum {a : α → ℝ} {b} (l : ∀ c, a c ≤ ρ / Fintype.card α * b) : ∑ c, a c ≤ ρ * b := (Finset.sum_le_sum fun c _ => l c).trans_eq (by simp [field])
  have sub (t j) := Finset.le_sum_of_subadditive (Bop.count t) ((Bop.count_le_rank t (0 : Bop K)).trans (by simp)) (Bop.count_add_le t) .univ (s · j)
  have bound (j) := sum (b := (1 + 7 * ε) * v j) fun c => ((h c).bound j).trans_eq (by ring)
  refine ⟨fun j => by linarith [sub (t + 14 * δ) j, bound j], (matrixLatticeCount_sum_le ..).trans (sum (h · |>.upper)), ?_⟩
  choose y dy cy le le' using fun j => exists_row (d · j)
  have A := sum (a := fun c => ∑ j, (s c j).count δ - matrixLatticeCount (t + 9 * δ) f (s c ∘ .inr)) (b := (1 + 11 * ε) * ∑ j, v j - lo) fun c => by linarith [(h c).lower]
  have B := (sum_matrixLatticeCount_le (n := (s · ∘ .inr)) o e (fun c j => le (.inr j) c) (t + 9 * δ)).trans (tally_le (le' <| .inr ·) (dy <| .inr ·) sm pδ (by positivity))
  have C := Finset.sum_le_sum (s := .univ) fun j _ => (full j).trans (sub δ j)
  replace B := B.trans (add_le_add le_rfl (Finset.sum_le_sum (g := fun j => 9 * ε * ρ * v (.inr j)) fun j _ => by
    have := ((y (.inr j)).count_mono (s := t + 9 * δ + δ + δ) (t := t + 14 * δ) (by linarith)).trans ((cy ..).trans_le (count_le_sum ..))
    simp only [Fintype.sum_unique, Matrix.of_apply] at this; linarith [bound (.inr j), full (.inr j), err (.inr j)]))
  have D := Finset.sum_nonneg (s := .univ) fun i _ => (err (.inl i)).trans' (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at A; simp only [← Finset.mul_sum, Fintype.sum_sum_type v] at A B C D ⊢; linarith

theorem close_of_bridge {T Z} {π : α → Bop K} {p s : ι ⊕ κ → Bop K} {r U V} (B : Bridge T Z π p s r U V θ δ ε) (F : FrameComparisonHypotheses T Z π p s r δ U.rank)
    {a : ι → κ → α → Bop K} {u : κ → Bop K} {A : Matrix ι κ (Bop K)} {n : ℝ} {v : ι ⊕ κ → ℝ}
    (h : ∀ i j l, Takes T Z θ δ η (a i j l) (u j) (A i j) (r (.inr j) l) (r (.inl i) l)) (hu : ∀ j, (u j).On Zᶜ ∧ (1 - u j).rank ≤ η / n)
    (hA : ∀ i j, (A i j).On Zᶜ ∧ Deep (-δ) (A i j) ∧ p (.inl i) * A i j = A i j ∧ A i j * p (.inr j) = A i j) (l : t + 15 * δ < θ) (pt : 0 ≤ t) (hε : ε ∈ Icc 0 2⁻¹)
    (pn : 0 < n) (pρ : 0 ≤ ρ) (pη : 0 ≤ η) (ratio : |V.rank / (n * U.rank) - ρ| ≤ ε * ρ) (vol : ∀ j, n * (p j).rank ≤ v j)
    (err : ∀ j, Fintype.card ι * (η * (4 * (∑ i, π i).rank + 2 * ρ)) ≤ ε * ρ * v (.inr j)) (low : lo ≤ n * Discs.count (t + δ) A)
    (high : n * Discs.count (t + 5 * δ) A ≤ hi) : Close (fun i j => mix π (a i j)) s v ρ lo hi t δ ε := by
  have pδ := F.nonneg; have pμ := B.left.2.2; obtain ⟨e₀, e₁⟩ := hε
  obtain ⟨x, y⟩ := B.compare F h hu hA (t := t + δ) (by linarith) (by linarith) ⟨e₀, by linarith⟩
  have z (j) := B.count_le F (t := t + 14 * δ) j (by linarith)
  obtain ⟨w, pw, e⟩ : ∃ w ≥ 0, V.rank = w * (n * U.rank) := ⟨_, div_nonneg V.rank_nonneg (by positivity), (div_mul_cancel₀ _ (by positivity)).symm⟩
  rw [e, mul_div_cancel_right₀ _ (by positivity), abs_le] at ratio
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, show t + δ + 4 * δ = t + 5 * δ by ring, show t + δ + 8 * δ = t + 9 * δ by ring] at x y z
  have pv (j) : 0 ≤ v j := (mul_nonneg pn.le (Bop.rank_nonneg _)).trans (vol j)
  have bound (j) : (s j).count (t + 14 * δ) ≤ (1 + 7 * ε) * ρ * v j := by
    have k : (1 - ε) * (s j).count (t + 14 * δ) ≤ (1 + ε) * w * (n * (p j).rank) := le_of_mul_le_mul_left (by linarith [z j]) pμ
    have := pv j; grw [vol j, sub_le_iff_le_add.1 ratio.2] at k
    exact le_of_mul_le_mul_left (a := 1 - ε) (by linarith [mul_le_mul_of_nonneg_left e₁ (show 0 ≤ ε * ρ * v j by positivity)]) (by linarith)
  have S := Finset.sum_le_sum (s := .univ) fun j _ => vol j
  have C := Finset.sum_le_sum (s := .univ) fun j _ => ((s j).count_mono (show δ ≤ _ by linarith)).trans (bound j)
  have E := (Finset.sum_le_sum (s := .univ) fun j _ => err j).trans (le_add_of_nonneg_left (a := ∑ j, ε * ρ * v (.inr j))
    (Finset.sum_nonneg (s := .univ) fun i _ => mul_nonneg (mul_nonneg e₀ pρ) (pv (.inl i))))
  rw [← Fintype.sum_sum_type (ε * ρ * v ·), ← Finset.mul_sum _ v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at E
  rw [← Finset.mul_sum, Fintype.sum_sum_type] at S C
  have R := count_ranks (g := A) (a := 0) (f := 0) (f' := A) (b := (p <| .inr ·)) (fun i j => by simp [(hA i j).2.2.2]) (t + 5 * δ)
  simp only [Pi.zero_apply, Bop.rank_zero, Finset.sum_const_zero, zero_add] at R
  have P := mul_nonneg pn.le (Finset.sum_nonneg (s := .univ) fun i _ => (p (.inl i)).rank_nonneg)
  have pS := Finset.sum_nonneg (s := .univ) fun j _ => pv j
  have S' : n * ∑ j, (p (.inr j)).rank ≤ ∑ j, v j := by linarith
  replace R := (mul_le_mul_of_nonneg_left R pn.le).trans S'
  have R' := (mul_le_mul_of_nonneg_left (count_mono A (s := t + δ) (t := t + 5 * δ)) pn.le).trans R
  have er := mul_nonneg e₀ pρ; have w₂ : w ≤ 3 / 2 * ρ := by linarith [ratio.2, mul_le_mul_of_nonneg_right e₁ pρ]
  have f₁ := mul_le_mul_of_nonneg_left S' (mul_nonneg e₀ pw); have f₂ := mul_le_mul_of_nonneg_left w₂ (mul_nonneg e₀ pS)
  have f₃ := mul_le_mul_of_nonneg_left (show w ≤ 2 * ρ by linarith) (show 0 ≤ Fintype.card ι * Fintype.card κ * η by positivity)
  have f₄ := mul_le_mul_of_nonneg_left e₁ (mul_nonneg er pS); have f₅ := mul_nonneg er pS
  refine ⟨bound, ?_, ?_⟩ <;> simp only [matrixLatticeCount, Function.comp, Fintype.sum_sum_type (Bop.count δ <| s ·)]
  · rw [← sub_nonneg] at x; replace x := div_nonneg x pμ.le; field_simp at x
    grw [← high]; refine le_of_mul_le_mul_left (a := 1 - ε) ?_ (by linarith)
    linarith [mul_le_mul_of_nonneg_left R er, mul_le_mul_of_nonneg_left ratio.2 (mul_nonneg pn.le (count_nonneg (t + 5 * δ) A))]
  · rw [← sub_nonneg] at y; replace y := div_nonneg y pμ.le; field_simp at y
    grw [low]
    linarith [mul_le_mul_of_nonneg_left R' er, mul_le_mul_of_nonneg_left ratio.1 (mul_nonneg pn.le (count_nonneg (t + δ) A)), mul_le_mul_of_nonneg_left C e₀,
      mul_le_mul_of_nonneg_left S (show 0 ≤ (1 + ε) * w by positivity), mul_le_mul_of_nonneg_left ratio.2 pS]

variable {C : Common L} {P : Outline} {N : Level C P} {D : κ → Divisor (m + 1)} {E : ι → Divisor (m + 1)} {q : ι → κ → G × Pt (m + 1) → Bop K} {u : κ → Bop K}
  {A : Matrix ι κ (Bop K)} {O : Set G} {r : ℝ} {Y : Set (G × Pt (m + 1))}

theorem count_map_perm (g : Equiv.Perm Site) (t) (A : Matrix ι κ (Bop K)) : Discs.count t (A.map (g • ·)) = Discs.count t A := by
  have := congrArg (rk <| lead t ·) (move_act (toMap A) g (ball 0))
  simpa [Discs.count, Bop.perm_toMap] using this.symm

theorem ActsAt.exists_off (h : ActsAt N D E q Y O r θ η u A) {pt : α → _} (mem : ∀ l, pt l ∈ Y ∧ ‖(pt l).2.base - P.area.centre‖ ≤ r) {T R : Set Site} (cT : T.Countable)
    (cR : R.Countable) (dj : Disjoint R T) (sub : C.room 4 ⊆ T) (o : ∀ i j l, (q i j (pt l)).On R) : ∃ (F : Set Site) (g : Equiv.Perm Site), F.Countable ∧ Disjoint F T ∧ R ⊆ F ∧
      (∀ s ∈ C.room 4, g s = s) ∧ (∀ j, (g • u j).On (T ∪ F)) ∧ ∀ i j, (g • A i j).On (T ∪ F) ∧ ∀ l, ∃ c : Bop K, c.On F ∧ (1 - c).rank ≤ η ∧
        Cells.Low (op (c * (q i j (pt l) * g • u j)) • N.frame (D j) - op (c * (g • A i j * g • u j)) • N.frame (E i)) ((pt l).1 • O)
          {z | Cells.apart (pt l).2 z ≤ r ∧ z.base ∈ P.disc N.depth} θ := by
  choose c hc low using fun i j l => h.low i j _ (mem l).1 (mem l).2
  obtain ⟨S, cS, ou, oA, oc⟩ := exists_many ((eventually_all.2 (many_on <| u ·)).and ((many_entries A).and (eventually_all.2 fun l => many_entries (.of (c · · l)))))
  obtain ⟨Q, cQ, iQ, dQ⟩ := Stage.exists_room (cT.union cR)
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := Q) ((C.countable 4).union cR) cS (by rwa [(dQ.mono_left (union_subset_union_left _ sub)).symm.sdiff_eq_left])
  have f (s) (i : s ∈ C.room 4) := fix s (.inl i)
  have on {a : Bop K} (o : a.On S) : (g • a).On (C.room 4 ∪ (R ∪ Q)) := (o.perm g).mono (into.trans (union_assoc .. ▸ union_subset_union_left _ inter_subset_right))
  refine ⟨R ∪ Q, g, cR.union cQ, dj.union_left (dQ.mono_left subset_union_left).symm, subset_union_left, f, fun j => (on (ou j)).mono (union_subset_union_left _ sub), fun i j =>
    ⟨(on (oA i j)).mono (union_subset_union_left _ sub), fun l => ⟨g • c i j l, ?_, by simpa [smul_sub] using (Bop.rank_perm g _).trans_le (hc i j l).rank, ?_⟩⟩⟩
  · exact ((on (oc l i j)).inter ((hc i j l).off.perm g)).mono (by simp [image_compl_eq g.bijective, Site.image_of_fix f, ← sdiff_eq])
  have k (D) {a : Bop K} (o : a.On (C.room 4)ᶜ) := (N.sec (1, 0) D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
  have f' (s) (i : s ∈ L.sites) := f s (C.sites_subset 4 i)
  simpa only [_root_.map_sub, _root_.map_smul, k _ (hc i j l).off, k _ ((o i j l).mono (dj.mono_right sub).subset_compl_right), smul_smul, ← op_mul, (L.copy g f').smul,
    fun D => (N.sec (1, 0) D D).on_fn.copy_eq f' fun s i => f s (C.room.mono (by simp) i), smul_mul', (o i j l).fixed fun s i => fix s (.inr i), mul_assoc]
    using (Setting.le_copy f').2 (low i j l)

end SteinbergForms.Filling.Stokes
