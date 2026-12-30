import Gln.GaussianModel.MaassForms.Line.Interpolation.Defs
import Gln.GaussianModel.MaassForms.Line.Interpolation.CellLists

noncomputable section
namespace Maass.Frame
open GaussianFoundations Finset Filter Line
variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] {T : Frame k G P} {α : Profile G}
  {l l' : Filter P} {A A' : P → k.Sub Unit} {a δ δ' : ℝ} {S Y : k.Sub Unit} {n : ℕ} {x : ℕ → P}

def _root_.Maass.Line.IsList (α : Profile G) (n : ℕ) (x : ℕ → P) : Prop := (range n : Set ℕ).PairwiseDisjoint fun i => α.about (x i)

theorem _root_.Maass.Line.exists_list (α : Profile G) {p : P → Prop} (h : ∃ᶠ x in far G P, p x) : ∃ x, (∀ i, p (x i)) ∧ ∀ n, IsList α n x :=
  (Divisor.exists_disjoint_cells α h).imp fun _ h => ⟨h.1, fun _ => h.2.set_pairwise _⟩

theorem _root_.Maass.Line.eventually_le_of_lists {p : P → Prop} {f : P → ℝ} {c : ℝ} (z : 0 < n)
    (h : ∀ x, (∀ i, p (x i)) → IsList α n x → ∑ i ∈ range n, f (x i) ≤ n * c) : ∀ᶠ x in far G P, p x → f x ≤ c := by
  by_contra! f
  obtain ⟨x, m, d⟩ := exists_list α f
  exact (h x (fun i => (m i).1) (d n)).not_gt (by simpa using sum_lt_sum_of_nonempty (nonempty_range_iff.2 z.ne') fun i _ => (m i).2)

namespace Interpolates
variable (h : T.Interpolates α l A a δ S)
include h

theorem rk_pos : 0 < T.unit * T.width := mul_pos T.unit_pos h.pos

theorem exists_nat : ∃ n : ℕ, 0 < n ∧ 0 < α.mass ∧ T.width = n * α.mass := by
  obtain ⟨n, e⟩ := h.multiple
  have p := e ▸ h.pos
  exact ⟨n, Nat.cast_pos.1 (pos_of_mul_pos_left p α.mass_nonneg), pos_of_mul_pos_right p n.cast_nonneg, e⟩

theorem mono (m : l' ≤ l) (d : δ ≤ δ') : T.Interpolates α l' A a δ' S :=
  have := T.unit_pos; have := h.pos; have := α.mass_nonneg
  ⟨m.trans h.far, h.pos, h.multiple, h.le, le_trans (by gcongr) h.le_rk, (h.follows.filter_mono m).mono fun _ f => ⟨f.1, f.2.1, f.2.2.trans (by gcongr)⟩⟩

theorem near {a' ε : ℝ} (r : a' ≤ a + ε) (e : ∀ᶠ x in l, On T.sitesᶜ (A' x) ∧ rk (A' x) = a' ∧ exc (A x) (A' x) ≤ ε) :
    T.Interpolates α l A' a' (δ + ε) S := by
  refine ⟨h.far, h.pos, h.multiple, h.le, le_trans (mul_le_mul_of_nonneg_right (by linarith) h.rk_pos.le) h.le_rk, ?_⟩
  filter_upwards [h.follows, e] with x f e
  exact ⟨e.1, e.2.1, by linarith [excess_mark_le₂ T (α.about x) h.le f.1 e.1, f.2.2, congr(T.unit * $(Divisor.mass_about α x) * exc (A x) (A' x)),
    mul_le_mul_of_nonneg_left e.2.2 (mul_nonneg T.unit_pos.le α.mass_nonneg)]⟩

theorem move (g : Equiv.Perm Site) : (T.move g).Interpolates α l (fun x => perm g (A x)) a δ (perm g S) :=
  ⟨h.far, h.pos, h.multiple, by simpa using h.le, by simpa using h.le_rk, h.follows.mono fun x f =>
    ⟨by simpa [Set.image_compl_eq g.bijective] using On.image f.1 g, by simpa using f.2.1, by simpa using ((perm g).excess_hom_eq _ _).trans_le f.2.2⟩⟩

theorem map {k' : Lin} [Tensor k'] (j : Galois.SitedFieldEmbedding k k') : (T.map j).Interpolates α l (fun x => j (A x)) a δ (j S) :=
  ⟨h.far, h.pos, h.multiple, by simpa using h.le, by simpa using h.le_rk, h.follows.mono fun x f =>
    ⟨j.on f.1, by simpa using f.2.1, by simpa using (j.excess_hom_eq _ _).trans_le f.2.2⟩⟩

theorem inf {R : Set Site} {Q : k.Sub Unit} (q : On R Q) (d : Disjoint R T.sites) (s : On Rᶜ S) (o : ∀ᶠ x in l, On Rᶜ (A x)) :
    T.Interpolates α l (fun x => A x ⊓ Q) (a * rk Q) (δ * rk Q) (S ⊓ Q) := by
  refine ⟨h.far, h.pos, h.multiple, inf_le_left.trans h.le, ?_, ?_⟩
  · rw [Indep.rk_inf (On.indep_compl q s).symm]; linarith [mul_le_mul_of_nonneg_right h.le_rk (rk_nonneg Q)]
  filter_upwards [h.follows, o] with x f o
  have q' := On.compl q d.symm
  have t := On.compl (T.on_K (α.about x)) d
  refine ⟨(On _).inf f.1 q', by rw [Indep.rk_inf (On.indep_compl q o).symm, f.2.1], ?_⟩
  have a := excess_inf_mark_le T (S := S ⊓ Q) (α.about x) q' f.1
  have b := excess_product₂ q (Class.bot _) s ((On _).sup t o)
  rw [inf_right_idem] at a; rw [inf_comm, bot_sup_eq, excess_bot₂] at b
  linarith [mul_le_mul_of_nonneg_right f.2.2 (rk_nonneg Q)]

theorem lists : ∃ s ∈ l, ∀ Y, On T.sitesᶜ Y → ∀ (n : ℕ) x, T.width = n * α.mass → IsList α n x → (∀ i < n, x i ∈ s) →
    n * (exc S Y / (T.unit * T.width) - δ) ≤ ∑ i ∈ range n, exc (A (x i)) Y ∧
      ∑ i ∈ range n, exc (A (x i)) Y ≤ n * (exc S Y / (T.unit * T.width) + 2 * δ) := by
  refine ⟨_, h.follows, fun Y y n x e d m => ?_⟩
  simp only [← mem_range, Set.mem_ofPred_eq] at m
  have p : 0 < T.unit * α.mass := mul_pos T.unit_pos h.exists_nat.choose_spec.2.1
  have w : T.width ≤ ∑ i ∈ range n, (α.about (x i)).mass := by simp [e]
  have c := div_mul_cancel₀ (exc S Y) h.rk_pos.ne'
  have r := h.le_rk
  generalize exc S Y / (T.unit * T.width) = t at c
  rw [e] at c r
  constructor <;> refine le_of_mul_le_mul_left ?_ p
  · have := (excess_le_sum_of_pairwiseDisjoint T d w h.le y).trans (sum_le_sum fun i k => (excess_mark_le₂ T _ h.le (m i k).1 y).trans (add_le_add (m i k).2.2 le_rfl))
    simp only [Divisor.mass_about, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at this
    linarith
  · have := (rk_le_sum T (S := S ⊓ Y) (A := fun i => A (x i) ⊓ Y) d w (inf_le_left.trans h.le) fun i k => (On _).inf (m i k).1 y).trans
      (sum_le_sum (g := fun i => δ * (T.unit * α.mass) + T.unit * α.mass * (a - exc (A (x i)) Y)) fun i k =>
        add_le_add ((excess_inf_mark_le T _ y (m i k).1).trans (m i k).2.2) (by simp [excess_eq_rank_sub_rank_inf₂, (m i k).2.1]))
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at this
    linarith [excess_eq_rank_sub_rank_inf₂ S Y]

theorem eventually_excess_le₂ (y : On T.sitesᶜ Y) : ∀ᶠ x in l, exc (A x) Y ≤ exc S Y / (T.unit * T.width) + 2 * δ := by
  obtain ⟨s, m, b⟩ := h.lists
  obtain ⟨n, z, -, e⟩ := h.exists_nat
  exact Eventually.mp m (h.far (eventually_le_of_lists (f := fun x => exc (A x) Y) z fun x p d => (b Y y n x e d fun i _ => p i).2))

theorem eventually_le_excess (y : On T.sitesᶜ Y) : ∀ᶠ x in l, exc S Y / (T.unit * T.width) - δ ≤ exc (A x) Y := by
  obtain ⟨s, m, b⟩ := h.lists
  obtain ⟨n, z, -, e⟩ := h.exists_nat
  filter_upwards [m, h.far (eventually_le_of_lists (f := fun x => -exc (A x) Y) (c := -(exc S Y / (T.unit * T.width) - δ)) (p := (· ∈ s)) z
    fun x p d => by rw [sum_neg_distrib]; linarith [(b Y y n x e d fun i _ => p i).1])] with x m b using neg_le_neg_iff.1 (b m)

theorem rk_le [l.NeBot] : rk S ≤ (a + δ) * (T.unit * T.width) := by
  obtain ⟨x, b, f⟩ := ((h.eventually_le_excess (Class.bot _)).and h.follows).exists
  rw [excess_bot₂, excess_bot₂, f.2.1] at b
  rw [← div_le_iff₀ h.rk_pos]; linarith

end Interpolates

theorem exists_follows {s : Set P} {X : k.Sub Unit} {c : ℝ} (z : 0 < n)
    (h : ∀ x, (∀ i < n, x i ∈ s) → IsList α n x → exc X ((range n).inf fun i => T.K (α.about (x i)) ⊔ A (x i)) ≤ n * c) (p : 0 ≤ c)
    (u : ∃ᶠ x in far G P, x ∈ s) : ∃ S ≤ X, rk X - n * c ≤ rk S ∧ ∀ᶠ x in far G P, x ∈ s → exc S (T.K (α.about x) ⊔ A x) ≤ c := by
  let M (x : P) := T.K (α.about x) ⊔ A x
  have ext {j x y} (d : IsList α j x) (f : ∀ i ∈ range j, Disjoint (α.about y) (α.about (x i))) :
      IsList α (j + 1) (Function.update x j y) ∧ (range (j + 1)).inf (fun i => M (Function.update x j y i)) = M y ⊓ (range j).inf fun i => M (x i) := by
    refine ⟨fun a m b m' ne => ?_, by rw [range_add_one, inf_insert, Function.update_self]; congr 1; exact inf_congr rfl (by grind)⟩
    have := @d a; have := f a; have := fun m => (f b m).symm
    simp only [coe_range, Set.mem_Iio, Function.onFun, mem_range] at *; grind
  have next {p : P → Prop} (j) (x : ℕ → P) (u : ∃ᶠ y in far G P, p y) :=
    (u.and_eventually ((eventually_all_finset (range j)).2 fun i _ => Divisor.eventually_disjoint α (α.about (x i)))).exists
  have short {j} (l : j ≤ n) : ∀ x, (∀ i < j, x i ∈ s) → IsList α j x → exc X ((range j).inf fun i => M (x i)) ≤ n * c := by
    induction l using Nat.decreasingInduction with
    | self => exact h
    | of_succ j _ ih =>
      intro x m d
      obtain ⟨y, m', f⟩ := next j x u
      refine le_trans ?_ (ih _ (by grind) (ext d f).1)
      rw [(ext d f).2]; exact excess_mono₃ le_rfl inf_le_right
  by_contra! bad
  have (j) (l : j ≤ n) : ∃ x, (∀ i < j, x i ∈ s) ∧ IsList α j x ∧ (0 < j → j * c < exc X ((range j).inf fun i => M (x i))) := by
    induction j with
    | zero => exact ⟨fun _ => u.exists.choose, by simp [IsList]⟩
    | succ j ih =>
      obtain ⟨x, m, d, b⟩ := ih (by omega)
      have r := short (by omega) x m d
      obtain ⟨y, m', f⟩ := next j x (bad (X ⊓ (range j).inf fun i => M (x i)) inf_le_left (by rw [excess_eq_rank_sub_rank_inf₂] at r; linarith))
      refine ⟨_, by grind, (ext d f).1, fun _ => ?_⟩
      have : j * c ≤ exc X ((range j).inf fun i => M (x i)) := by obtain rfl | z := j.eq_zero_or_pos; simp; exact (b z).le
      rw [(ext d f).2, excess_inf₂]; push_cast; linarith [m'.2]
  obtain ⟨x, m, d, b⟩ := this n le_rfl
  exact (h x m d).not_gt (b z)

theorem exists_interpolates {s : Set P} (p : 0 < T.width) (e : T.width = n * α.mass) (d : 0 ≤ δ) (u : ∃ᶠ x in far G P, x ∈ s)
    (o : ∀ x ∈ s, On T.sitesᶜ (A x) ∧ rk (A x) = a)
    (h : ∀ x y, (∀ i < n, x i ∈ s) → (∀ i < n, y i ∈ s) → IsList α n x → IsList α n y → (a - δ) * (T.unit * T.width) ≤
      rk (T.K 0 ⊓ ((range n).inf fun i => T.K (α.about (x i)) ⊔ A (x i)) ⊓ (range n).inf fun i => T.K (α.about (y i)) ⊔ A (y i))) :
    ∃ S, T.Interpolates α (far G P ⊓ 𝓟 s) A a (2 * δ) S := by
  obtain ⟨x, m, l⟩ := exists_list α u
  have z : 0 < n := Nat.cast_pos.1 (pos_of_mul_pos_left (e ▸ p) α.mass_nonneg)
  replace h y m' := h x y (fun i _ => m i) m' (l n)
  set X := T.K 0 ⊓ (range n).inf fun i => T.K (α.about (x i)) ⊔ A (x i)
  have r : rk X ≤ a * (T.unit * T.width) := (rk_le_sum T (l n) (by simp [e]) inf_le_left fun i _ => (o _ (m i)).1).trans <| by
    rw [sum_congr rfl (g := fun _ => T.unit * α.mass * a) fun i k => by
      rw [excess_eq_zero₂.2 (inf_le_right.trans (inf_le k)), (o _ (m i)).2]; simp]
    simp only [sum_const, card_range, nsmul_eq_mul, e]; linarith
  rw [e] at r h
  obtain ⟨S, le, b, f⟩ := T.exists_follows (X := X) (A := A) (α := α) (c := δ * (T.unit * α.mass)) z
    (fun y m l => by rw [excess_eq_rank_sub_rank_inf₂]; linarith [h y m l]) (mul_nonneg d (mul_nonneg T.unit_pos.le α.mass_nonneg)) u
  refine ⟨S, inf_le_left, p, ⟨n, e⟩, le.trans inf_le_left, ?_, eventually_inf_principal.2 (f.mono fun y f m => ⟨(o y m).1, (o y m).2,
    (f m).trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg T.unit_pos.le α.mass_nonneg))⟩)⟩
  rw [e]; linarith [(h x (fun i _ => m i) (l n)).trans (rk_mono inf_le_left)]

end Maass.Frame
