import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LengthError

noncomputable section

namespace FormsAsCovers.Summit.Prime.Tuple
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd)
open Ground.Cell (limit)
open Generic (Scale reach)

local notation "late" => hyperfilter ℕ

open Inner.Folding.Deep (tuple_koszulLength_le_add_dist)

variable {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} (h : B.SplitsAt tripleUltrafilter) {C ε : ℝ} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

section
variable {c : B.Cell tripleUltrafilter} {X Y Z : c.Sub} (x : V.IsTrue c X) (y : V.IsTrue c Y)

include x in
theorem true_keeps_d (m) : Keeps (c.loc m (A.ι V.d)) (X m) := let ⟨_, _, far, _, k⟩ := x; k _ V.d_mem (V.d_lies.mono far.subset_compl_right) m

include h x y in
theorem tendsto_homology (l : X ≤ Y) : Tendsto (fun m => homology (c.loc m (A.ι V.d)) (X m) (Y m)) late (𝓝 (V.cellKoszulLength c X Y)) :=
  (V.tendsto_irregularity_cellKoszulLength X Y).congr fun m => (homology_eq (V.loc_sq h) (l m) (true_keeps_d x m) (true_keeps_d y m)).symm

include h x y in
theorem bracket_defect_nonneg (l : X ≤ Y) : 0 ≤ V.cellKoszulLength c X Y := ge_of_tendsto' (tendsto_homology h x y l) fun _ => exc_nonneg ..

include y in
theorem bracket_defect_subadditive (l : X ≤ Y) (k : Y ≤ Z) : V.cellKoszulLength c X Z ≤ V.cellKoszulLength c X Y + V.cellKoszulLength c Y Z :=
  le_of_tendsto_of_tendsto' (V.tendsto_irregularity_cellKoszulLength ..) ((V.tendsto_irregularity_cellKoszulLength ..).add (V.tendsto_irregularity_cellKoszulLength ..)) fun m => by
    have := excess_mono₃ (le_refl (img (c.loc m (A.ι V.d)) (Z m))) (sup_le (true_keeps_d y m) (l m))
    simp only [irregularity, exc, ← sup_assoc, sup_eq_left.2 (img_mono (k m))] at this ⊢; linarith

end

theorem IsKernel.cellKoszulLength_bot_eq_irr_ker {T z} (h : B.SplitsAt tripleUltrafilter) (k : V.IsKernel T z) (c : B.Cell tripleUltrafilter) : V.IsTrue c (c.space (A.ι z)) ∧ V.cellKoszulLength c ⊥ (c.space (A.ι z)) = V.irr z.ker :=
  ⟨c.part_ker z ▸ IsSub.isTrue h ⟨_, k.isSubOn⟩, by rw [Tuple.cellKoszulLength, ← c.part_ker, c.limit_part h, show limit (⊥ : c.Sub) = ⊥ from ultralimit_bot .., Tuple.irregularity_emb']; try rfl⟩

theorem IsKernel.irr_nonneg' {T z} (h : B.SplitsAt tripleUltrafilter) (k : V.IsKernel T z) (c : B.Cell tripleUltrafilter) : 0 ≤ V.irr z.ker := (k.cellKoszulLength_bot_eq_irr_ker h c).2 ▸ bracket_defect_nonneg h .bot (k.cellKoszulLength_bot_eq_irr_ker h c).1 bot_le

include h in
theorem space_top (c : B.Cell tripleUltrafilter) (m) : c.space (0 : UltraPower B.E tripleUltrafilter) m = ⊤ := by
  obtain ⟨a, -, -, ⟨-, l⟩, e⟩ := h.exists_space (x := 0) (.of_fixed smul_zero) Set.countable_empty
  rw [← e, ← h.loc_mk, show UltraPower.mk tripleUltrafilter a.1 = 1 from (eq_of_norm_sub_le_zero (l.trans_eq norm_zero)).symm, show c.loc m 1 = 1 from (h.loc c m).map_one]; simp

theorem ker_zero' : (0 : Op A.L).ker = ⊤ := by ext; simp

theorem kernel_zero (V : Tuple A) : V.IsKernel ∅ 0 := ⟨by simp, by simp, .of_fixed smul_zero, fun _ _ _ => keeps_ker.2 ⟨0, by simp⟩⟩

omit [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] in
def Loose.more {V' : Tuple A} (T : V'.Loose C ε) (le : V'.ops ⊆ V.ops) (e : V'.d = V.d) : V.Loose C ε :=
  have true {c X} : V.IsTrue c X → V'.IsTrue c X := fun ⟨T, few, d, sub, keeps⟩ => ⟨T, few, d, sub, fun x n => keeps x (le n)⟩
  have ker {T z} (o : V.IsKernel T z) : V'.IsKernel T z := ⟨o.1, o.2, o.3, fun x n => o.4 x (le n)⟩
  have flaw : V.cellKoszulLength = V'.cellKoszulLength := by unfold Tuple.cellKoszulLength; rw [e]
  have irr : V.irr = V'.irr := by unfold Tuple.irr; rw [e]
  ⟨T.t, fun x y => T.bound (true x) (true y), fun x y x' y' => T.near (true x) (true y) (true x') (true y'), fun x y z => T.add (true x) (true y) (true z),
    fun c => (T.upper c).imp fun _ k _ _ x y l => let ⟨p, q, r⟩ := k (true x) (true y) l; ⟨flaw ▸ p, fun _ z => q _ (true z), fun _ _ x y => r _ _ (true x) (true y)⟩,
    fun x y => flaw ▸ T.iso (true x) (true y), fun p o d => irr ▸ T.piece p (ker o) d, fun c _ _ _ _ o l e => irr ▸ T.spectator c (ker o) l e,
    fun c _ q γ _ same x y => flaw ▸ T.twist c q γ (fun m x n => same m x (le n)) (true x) (true y)⟩

variable (V C ε) in
structure Brackets where
  σ (s : ℤˣ) (c : B.Cell tripleUltrafilter) (X Y : c.Sub) : ℝ
  zero (s c X) : σ s c X X = 0
  near₁ {c X Y X' Y'} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c X' → V.IsTrue c Y' → X ≤ X' → Y ≤ Y' → ∀ s,
    |σ s c X Y - σ s c X' Y'| ≤ exc (limit Y) (limit X) + exc (limit Y') (limit X') - 2 * exc (limit Y) (limit X')
  add (s) {c X Y Z} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c Z → X ≤ Y → Y ≤ Z → σ s c X Z ≤ σ s c X Y + σ s c Y Z
  close {c X Y} : V.IsTrue c X → V.IsTrue c Y → X ≤ Y → |σ 1 c X Y + σ (-1) c X Y| ≤ C * (V.cellKoszulLength c X Y + ε * (rk (limit Y) - rk (limit X)))
  agree {c c' : B.Cell tripleUltrafilter} {T U z Z Z'} : V.IsKernel T z → U.Countable → Disjoint (B.sites ∪ T) U → c.IsSub U Z → c.IsSub U Z' → Z ≤ Z' →
    (∀ᶠ m in late, ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → exc (img (c.loc m w) (Z' m)) (Z m) = exc (Z' m) (Z m) * ‖c'.loc m w‖) →
      |σ (-1) c (c.space (A.ι z) ⊓ Z) (c.space (A.ι z) ⊓ Z') - (rk (limit Z') - rk (limit Z)) * σ (-1) c' ⊥ (c'.space (A.ι z))| ≤
        C * (V.irr z.ker + V.irr ⊤ + ε) * (rk (limit Z') - rk (limit Z))
  twist {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) {π} (q : 𝒰.map π = tripleUltrafilter) (γ : I → B.G) {X : c.Sub} :
    (∀ m, ∀ a ∈ V.ops, ((c.twist γ).along π q).loc m (A.ι a) = (c.along π q).loc m (A.ι a)) → V.IsTrue (c.along π q) X → V.IsTrue ((c.twist γ).along π q) X →
      |σ (-1) ((c.twist γ).along π q) ⊥ X - σ (-1) (c.along π q) ⊥ X| ≤ C * (V.cellKoszulLength (c.along π q) ⊥ X + ε * rk (limit X))

namespace Brackets
variable (b : V.Brackets C ε) {c : B.Cell tripleUltrafilter} {X Y : c.Sub}

theorem near {X₁ Y₁} (x : V.IsTrue c X) (y : V.IsTrue c Y) (x₁ : V.IsTrue c X₁) (y₁ : V.IsTrue c Y₁) (s) :
    |b.σ s c X Y - b.σ s c X₁ Y₁| ≤ dist (limit X) (limit X₁) + dist (limit Y) (limit Y₁) := by
  have u := (x.lattice x₁).2; have v := (y.lattice y₁).2
  grw [abs_sub_le _ (b.σ s c (X ⊔ X₁) (Y ⊔ Y₁)), b.near₁ x y u v le_sup_left le_sup_left, abs_sub_comm, b.near₁ x₁ y₁ u v le_sup_right le_sup_right]
  rw [show limit (X ⊔ X₁) = limit X ⊔ limit X₁ from ultralimit_sup .., show limit (Y ⊔ Y₁) = limit Y ⊔ limit Y₁ from ultralimit_sup .., dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  have k (X Y X₁ Y₁ : c.L.Sub Unit) : exc Y X + exc (Y ⊔ Y₁) (X ⊔ X₁) - 2 * exc Y (X ⊔ X₁) ≤ exc X₁ X + exc Y₁ Y := by
    have e (X Y : c.L.Sub Unit) : exc (X ⊔ Y) X = exc Y X := by simp [exc, sup_comm]
    linarith [excess_triangle₄ Y (X ⊔ X₁) X, excess_triangle₄ (Y ⊔ Y₁) Y (X ⊔ X₁), e X X₁, e Y Y₁]
  have := k (limit X₁) (limit Y₁) (limit X) (limit Y); rw [sup_comm (limit X₁), sup_comm (limit Y₁)] at this
  linarith [k (limit X) (limit Y) (limit X₁) (limit Y₁)]

set_option maxHeartbeats 600000 in
def loose (C0 : 0 ≤ C) (small : ε ∈ Set.Icc 0 1) : V.Loose 1 ε :=
  have pos : 0 < 4 * C + 1 := by positivity
  have scaled {u v r e : ℝ} (k : |u - r * v| ≤ C * e) (z : 0 ≤ e) : |-u / (4 * C + 1) - r * (-v / (4 * C + 1))| ≤ e := by
    rw [show -u / (4 * C + 1) - r * (-v / (4 * C + 1)) = -(u - r * v) / (4 * C + 1) by ring, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]; linarith [mul_nonneg C0 z]
  have near {c : B.Cell tripleUltrafilter} {X Y X' Y'} (x : V.IsTrue c X) (y : V.IsTrue c Y) (x' : V.IsTrue c X') (y' : V.IsTrue c Y') :
      |b.σ (-1) c X Y - b.σ (-1) c X' Y'| ≤ (4 * C + 1) * (dist (limit X) (limit X') + dist (limit Y) (limit Y')) :=
    (b.near x y x' y' _).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have mono {c : B.Cell tripleUltrafilter} {X Y : c.Sub} (l : X ≤ Y) : limit X ≤ limit Y := ultralimit_mono₄ (by first | exact l | exact .of_forall l)
  have size {c : B.Cell tripleUltrafilter} {X Y} (x : V.IsTrue c X) (y : V.IsTrue c Y) (l : X ≤ Y) : 0 ≤ V.cellKoszulLength c X Y + ε * (rk (limit Y) - rk (limit X)) :=
    add_nonneg (bracket_defect_nonneg h x y l) (mul_nonneg small.1 (sub_nonneg.2 (rk_mono (mono l))))
  have bot (c : B.Cell tripleUltrafilter) : limit (⊥ : c.Sub) = ⊥ := ultralimit_bot ..
  have true (c : B.Cell tripleUltrafilter) {x : Op A.L} (k : V.IsSub x.ker) : V.IsTrue c (c.space (A.ι x)) := c.part_ker x ▸ k.isTrue h
  have lim (c : B.Cell tripleUltrafilter) (x : Op A.L) : limit (c.space (A.ι x)) = c.emb A x.ker := c.part_ker x ▸ c.limit_part h _
  have irr (c : B.Cell tripleUltrafilter) {T z} (k : V.IsKernel T z) : 0 ≤ V.irr z.ker + V.irr ⊤ + ε :=
    add_nonneg (add_nonneg (k.irr_nonneg' h c) (by simpa [ker_zero'] using (kernel_zero V).irr_nonneg' h c)) small.1
  { t := fun c X Y => -b.σ (-1) c X Y / (4 * C + 1)
    bound := fun {c X Y} x y l => by
      have := near x y x x
      rwa [b.zero, dist_self, dist_comm, dist_of_le (mono l), sub_zero, zero_add, ← div_le_iff₀' pos, ← abs_of_pos pos, ← abs_neg, ← abs_div] at this
    near := fun x y x' y' _ _ => by rw [div_add' _ _ _ pos.ne']; gcongr; linarith [neg_le_of_abs_le (near x y x' y')]
    add := fun x y z l k => by rw [← add_div]; gcongr ?_ / _; linarith [b.add (-1) x y z l k]
    upper := fun c => by
      let u (X Y : c.Sub) := (b.σ 1 c X Y + C * (V.cellKoszulLength c X Y + ε * (rk (limit Y) - rk (limit X)))) / (4 * C + 1)
      have short {X Y X' Y'} (x : V.IsTrue c X) (y : V.IsTrue c Y) (x' : V.IsTrue c X') (y' : V.IsTrue c Y') :
          u X Y ≤ u X' Y' + (dist (limit X) (limit X') + dist (limit Y) (limit Y')) := by
        have : rk (limit Y) - rk (limit X) ≤ rk (limit Y') - rk (limit X') + (dist (limit X) (limit X') + dist (limit Y) (limit Y')) := by
          simp only [dist_eq_excess_add_excess]; linarith [rk_le_rk_add_excess (limit Y) (limit Y'), rk_le_rk_add_excess (limit X') (limit X), exc_nonneg (limit X) (limit X'), exc_nonneg (limit Y') (limit Y)]
        have ε0 := small.1
        simp only [u]; rw [div_add' _ _ _ pos.ne']; gcongr ?_ / _
        grw [tuple_koszulLength_le_add_dist _ X Y X' Y', this, mul_add ε, mul_le_of_le_one_left (b := dist (limit X) (limit X') + _) (by positivity) small.2]
        linarith [le_of_abs_le (b.near x y x' y' 1)]
      have each X₀ Y₀ : ∃ v, ∀ {X Y}, V.IsTrue c X → V.IsTrue c Y → limit X = X₀ → limit Y = Y₀ → v = u X Y := by
        by_contra! no
        obtain ⟨X, Y, x, y, rfl, rfl, -⟩ := no 0
        obtain ⟨X', Y', x', y', e, f, n⟩ := no (u X Y)
        exact n (le_antisymm (by simpa only [e, f, dist_self, add_zero] using short x y x' y') (by simpa only [e, f, dist_self, add_zero] using short x' y' x y))
      choose v e using each
      replace e {X Y} x y := @e _ _ X Y x y rfl rfl
      refine ⟨v, fun X Y x y l => ⟨?_, fun Z z k => ?_, fun X' Y' x' y' _ => by rw [e x y, e x' y']; exact short x y x' y'⟩⟩
      · have := abs_le.1 (b.close x y l)
        rw [e x y, ← sub_div]
        exact ⟨div_nonneg (by linarith) pos.le, (div_le_iff₀ pos).2 (by linarith [size x y l, mul_nonneg C0 (size x y l)])⟩
      · rw [e x y, e x z, e y z, ← add_div]; refine div_le_div_of_nonneg_right ?_ pos.le; grw [bracket_defect_subadditive y l k]; linarith [b.add 1 x y z l k]
    iso := fun {c X Y} x y => by
      have := b.near₁ (x.lattice y).1 x y (x.lattice y).2 inf_le_right le_sup_left (-1)
      rw [show limit (X ⊔ Y) = limit X ⊔ limit Y from ultralimit_sup .., show limit (X ⊓ Y) = limit X ⊓ limit Y from ultralimit_inf .., excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂,
        show exc (limit X ⊔ limit Y) (limit Y) = exc (limit X) (limit Y) by simp [exc], two_mul, sub_self, abs_nonpos_iff, sub_eq_zero] at this
      rw [this, sub_self, abs_zero, one_mul]; exact size y (x.lattice y).2 le_sup_right
    piece := fun {c c' T U Z Z' z} k o far => by
      rw [one_mul]
      refine scaled ((b.agree o k.1 far k.left k.right k.le ?_).trans_eq (mul_assoc ..)) (mul_nonneg (irr c o) (sub_nonneg.2 (rk_mono (mono k.le))))
      have top (c : B.Cell tripleUltrafilter) m : c.space (0 : UltraPower B.E tripleUltrafilter) m = ⊤ := space_top h c m
      exact (h.excess_piece_eq_mul_rk k (x := 0) (.of_fixed smul_zero)).mono fun m e w loc off => by simpa [top] using e loc off (by simp [top, Keeps])
    spectator := fun c T x y z o l e => by
      obtain ⟨U, sub, u, l⟩ := l.exists_countable
      have far := Set.subset_compl_iff_disjoint_left.1 sub; have out := far.mono_left Set.subset_union_left
      have v : V.IsKernel U z := ⟨u, out, l.mono Set.subset_union_right, fun a _ o => keeps_ker.2 ⟨_, Apart.commute ⟨U, l, o⟩⟩⟩
      have both := ((true c ⟨_, o.isSubOn⟩).lattice (true c ⟨_, v.isSubOn⟩)).1
      have := near .bot (true c (x := y) (e ▸ (Tuple.IsSub.lattice ⟨_, o.isSubOn⟩ ⟨_, v.isSubOn⟩).1)) .bot both
      rw [show limit (c.space (A.ι x) ⊓ c.space (A.ι z)) = limit _ ⊓ limit _ from ultralimit_inf .., lim, lim, lim, e, show c.emb A (x.ker ⊓ z.ker) = c.emb A x.ker ⊓ c.emb A z.ker by simp, dist_self, dist_self, add_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      have key := b.agree (c' := c) (Z := ⊥) o u far .bot (c.isSub_space u (A.ι.lies_iff.2 l)) bot_le <| .of_forall fun m w loc off => by
        have top : c.space (0 : UltraPower B.E tripleUltrafilter) m = ⊤ := space_top h c m
        simpa [top] using h.rk_spectator (x := 0) c m loc u off (.of_fixed smul_zero) (A.ι.lies_iff.2 l)
      rw [inf_bot_eq, show rk (limit (c.space (A.ι z))) - rk (limit (⊥ : c.Sub)) = 1 - ‖z‖ by simp [lim, bot, Op.rk_ker], mul_assoc] at key
      rw [this, one_mul]; exact scaled key (mul_nonneg (irr c o) (sub_nonneg.2 (Laurent.rank_le_one z)))
    twist := fun c π q γ X same x x' => by
      simpa only [one_mul] using scaled (r := 1) ((congrArg (|_ - ·|) (one_mul _)).trans_le (b.twist c q γ same x x')) (add_nonneg (bracket_defect_nonneg h .bot x bot_le) (mul_nonneg small.1 (rk_nonneg _))) }

end Brackets

end FormsAsCovers.Summit.Prime.Tuple
