import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightnessPersistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.CommonGenerators

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset Row Filter Topology Slices

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g : Point}
  {I J N T A B Y Z : W.Part} {e η τ γ y ζ C M l κ m δ s : ℝ} {R q k : ℕ} {f : ℚ≥0} {b : Bridge 𝒟 R (Dir.fast.by (R * f))}
local notation "𝐞" => Dir.by Dir.one 1
local notation "𝐟" => Dir.by Dir.two 1
set_option linter.unusedSectionVars false

variable (b) in
def gate (c : Bool) (A B : W.Part) : W.Part := B ⊓ (b.π c).comap ((b.π c).map A ⊔ 𝒟.bot)

theorem span_gate_le (fine : 𝒟.IsFine) (c o) : 𝒟.span o (gate b c A B) ≤ gate b c (𝒟.span o A) (𝒟.span o B) :=
  le_inf (𝒟.span_mono o inf_le_left) ((b.π c).gc.le_u ((fine.map_span_le (b.op_π c) ((b.π c).gc.l_le inf_le_right) o).trans_eq (by rw [fine.span_map_sup (b.op_π c), 𝒟.span_bot])))

theorem span_inf_sup_le (o) : 𝒟.span o (b.roof ⊓ B ⊔ A) ≤ b.roof ⊓ 𝒟.span o B ⊔ 𝒟.span o A :=
  (𝒟.span_sup ..).trans_le (sup_le_sup_right (le_inf (sup_le ((span_le o _).trans inf_le_left) le_sup_right) (𝒟.span_mono o inf_le_right)) _)

theorem reg_le {x c D} {t : ℚ≥0} (h : 𝒟.IsReg x c D) (fine : 𝒟.IsFine) (bound : |c 1| ≤ C) (i : 𝒟.Def g I) (j : 𝒟.Def g J) (le : I ≤ J) (l : t ≤ 1) (first : exc g J I ≤ y)
    (last : exc (g + x.i.by 1) (𝒟.span (x.i.by 1) J) (𝒟.span (x.i.by 1) I) ≤ y) (shut : 𝒟.kernel g (x.i.by 1) J ⊤ ≤ y) :
    exc (g + x.i.by t) (𝒟.span (x.i.by t) J) (𝒟.span (x.i.by t) I) ≤ 2 * (C + 1) ^ 2 * y := by
  have Cp := (abs_nonneg _).trans bound
  have yp := (excess_nonneg₃ ..).trans first
  calc _ ≤ |c 1| * (y + y + |c 1| * (y + y)) := ((h.reg one_pos le_rfl).some.excess_span_le_of_saturated fine i j le l).trans (by gcongr)
    _ ≤ C * (y + y + C * (y + y)) := by gcongr
    _ ≤ _ := by linarith [mul_nonneg Cp yp]

section
variable [fits : Δ.Fits 𝒟]

variable (Δ) in
include fits in
theorem excess_complement_le_of_held (x : 𝒟.Def g A) (z : 𝒟.Def g B) (le : A ≤ B) (held : ∃ T, ∀ I ∈ [A, B], Held b g T I η τ) (c) :
    exc g ((b.roof ⊓ B ⊔ A) ⊓ gate b c A B) A ≤ 5 * η ∧ exc g B (b.roof ⊓ B ⊔ A ⊔ gate b c A B) ≤ η := by
  obtain ⟨T, held⟩ := held
  have key {π π'} {x : Products.Map (Δ.At 𝒟 g) (Δ.At 𝒟 (g + Dir.fast.by (R * f)))} {Γ G A B} (r : SliceHasRoof π π' x Γ G A B η) :
      ex ((G ⊓ B ⊔ A) ⊓ port (π c) A B) A ≤ 5 * η ∧ ex B (G ⊓ B ⊔ A ⊔ port (π c) A B) ≤ η := by
    have loss c := (r.loss_le c le_rfl).trans_eq (by rw [sub_self, zero_add])
    have k := (SliceHasRoof.excess_sup_intermediate le_sup_right (sup_le inf_le_right r.le) (π c)).trans_le (loss c)
    refine ⟨?_, k⟩
    rw [ex_of_ge (sup_le (sup_le inf_le_right r.le) (intermediate_le ..))] at k
    rw [ex_of_ge (le_inf le_sup_right (le_intermediate _ r.le))]
    linarith [(abs_le.1 (r.half c le_sup_right le_rfl loss).2).2, len_mod (G ⊓ B ⊔ A) (port (π c) A B)]
  have h := key (roofed (A := ⟨A, x⟩) (B := ⟨B, z⟩) (held A (by simp)) (held B (by simp)) le)
  rwa [ex_val, ex_val] at h

variable (Δ) in
include fits in
theorem loss_eq (x : 𝒟.Def g A) (y : 𝒟.Def g Y) (z : 𝒟.Def g B) (l : A ≤ Y) (m : Y ≤ B) (c) : exc g ((b.π c).map B) ((b.π c).map Y ⊔ 𝒟.bot) = exc g B (Y ⊔ gate b c A B) := by
  have h := SliceHasRoof.excess_sup_intermediate (L := Δ.At 𝒟 g) (A := ⟨A, x⟩) (Y := ⟨Y, y⟩) (B := ⟨B, z⟩) l m (proj b x.has c)
  rw [ex_val, ex_val] at h
  refine Eq.trans ?_ h.symm
  change _ = exc g ((b.π c).map B ⊔ 𝒟.bot) ((b.π c).map Y ⊔ 𝒟.bot)
  rw [excess_sup_left₂, excess_eq_zero_of_le (I := 𝒟.bot) le_sup_right, add_zero, sup_of_le_right (a := 𝒟.bot) le_sup_right]

theorem φ_compl (a : 𝒟.Def g A) (y : 𝒟.Def g Y) (z : 𝒟.Def g Z) (b : 𝒟.Def g B) (h : 𝒟.NoLowSlopeAbove g A γ) (k : 𝒟.NoLowSlopeAbove g B γ) (l : A ≤ Y ⊓ Z) (m : Y ⊔ Z ≤ B) :
    Δ.φ 𝒟 g Y + Δ.φ 𝒟 g Z ≤ Δ.φ 𝒟 g A + Δ.φ 𝒟 g B + 2 * γ + skew g A Y Z B + 4 * skew (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 B) := by
  have hull := (Δ.isTest (𝒟 := 𝒟)).hull_compl a y z b h k l m
  have γp : 0 ≤ γ := by simpa using h a le_rfl
  have p g (A Y Z B : W.Part) : 0 ≤ skew g A Y Z B := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have p₀ := p g A Y Z B
  have p₁ := p (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 B)
  have grow : 𝒟.grow .one g Y + 𝒟.grow .one g Z ≤ 𝒟.grow .one g A + 𝒟.grow .one g B + skew (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 B) :=
    (grow_compl m ..).trans (add_le_add le_rfl (le_add_of_nonneg_right (excess_nonneg₃ ..)))
  generalize skew g A Y Z B = s at *
  generalize skew (g + 𝐞) (𝒟.span 𝐞 A) _ _ _ = t at *
  have r : Δ.rank 𝒟 g Y + Δ.rank 𝒟 g Z ≤ Δ.rank 𝒟 g A + Δ.rank 𝒟 g B + Δ.C₁ * (4 * γ + 2 * s + 6 * t) := by
    simp only [Deform.rank, Setup.C₁]
    linarith [mul_nonneg Δ.C₀_pos.le (show 0 ≤ (32 * d + 8) * γ + (16 * d + 8) * s + (8 * d + 12) * t by positivity)]
  simp only [Deform.φ]
  linarith [mul_le_mul_of_nonneg_left r Δ.pos, mul_le_mul_of_nonneg_left grow (show 0 ≤ 1 - Δ.C₁ * Δ.ε by linarith [Δ.small]),
    mul_le_mul_of_nonneg_right Δ.small (show 0 ≤ 4 * γ + 2 * s + 5 * t by positivity)]

variable (r : Δ.Ready 𝒟 g q M l κ A B m e) (h : Δ.Ranges 𝒟 q C l κ)
include r h

theorem wide_le (n : 𝒟.Def g N) (x : A ≤ N) (z : N ≤ B) (size : m < k * ζ) : exc (g + 𝐟) (𝒟.span 𝐟 B) (𝒟.span 𝐟 N) ≤ k * (exc g B N + 3 * e) + κ * ζ := by
  have a := ready_row r (b := 0) (by omega)
  have b := ready_row r le_rfl
  have c := ready_size r le_rfl
  simp only [grid_nil, add_zero, r.left.isDef.span_zero fits.fine, r.right.isDef.span_zero fits.fine, end_two h.pos] at a b c
  rw [← 𝒟.grow_sub z, excess_eq_sub_of_le (n.bot_le fits.fine) z]
  have key := IsGeneral.wide_le (L := Δ.At 𝒟 g) (θ := θ r.one_le l) (A := ⟨A, a.left⟩) (B := ⟨B, a.right⟩) (Y := ⟨N, n⟩) (isGeneral (e := 𝐟) rfl rfl) (wide_eq rfl rfl)
    r.sum a.tight b.tight h.nonneg.2.2 (((𝒟.grow_sub a.le .two g).trans_le c).trans_lt size) z x
  exact key

theorem spans_le (n : 𝒟.Def g N) (x : A ≤ N) (z : N ≤ B) (small : e ≤ y) (first : exc g B N ≤ y) (last : exc (g + 𝐟) (𝒟.span 𝐟 B) (𝒟.span 𝐟 N) ≤ y) {a b} (la : a ≤ q) (lb : b ≤ q) :
    exc (g + grid q a b 0) (𝒟.span (grid q a b 0) B) (𝒟.span (grid q a b 0) N) ≤ 4 * (C + 1) ^ 4 * (2 * C + 4 * (d + 1)) * y := by
  obtain ⟨Cp, lp, -⟩ := h.nonneg
  have ep := r.sum.least.nonneg
  have shut := r.right.second 0 (by omega)
  simp only [grid_nil, add_zero, r.right.isDef.span_zero fits.fine] at shut
  have mid : exc (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) B) (𝒟.span (grid q 0 b 0) N) ≤ 2 * (C + 1) ^ 2 * y := by
    rw [grid_two]; exact reg_le (x := F.second) h.reg fits.fine h.bound n r.right.isDef z (div_le_one_of_le₀ (by norm_cast; omega) (by simp)) first last (shut.trans small)
  replace small : e ≤ 2 * (C + 1) ^ 2 * y := small.trans (le_mul_of_one_le_left (ep.trans small) (by nlinarith only [Cp]))
  rw [show 4 * (C + 1) ^ 4 * (2 * C + 4 * (d + 1)) * y = 2 * (C + 1) ^ 2 * ((2 * C + 4 * (d + 1)) * (2 * (C + 1) ^ 2 * y)) by ring]
  generalize 2 * (C + 1) ^ 2 * y = u at mid small
  have up := ep.trans small
  have p := mul_nonneg Cp up
  have p' := mul_nonneg (d.cast_nonneg (α := ℝ)) up
  have t := ready_row r (b := b) (by omega)
  have k := n.span fits.fine (grid_flat q 0 b)
  have eq := (add_comm ..).trans (grid_add q a b)
  rw [← (same_spans fits.fine r.right.isDef eq rfl).exc (same_spans fits.fine n eq rfl), ← eq, ← add_assoc, grid_one]
  refine reg_le (x := F.first) fits.reg fits.fine h.bound k t.right (𝒟.span_mono _ z) (div_le_one_of_le₀ (Nat.cast_le.2 la) (by simp)) (by linarith)
    ((tight_grow t.isTight k t.right (𝒟.span_mono _ x) (𝒟.span_mono _ z)).trans ?_) (((firm_four_mul_of_lasts (r.right.first b lb)).lack_le fits.fine t.right).trans ?_)
  · linarith [mul_le_mul_of_nonneg h.first.2 mid lp up]
  · linarith [mul_le_mul_of_nonneg_left ((div_le_self ep r.one_le).trans small) (show 0 ≤ 4 * (d + 1 : ℝ) by positivity)]

theorem value_compl (y : 𝒟.Def g Y) (z : 𝒟.Def g Z) (lo : A ≤ Y ⊓ Z) (hi : Y ⊔ Z ≤ B) (small : M * η ≤ e) (join : exc g B (Y ⊔ Z) ≤ η)
    (meet : ∀ o ∈ mesh q, exc (g + o) (𝒟.span o Y ⊓ 𝒟.span o Z) (𝒟.span o A) ≤ 5 * η) :
    letI v := value Δ 𝒟 ((θ r.one_le l).both κ) g; v Y ≤ v A + (8 * d + 57 + 10 * C) * e := by
  obtain ⟨Cp, lp, κp⟩ := h.nonneg
  have ηp := (excess_nonneg₃ ..).trans join
  have Mp : 0 < M := one_pos.trans_le r.one_le
  have zero := meet 0 (zero_mem_mesh q)
  have t := r.rows 0 (by omega)
  simp only [grid_nil, add_zero, r.left.isDef.span_zero fits.fine, r.right.isDef.span_zero fits.fine, y.span_zero fits.fine, z.span_zero fits.fine] at zero t
  have firm {I} (s : 𝒟.HasSmallQuotientKernels g q I (e / M) e) : 𝒟.NoLowSlopeAbove g I (4 * (d + 1) * (e / M)) :=
    firm_four_mul_of_lasts (by simpa only [grid_nil, add_zero, s.isDef.span_zero fits.fine] using s.first 0 (by omega))
  have fill := tight_grow t (y.sup z) r.right.isDef (lo.trans inf_le_sup) hi
  rw [𝒟.span_sup] at fill
  have φ : Δ.φ 𝒟 g Y + Δ.φ 𝒟 g Z ≤ Δ.φ 𝒟 g A + Δ.φ 𝒟 g B + (8 * d + 24) * (e / M) + (26 + 8 * l) * η := by
    have := φ_compl (Δ := Δ) r.left.isDef y z r.right.isDef (firm r.left) (firm r.right) lo hi
    simp only [skew] at this
    linarith [meet _ ⟨q, le_rfl, 0, by omega, end_one h.pos⟩, mul_le_mul_of_nonneg_left join lp]
  have len : exc g A 𝒟.bot + exc g B 𝒟.bot ≤ exc g Y 𝒟.bot + exc g Z 𝒟.bot + η := by
    have k {I} (h : 𝒟.Def g I) := excess_eq_size_sub_size_of_le (h.bot_le fits.fine) g
    linarith [k y, k z, k r.left.isDef, k r.right.isDef, size_mod g Y Z, (size_mono g lo : A.size g ≤ _), excess_eq_size_sub_size_of_le hi g]
  have sum : Taut Δ 𝒟 ((θ r.one_le l).both κ) g A B e := .of r.sum
  have a := sum.least z (lo.trans inf_le_right) (le_sup_right.trans hi)
  have c := sum.top
  have tiny := (le_mul_of_one_le_left ηp r.one_le).trans small
  simp only [value, Weight.both, θ] at a c ⊢
  linarith [mul_le_mul_of_nonneg_left φ Mp.le, mul_le_mul_of_nonneg_left len (show 0 ≤ M * l + κ by positivity), grow_compl (𝒟 := 𝒟) hi .two g A,
    meet _ ⟨0, by omega, _, le_rfl, end_two h.pos⟩, congrArg ((8 * d + 24 : ℝ) * ·) (mul_div_cancel₀ e Mp.ne'),
    mul_le_mul_of_nonneg h.first.2 small lp sum.nonneg, mul_le_mul_of_nonneg h.second.2 tiny κp sum.nonneg]

end

variable (F) in
theorem _root_.FormsAsCovers.Summit.Products.Lat.eventually_loss (C : ℝ) (pos : 0 < δ) (sp : 0 < s) : ∀ᶠ γ in 𝓝[>] 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟]
    {g q M l κ A B Y m η τ} {R : ℕ} {f} {b : Bridge 𝒟 R (Dir.fast.by (R * f))} (r : Δ.Ready 𝒟 g q M l κ A B m (γ * m)), Δ.Ranges 𝒟 q C l κ → 0 < m → M * η ≤ γ * m →
    (∀ i ≤ q, ∀ j ≤ 2 * q, ∃ T, ∀ I ∈ [A, B], Held b (g + grid q i j 0) T (𝒟.span (grid q i j 0) I) η τ) → 𝒟.Def g Y → A ≤ Y → Y ≤ b.roof ⊓ B ⊔ A →
    (letI v := value Δ 𝒟 ((θ r.one_le l).both (κ + s)) g; v Y ≤ v (b.roof ⊓ B ⊔ A) + γ * m) →
    ∀ i ≤ q, ∀ j ≤ q, ∀ c, letI o := grid q i j 0; exc (g + o) ((b.π c).map (𝒟.span o B)) ((b.π c).map (𝒟.span o Y) ⊔ 𝒟.bot) ≤ δ * m := by
  obtain ⟨u, up, hu⟩ := exists_pos_mul_lt pos (4 * (C + 1) ^ 4 * (2 * C + 4 * (d + 1)))
  obtain ⟨ζ, ζp, hζ⟩ := exists_pos_mul_lt (half_pos up) C
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ζ)
  obtain ⟨x, xp, hx⟩ := exists_pos_mul_lt (half_pos up) (5 * k + 2)
  obtain ⟨v, vp, hv⟩ := exists_pos_mul_lt (mul_pos sp xp) (8 * d + 59 + 10 * C)
  filter_upwards [Ioc_mem_nhdsGT xp, Ioc_mem_nhdsGT vp] with γ ⟨_, γx⟩ ⟨_, γv⟩ W 𝒟 Δ fits g q M l κ A B Y m η τ R f b r h mp small held y lower upper best i li j lj c
  obtain ⟨Cp, -, -⟩ := h.nonneg
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h mp.le
  have sum : Taut Δ 𝒟 ((θ r.one_le l).both κ) g A B (γ * m) := .of r.sum
  have first := held 0 (by omega) 0 (by omega)
  replace first : ∃ T, ∀ I ∈ [A, B], Held b g T I η τ := by
    simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, grid_nil, add_zero, sum.left.span_zero fits.fine, sum.right.span_zero fits.fine] using first
  have roof : 𝒟.Def g (b.roof ⊓ B ⊔ A) := ((first.choose_spec A (by simp)).respects.isDef.inf sum.right).sup sum.left
  have port : 𝒟.Def g (gate b c A B) := (port (proj (Δ := Δ) b y.has c) ⟨A, sum.left⟩ ⟨B, sum.right⟩).2
  have inside : b.roof ⊓ B ⊔ A ≤ B := sup_le inf_le_right sum.le
  have join := (excess_complement_le_of_held Δ sum.left sum.right sum.le first c).2
  have span {I} (h : 𝒟.Def g I) i j := h.span fits.fine (grid_flat q i j)
  have tight := value_compl r h roof port (le_inf le_sup_right (le_inf sum.le ((b.π c).gc.le_u le_sup_left))) (sup_le inside inf_le_left) small join (by
    rintro _ ⟨i, li, j, lj, rfl⟩
    exact (excess_mono₂ (inf_le_inf (span_inf_sup_le _) (span_gate_le fits.fine c _)) le_rfl _).trans (excess_complement_le_of_held (b := b) (η := η) (τ := τ) Δ (span sum.left i j) (span sum.right i j) (𝒟.span_mono _ sum.le)
      ((held i li j lj).imp fun T h => List.forall_mem_cons.2 ⟨h A (by simp), List.forall_mem_singleton.2 (h B (by simp))⟩) c).1)
  have near : exc g (b.roof ⊓ B ⊔ A) Y ≤ x * m := le_of_mul_le_mul_left (by
    have low := sum.least y lower (upper.trans inside)
    simp only [value, Weight.both, θ] at tight best low
    rw [excess_eq_sub_of_le (y.bot_le fits.fine) upper]
    linarith only [tight, best, low, scale ((mul_le_mul_of_nonneg_left γv (by positivity)).trans hv.le)]) sp
  have fill : exc g B (Y ⊔ gate b c A B) ≤ 2 * x * m := by
    linarith [excess_triangle₃ g B (b.roof ⊓ B ⊔ A ⊔ gate b c A B) (Y ⊔ gate b c A B), excess_sup_sup_le₂ g (b.roof ⊓ B ⊔ A) (gate b c A B) Y (gate b c A B), excess_self₂ g (gate b c A B),
      le_mul_of_one_le_left ((excess_nonneg₃ ..).trans join) r.one_le, scale γx]
  have lo : A ≤ Y ⊔ gate b c A B := lower.trans le_sup_left
  have hi : Y ⊔ gate b c A B ≤ B := sup_le (upper.trans inside) inf_le_left
  have wide := wide_le (k := k) (ζ := ζ * m) r h (y.sup port) lo hi (by linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ ζp).1 hk) mp])
  have kp := k.cast_nonneg (α := ℝ)
  have xu : 2 * x ≤ u := by linarith only [hx, up, mul_nonneg kp xp.le]
  rw [loss_eq Δ (span sum.left i j) (span y i j) (span sum.right i j) (𝒟.span_mono _ lower) (𝒟.span_mono _ (upper.trans inside))]
  refine (excess_mono₂ le_rfl ((𝒟.span_sup ..).trans_le (sup_le_sup_left (span_gate_le fits.fine c _) _)) _).trans
    ((spans_le (y := u * m) r h (y.sup port) lo hi (scale (by linarith only [γx, xu, xp])) (fill.trans (scale xu)) ?_ li lj).trans (by linarith only [scale hu.le]))
  linarith only [wide, mul_le_mul_of_nonneg_left fill kp, mul_le_mul_of_nonneg_left (scale γx) kp, scale hx.le, mul_pos xp mp,
    scale ((mul_le_mul_of_nonneg_right h.second.2 ζp.le).trans hζ.le)]

end FormsAsCovers.Summit.Products.Lat.Flight
