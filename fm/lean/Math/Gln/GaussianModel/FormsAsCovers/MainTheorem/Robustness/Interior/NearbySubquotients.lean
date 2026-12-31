import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.InteriorLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.SubquotientFlaws

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {η θ x a c δ ε w w' k k' : ℝ} {E : P → ℝ}

namespace Cover
variable (C : Cover X)

def Mid (c x : ℝ) (A : Sub (C.Y.all.deg C.H) C.φ) (B : Deg C.H) (U : Submodule C.Fᵐᵒᵖ C.V) : Prop := Lies c (A.row (B - x • C.e)) U ∧ Lies c U (A.row (B + x • C.e))

def Pair (c a x : ℝ) (B : Deg C.H) (U W : Submodule C.Fᵐᵒᵖ C.V) : Prop := C.Mid c x C.Γ B U ∧ C.Mid c x C.Rel (B + a • C.e) W

def IsTight (K : ℕ) (η a x ε : ℝ) : Prop := ∀ ⦃B⦄, C.InNefDegreeRange 2⁻¹ (K - 1) B → ∃ L ≤ cost d (K + 4) + 2 * η, ∀ ⦃U W⦄, C.Pair (η + η) a x B U W → |dim U W - L| ≤ ε

variable {C} {B D D' β : Deg C.H} {A A' R R' : Sub (C.Y.all.deg C.H) C.φ} {s : C.Y.Ring}

theorem length_subquotient_eq_dim (f : A.IsFinite) : len ((A.sp R).obj D) = dim (A.row D) (R.row D) := f.len_sp_obj_eq_toReal

theorem exists_incl (f : A'.IsFinite) (a : A ≤ A') (r : R ≤ R') : ∃ u : A.sp R ⟶ A'.sp R', ∀ D, rank (u.app D) = dim (A.row D) (R'.row D) := by
  simpa using! (f.mono a).exists_hom (C := R) (C' := R') f (u := .id) (fun _ _ => rfl) (fun D => by simpa using a D) fun D => by simpa using r D

theorem IsSteadyLevel.tight (h : C.IsSteadyLevel K η θ E) (x0 : 0 ≤ x) (l : 2 * x ≤ a) (small : a ≤ 4⁻¹) (flat : C.IsFlat K (a - 2 * x) (a + 2 * x) δ) (δ0 : 0 ≤ δ) :
    C.IsTight K η a x (δ + lipschitzCostConstant d K * (2 * x + η) + 4 * η) := fun B m => by
  refine ⟨C.image (B + x • C.e) (a - 2 * x), h.image_le (m.shift x0).mono ⟨by linarith, by linarith⟩, fun U W ⟨u, v⟩ => ?_⟩
  have k := h.cell (c := η + η) (B := B + x • C.e) (x := 2 * x) (a := a - 2 * x) (y := 2 * x) (U := U) (W := W) ⟨⟨by convert u.1 using 2; module, u.2⟩,
    by convert v.1 using 2; module, by convert v.2 using 2; module⟩ (m.shift x0).mono (by positivity) ⟨by linarith, by linarith⟩
    (flat (m.shift x0).mono _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith, by linarith⟩)
  have := h.pos
  have := mul_pos (lipschitzCostConstant_pos d K) (show 0 < 2 * x + η by positivity)
  rw [abs_le]; constructor <;> linarith

theorem IsTight.exists_maps (h : C.IsTight K η a x ε) (f : A.IsFinite) (f' : A'.IsFinite) (R R') : ∃ (N : _) (u : A.sp R ⟶ N) (v : A'.sp R' ⟶ N), ∀ ⦃B D⦄, C.InNefDegreeRange 2⁻¹ (K - 1) B →
    C.Pair η a x B (A.row D) (R.row D) → C.Pair η a x B (A'.row D) (R'.row D) → isoError (u.app D) + isoError (v.app D) ≤ 8 * ε := by
  obtain ⟨u, e⟩ := exists_incl (f.sup f') le_sup_left (le_sup_left (a := R) (b := R'))
  obtain ⟨v, e'⟩ := exists_incl (f.sup f') le_sup_right (le_sup_right (a := R) (b := R'))
  refine ⟨_, u, v, fun B D m p q => ?_⟩
  obtain ⟨L, -, k⟩ := h m
  simp only [isoError_eq, e, e', length_subquotient_eq_dim f, length_subquotient_eq_dim f', length_subquotient_eq_dim (f.sup f'), Sub.row_sup, abs_le] at k ⊢
  linarith [k ⟨lies_double p.1, lies_double p.2⟩, k ⟨lies_double q.1, lies_double q.2⟩, k ⟨lies_sup p.1 q.1, lies_sup p.2 q.2⟩,
    k ⟨lies_double p.1, lies_sup p.2 q.2⟩, k ⟨lies_double q.1, lies_sup p.2 q.2⟩]

theorem IsSteady.mid {U} (h : C.IsSteady K η θ E A) (m : C.InNefDegreeRange 0 (K + 3) (B + x • C.e)) (k : C.Mid η x A (B + θ • C.q) U) : C.Mid (η + η) x A B U :=
  have := k.1.1
  ⟨((Lies.of_le (C.row_mono A (sub_le_sub_right (le_add_of_nonneg_right (smul_nonneg h.pos.le C.nonneg)) _))).trans k.1).mono, k.2.trans (add_right_comm B _ _ ▸ h.step m)⟩

theorem IsTight.exists_operator (t : C.IsTight K η a x ε) (h : C.IsSteadyLevel K η θ E) (i : a ∈ Icc 0 1) (x0 : 0 ≤ x) (small : x + θ ≤ 2⁻¹) (unit : IsUnit s)
    (narrow : C.Y.IsBroad (θ • C.q.1 - 0) s) (nef : β ∈ C.A.nef) (row : ∀ D, R.row D = C.Rel.row (D + β)) (m : C.InNefDegreeRange 2⁻¹ (K - 1) B)
    (p : D ∈ C.A.nef ∧ C.Pair η a x B (C.Γ.row D) (R.row D)) (q : D' ∈ C.A.nef ∧ C.Pair η a x (B + θ • C.q) (C.Γ.row D') (R.row D')) (b : C.Y.IsBroad (D'.1 - D.1) s) :
    ∃ f : (C.Γ.mod R).obj D →ₗ[C.Fᵐᵒᵖ] (C.Γ.mod R).obj D', (∀ ξ ξ', C.ρ s ξ.1 = ξ'.1 → f (Sub.cls D ξ) = Sub.cls D' ξ') ∧
      Rk f.ker ⊥ ≤ .ofReal (2 * ε) ∧ Rk ⊤ f.range ≤ .ofReal (2 * ε) := by
  obtain ⟨f, e, r⟩ := Inner.exists_operator (C := R) (C.keeps p.1 q.1 b) (by rw [row, row]; exact C.keeps' (add_mem p.1 nef) (add_mem q.1 nef) (by simpa)) Rk
  obtain ⟨L, -, k⟩ := t m
  have := i.2; have := h.top.pos
  have k₁ := abs_le.1 (k ⟨lies_double p.2.1, lies_double p.2.2⟩)
  have bot := h.bot.mid ((m.shift i.1).shift x0).mono (add_right_comm B _ _ ▸ q.2.2)
  have k₂ := abs_le.1 (k ⟨h.top.mid (m.shift x0).mono q.2.1, bot⟩)
  have k₃ := abs_le.1 (k ⟨⟨(h.top.moves unit narrow (m.back x0).mono).1.trans (p.2.1.1.map _), (p.2.1.2.map _).trans (h.top.moves unit narrow (m.shift x0).mono).2⟩, bot⟩)
  have u := Rk.range_add_ker f
  have v := (add_comm ..).trans (Rk.add_of_le (Y := f.range) le_top bot_le)
  rw [r, Sub.len_mod, ← ofReal_dim (C.finite _), ← ofReal_dim (fin_of_le (C.finite D') (Submodule.map_le_iff_le_comap.2 (C.keeps p.1 q.1 b)))] at u v
  exact ⟨f, e, (eq_ofReal_sub dim_nonneg u).trans_le (ENNReal.ofReal_le_ofReal (by linarith)), (eq_ofReal_sub dim_nonneg v).trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

end Cover

variable {𝒰 : Ultrafilter ι} {C : ι → Cover X} {B B' D D' β : ∀ i, Deg (C i).H}

structure Based (𝒰 : Ultrafilter ι) (C : ι → Cover X) (x w k : ℝ) (B D : ∀ i, Deg (C i).H) : Prop where
  win : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange w k (B i)
  nef : ∀ᶠ i in 𝒰, D i ∈ (C i).A.nef
  near : Slight 𝒰 C fun i => |(D i).1 - (B i).1| - k • (x • (C i).e.1)⁺

theorem Slight.le {u v : ι → P → ℝ} (h : Slight 𝒰 C u) (l : ∀ i y, v i y ≤ u i y) : Slight 𝒰 C v := h.mono (.of_forall fun i => le_trans (l i) (le_posPart _))

namespace Based

theorem self (m : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange w k (B i)) (p : 0 ≤ w := by positivity) (q : 0 ≤ k := by positivity) : Based 𝒰 C x w k B B :=
  ⟨m, m.mono fun _ m => m.nef, .of_nonpos (.of_forall fun _ => by simpa using smul_nonneg q (posPart_nonneg _))⟩

theorem polar : Based 𝒰 C x 1 1 (fun i => (C i).p) fun i => (C i).p := self (.of_forall fun i => (C i).mem_interval_p)

variable (h : Based 𝒰 C x w k B D)
include h

theorem mono (a : w' ≤ w := by linarith) (b : k ≤ k' := by linarith) : Based 𝒰 C x w' k' B D :=
  ⟨h.1.mono fun _ m => m.mono, h.2, h.3.le fun _ _ => sub_le_sub_left (mul_le_mul_of_nonneg_right b (posPart_nonneg _)) _⟩

theorem add (l : Based 𝒰 C x w' k' B' D') : Based 𝒰 C x (w + w') (k + k') (B + B') (D + D') :=
  ⟨(h.1.and l.1).mono fun _ m => m.1.add m.2, (h.2.and l.2).mono fun _ m => add_mem m.1 m.2, (h.3.add l.3).le fun i y => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.abs_apply, Submodule.coe_add, Pi.smul_apply, smul_eq_mul]
    grw [add_sub_add_comm, abs_add_le]; linarith⟩

theorem move (n : ∀ᶠ i in 𝒰, D' i ∈ (C i).A.nef) (s : Slight 𝒰 C fun i => |(D' i).1 - (D i).1| - x • (C i).e.1) : Based 𝒰 C x w (k + 1) B D' :=
  ⟨h.1.mono fun _ m => m.mono, n, (h.3.add s).le fun i y => by
    change |(D' i).1 y - (B i).1 y| - (k + 1) * (x * (C i).e.1 y)⁺ ≤ |(D i).1 y - (B i).1 y| - k * (x * (C i).e.1 y)⁺ + (|(D' i).1 y - (D i).1 y| - x * (C i).e.1 y)
    linarith [abs_sub_le ((D' i).1 y) ((D i).1 y) ((B i).1 y), le_posPart (x * (C i).e.1 y)]⟩

theorem nsmul (n : ℕ) : Based 𝒰 C x (n * w) (n * k) (n • B) (n • D) := by
  induction n with
  | zero => simpa using self (x := x) (w := 0) (k := 0) (B := 0) (C := C) (𝒰 := 𝒰) (.of_forall fun _ => ⟨by simp, by simp⟩)
  | succ n ih => simpa only [succ_nsmul, Nat.cast_succ, add_one_mul] using ih.add h

theorem step (l : Based 𝒰 C x w' k' B' D') (n : ℕ) (p : 0 ≤ w' := by positivity) : Based 𝒰 C x w (k + n * k') (B + n • B') (D + n • D') :=
  (h.add (l.nsmul n)).mono (le_add_of_nonneg_right (by positivity)) le_rfl

theorem slight (edge : Slight 𝒰 C fun i => -(C i).e.1) (p : 0 ≤ k) (x0 : 0 ≤ x) : Slight 𝒰 C fun i => |(D i).1 - (B i).1| - (k * x) • (C i).e.1 :=
  (h.3.add (((edge.smul x0).mono (.of_forall fun _ => le_rfl)).smul p)).le fun i y => by
    change _ - k * x * (C i).e.1 y ≤ _ - k * (x * (C i).e.1 y)⁺ + k * (x * -(C i).e.1 y)⁺
    rw [mul_neg, posPart_neg]; linear_combination k * posPart_sub_negPart (x * (C i).e.1 y)

end Based

theorem based_of_slight (m : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange w k (B i)) (n : ∀ᶠ i in 𝒰, D i ∈ (C i).A.nef) (p : 0 ≤ k') (l : k' ≤ k)
    (s : Slight 𝒰 C fun i => |(D i).1 - (B i).1| - k' • x • (C i).e.1) : Based 𝒰 C x w k B D :=
  ⟨m, n, s.le fun _ _ => sub_le_sub_left (mul_le_mul_of_nonneg l (le_posPart _) p (posPart_nonneg _)) _⟩

theorem Within.abs (h : Within 𝒰 C B (a - x) (a + x) D) : Slight 𝒰 C fun i => |(D i).1 - ((B i).1 + a • (C i).e.1)| - x • (C i).e.1 := (h.2.sup h.3).le fun i y => by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.abs_apply, Pi.smul_apply, smul_eq_mul, Pi.sup_apply]
  rw [abs_eq_max_neg, ← max_sub_sub_right, max_comm]; apply max_le_max <;> linarith

structure IsImage (𝒰 : Ultrafilter ι) (C : ι → Cover X) (K : ℕ) (η a x ε : ℝ) (β : ∀ i, Deg (C i).H) (R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ) : Prop
    extends IsCover 𝒰 C K η where
  nonneg : 0 ≤ x
  small : K * x ≤ 4⁻¹
  mem : a ∈ Icc 0 1
  tight : ∀ᶠ i in 𝒰, (C i).IsTight K (4 * η) a (K * x) ε
  based : Based 𝒰 C x 0 1 (fun i => a • (C i).e) β
  row (i : ι) (D : Deg (C i).H) : (R i).row D = (C i).Rel.row (D + β i)

theorem IsCover.mid (h : IsCover 𝒰 C K η) (pos : 0 ≤ x) (small : K * x ≤ 4⁻¹) (b : Based 𝒰 C x 2⁻¹ K B D) :
    ∀ᶠ i in 𝒰, (C i).Mid (4 * η) (K * x) (C i).Γ (B i) ((C i).Γ.row (D i)) ∧ (C i).Mid (4 * η) (K * x) (C i).Rel (B i) ((C i).Rel.row (D i)) := by
  have x0 := mul_nonneg K.cast_nonneg pos
  obtain ⟨θ, ⟨_, _⟩, late⟩ := h.exists_eventually_bounding_degree (w := 4⁻¹) (b.slight h.edge K.cast_nonneg pos) (by simp)
  filter_upwards [late, b.1, b.2] with i ⟨E, l, late⟩ m n
  replace l y := abs_le.1 (sub_le_iff_le_add.1 (l y))
  have k {A} (s : (C i).IsSteady K (4 * η) θ E A) : (C i).Mid (4 * η) (K * x) A (B i) (A.row (D i)) :=
    ⟨s.lower (m.back x0).mono n fun y => by have := (l y).1; simp at this ⊢; linarith, s.upper (m.shift x0).mono n fun y => by have := (l y).2; simp at this ⊢; linarith⟩
  exact ⟨k late.top, k late.bot⟩

theorem IsImage.pair₂ {R} (h : IsImage 𝒰 C K η a x ε β R) (b : Based 𝒰 C x 2⁻¹ K B D) (b' : Based 𝒰 C x 2⁻¹ K (B + fun i => a • (C i).e) D') :
    ∀ᶠ i in 𝒰, (C i).Pair (4 * η) a (K * x) (B i) ((C i).Γ.row (D i)) ((C i).Rel.row (D' i)) :=
  ((h.mid h.nonneg h.small b).and (h.mid h.nonneg h.small b')).mono fun _ k => ⟨k.1.1, k.2.2⟩

theorem IsImage.pair {R} (h : IsImage 𝒰 C K η a x ε β R) (b : Based 𝒰 C x 2⁻¹ (K - 1) B D) :
    ∀ᶠ i in 𝒰, (C i).InNefDegreeRange 2⁻¹ (K - 1) (B i) ∧ D i ∈ (C i).A.nef ∧ (C i).Pair (4 * η) a (K * x) (B i) ((C i).Γ.row (D i)) ((R i).row (D i)) :=
  b.1.and (b.2.and ((h.pair₂ b.mono (b.add h.based).mono).mono fun i k => h.row i _ ▸ k))

end FormsAsCovers.Summit.Robustness.Inner
