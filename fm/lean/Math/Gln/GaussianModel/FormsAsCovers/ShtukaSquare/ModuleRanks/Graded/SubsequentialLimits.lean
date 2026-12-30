import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorsCertificate
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Towers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety Steady
open FormsAsCovers.Blur.True hiding fast eventually_fast
open Submodule (span)
open scoped ENNReal NNReal Pointwise

section
variable {K F ι σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} [NeZero d]
local notation "R" => UltraPower F late

theorem jump_add (x y : ℕ → R) : ∀ᶠ j in fast, jump j (fun m => x m + y m) = jump j x + jump j y := by
  obtain ⟨x, rfl⟩ := Model.exists_terms x; obtain ⟨y, rfl⟩ := Model.exists_terms y
  filter_upwards [jump_mk x, jump_mk y, jump_mk (x + y)] with k a b c
  rw [a, b, ← map_add]; exact .trans (congrArg _ (funext fun _ => (map_add ..).symm)) c

theorem jump_sum (s : Finset ι) (x : ι → ℕ → R) : ∀ᶠ j in fast, jump j (fun m => ∑ i ∈ s, x i m) = ∑ i ∈ s, jump j (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using fastSubsequence_diag (0 : F)
  | insert i s n h => filter_upwards [h, jump_add (x i) (∑ i ∈ s, x i ·)] with j a b; simp only [Finset.sum_insert n, a, b]

theorem jump_norm (x : ℕ → R) {r} (h : Tendsto (‖x ·‖) late (𝓝 r)) : ∀ᶠ j in fast, ‖jump j x‖ = r := by
  obtain ⟨x, rfl⟩ := Model.exists_terms x
  filter_upwards [jump_mk x, Model.eventually_pos (fun ε (p : 0 < ε) => eventually_fast (p := fun m n => dist ‖x m n‖ r < ε) <| (Metric.tendsto_nhds.1 h ε p).mono fun m k =>
    ((UltraPower.tendsto_rank late (x m)).dist tendsto_const_nhds).eventually_lt_const k) fun _ _ _ l h => h.mono fun _ k => k.trans_le l] with j e k
  exact e ▸ tendsto_nhds_unique (UltraPower.tendsto_rank late _) (Metric.tendsto_nhds.2 k)

theorem exists_selection {β : Type} [Nonempty β] {P : ℝ → ℕ → ℕ → β → Prop} (mono : ∀ ε δ m n x, ε ≤ δ → P ε m n x → P δ m n x)
    (h : ∀ᶠ j in fast, ∃ x : ℕ → β, ∀ ε > 0, ∀ᶠ m in late, P ε m (j m) (x m)) : ∃ x : ℕ → ℕ → β, ∀ᶠ j in fast, ∀ ε > 0, ∀ᶠ m in late, P ε m (j m) (x m (j m)) := by
  obtain ⟨x, k⟩ := exists_choices (α := Unit) (P := fun ε _ m (x : ℕ → β) => ∀ᶠ n in late, P ε m n (x n)) (fun _ _ _ _ _ l h => h.mono fun _ => mono _ _ _ _ _ l) fun ε p _ _ => by
    suffices ∀ᶠ m in late, ∀ᶠ n in late, ∃ x, P ε m n x from this.mono fun m h => h.choice.imp fun _ h _ _ => h
    by_contra no
    simp only [← Ultrafilter.eventually_not] at no
    obtain ⟨j, ⟨x, h⟩, no⟩ := (h.and (eventually_fast no)).exists
    obtain ⟨m, h, no⟩ := ((h ε p).and no).exists
    exact no ⟨_, h⟩
  exact ⟨x, Model.eventually_pos (fun ε p => eventually_fast (k ε p ())) fun _ _ _ l h => h.mono fun _ => mono _ _ _ _ _ l⟩

theorem eventually_ratio [Serves K F] [Fintype ι] (X : Tower K F late σ d) {w t : σ → ℚ} (p : Pos t) (q : Pos (w + t)) {z : ι → ℕ → F}
    (mem : ∀ i, UltraPower.mk late (z i) ∈ X.𝒜 (real w)) {ε : ℝ} (pε : 0 < ε) :
    ∀ᶠ m in late, ∃ τ ∈ X.𝒜 (real t), IsUnit τ ∧ ∀ i, ∃ u ∈ X.𝒜 (real (w + t)), ‖UltraPower.diag late (z i m) * τ - u‖ ≤ ε := by
  have third := div_pos pε three_pos
  obtain ⟨N, lN⟩ := exists_nat_one_div_lt third
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt third (N + 1 + 1)
  obtain ⟨c, mc⟩ := X.nonempty p; obtain ⟨c', mc'⟩ := X.nonempty q
  have C := X.scalar mc
  obtain ⟨b, B, inv⟩ := C.exists_inv
  rw [(B.commute c).eq] at inv
  have v0 := mul_pos X.v_pos (p.monomial d)
  filter_upwards [(X.Rk_le_iff (s := z) (s' := fun _ : Unit => 1) (t := fun _ => real t) (t' := fun _ => real w + real t) le_rfl).1
    ((Rk.eq_zero (iSup_le fun i => (X.mem_𝒜.1 (mem i) _).trans (by simp))).trans_le zero_le) (min (θ / 3) (X.v * monomial d t * (θ / 3))) (by positivity)] with m k
  have : ∀ᶠ i in late, ∃ s : F × (ι → F), ((∃ g : 𝔖, s.1 ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad t i ∪ {c})) ∧ ∀ l, ∃ g : 𝔖, s.2 l ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad (w + t) i ∪ {c'})) ∧
      IsUnit s.1 ∧ ∀ l, ‖ev (z l m) * od s.1 - s.2 l‖ ≤ ε := by
    filter_upwards [k, stable_lower (X.stable p) v0 le_rfl (sub_lt_self 1 third)] with i k full
    replace k := (k.weaken (min_le_left ..) (r' := X.κ i * (X.v * monomial d t) * (θ / 3)) (by grw [min_le_right]; exact le_of_eq (by ring))).excess (by positivity)
    obtain ⟨s, j, u, g, y, ny, h⟩ := exists_unit_denominator (K := K) (θ := θ) (finite_range (z · m)) ((X.finite t i).image (b * ·)) ((X.finite (w + t) i).image (b * ·))
      (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) v0) (by
        rw [B.tens_right, B.odd_image_mul, B.excess_eq]
        refine ((excess_mono le_rfl (tens_subset.2 ?_) (iUnion_subset fun _ => tens_subset.2 ?_)).trans k).trans_lt (by linarith)
        · rintro _ ⟨l, rfl⟩ s x; exact mem_iUnion_of_mem l (mul_mem_tens rfl (by simpa))
        · rintro _ rfl s x; exact ⟨s, by simpa using x, by simp⟩) N.succ_pos
    choose q x e me eq using fun l => Submodule.mem_sup.1 (h _ ⟨l, rfl⟩)
    rw [← B.excess_eq, image_empty] at full
    replace j := Submodule.apply_mem_span_image_of_mem_span (lmul K c) j
    replace x (l) := Submodule.apply_mem_span_image_of_mem_span (lmul K c) (x l)
    simp only [image_union, image_image, image_one, lmul_apply, smul_mul', B.fixed, ← mul_assoc, inv, one_mul, mul_one] at j x
    refine ⟨(c * s, (c * q ·)), ⟨⟨1, by simpa only [one_smul]⟩, fun l => ⟨g, Submodule.span_mono subset_union_left (x l)⟩⟩, C.1.mul u, fun l => ?_⟩
    obtain ⟨w, ew⟩ := me l
    rw [map_mul, C.odd_eq_self, ← (C.commute _).left_comm, ← eq, mul_add, add_sub_cancel_left, ew, ← mul_assoc]
    rw [one_div] at lN; push_cast at ny; linarith [rank_mul_le_mid c y w]
  obtain ⟨s, k⟩ := this.choice
  obtain ⟨g, eg⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even fun i => UltraPower.diag late (z i m)
  refine ⟨_, X.copy_mem' g⁻¹ (X.copy_mem' (exists_move_eq GaussianFoundations.TestsBoundedBy.odd (UltraPower.mk late (s · |>.1))).choose (Tower.sample_mem p mc (k.mono fun _ h => h.1.1))), ?_,
    fun l => ⟨_, X.copy_mem' g⁻¹ (Tower.sample_mem q mc' (k.mono fun _ h => h.1.2 l)), ?_⟩⟩
  · rw [isUnit_iff_rank, rank_smul, rank_smul]
    exact tendsto_nhds_unique (UltraPower.tendsto_rank late _) (tendsto_nhds_of_eventually_eq (k.mono fun _ h => isUnit_iff_rank.1 h.2.1))
  have e : g • UltraPower.diag late (z l m) = ev (.mk late fun _ => z l m) :=
    (congrFun eg l).symm.trans (map_move _ (fun x : ι → R => x l) (fun _ _ => rfl) _)
  rw [← rank_smul (g := g), smul_sub, smul_mul', smul_inv_smul, smul_inv_smul, e, ← (exists_move_eq GaussianFoundations.TestsBoundedBy.odd (UltraPower.mk late (s · |>.1))).choose_spec]
  change ‖_ * od (_ : R) - _‖ ≤ _
  rw [ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank late _) (k.mono fun _ h => h.2.2 l)

end

variable {K ι κ Ω α : Type} [OpField K] {d : ℕ} [NeZero d] (X : Polarised K Unit d)
set_option maxHeartbeats 800000

theorem eventually_exists_jump_eq_mul [Fintype ι] {w t : ℚ} (p : 0 < t) (q : 0 ≤ w) {u : ι → X.Lim} (mem : ∀ i, u i ∈ sec X.Lim w) : ∃ U : ι → ℕ → X.Lim,
    (∀ i m, U i m ∈ sec X.Lim (w + t : ℚ)) ∧ ∀ᶠ j in fast, ∃ τ ∈ sec X.Lim t, ‖τ‖ = 1 ∧ ∀ i, jump j (U i) = u i * τ := by
  choose z e using fun i => UltraPower.mk_surjective late (u i)
  obtain ⟨x, h⟩ := exists_choices (α := Unit) (β := sec X.Lim t × (ι → sec X.Lim (w + t : ℚ)))
    (P := fun ε _ m x => ‖x.1.1‖ = 1 ∧ ∀ i, ‖UltraPower.diag late (z i m) * x.1.1 - x.2 i‖ ≤ ε) (fun _ _ _ _ _ l h => ⟨h.1, fun i => (h.2 i).trans l⟩) fun ε pε _ _ =>
    (eventually_ratio X.tower (w := fun _ => w) (t := fun _ => t) (fun _ => p) (fun _ => add_pos_of_nonneg_of_pos q p) (fun i => e i ▸ mem i) pε).mono fun m ⟨τ, a, b, c⟩ => by
      choose u m c using c
      exact ⟨(⟨τ, a⟩, fun i => ⟨u i, m i⟩), fun _ _ => ⟨isUnit_iff_rank.1 b, c⟩⟩
  refine ⟨fun i m => (x m).2 i, fun i m => ((x m).2 i).2, ?_⟩
  let D (i m) : X.Lim := UltraPower.diag late (z i m) * (x m).1.1 - (x m).2 i
  filter_upwards [jump_mem X.tower (a := fun _ => t) fun m => (x m).1.2, jump_norm (fun m => (x m).1.1) (tendsto_nhds_of_eventually_eq ((h 1 one_pos ()).mono fun _ => And.left)),
    eventually_all.2 fun i => jump_norm (D i) (r := 0) (Metric.tendsto_nhds.2 fun ε p => (h _ (half_pos p) ()).mono fun m k => by simpa using (k.2 i).trans_lt (half_lt_self p)),
    eventually_all.2 fun i => jump_add (D i) fun m => ((x m).2 i).1, eventually_all.2 fun i => jump_mul (fun m => UltraPower.diag late (z i m)) fun m => (x m).1.1,
    eventually_all.2 fun i => jump_mk fun m _ => z i m] with j a b zero add mul eq
  refine ⟨_, a, b, fun i => ?_⟩
  have := add i
  simp only [norm_eq_zero.1 (zero i), zero_add] at this
  simp only [D, sub_add_cancel] at this
  rw [← this, mul]; exact congrArg (· * _) ((eq i).trans (e i))

def Jumps (T : ℚ) (Z : ℕ → Submodule X.geometry.Λ (Ω → X.geometry.Amb)) (Z' : (ℕ → ℕ) → Submodule X.geometry.Λ (Ω → X.geometry.Amb)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (v : κ → ℚ) (f : κ → Ω → ℕ → X.Lim), (∀ k ω m, f k ω m ∈ sec X.Lim (v k)) ∧
    (∀ m, Z m = ⨆ k, (X.geometry.Γ (T - v k)).map (column _ _ (f k · m))) ∧ ∀ᶠ j in fast, Z' j = ⨆ k, (X.geometry.Γ (T - v k)).map (column _ _ (jump j <| f k ·))

namespace Jumps
variable {X} [Fintype Ω] {T : ℚ} {Z W : ℕ → Submodule X.geometry.Λ (Ω → X.geometry.Amb)} {Z' W' : (ℕ → ℕ) → Submodule X.geometry.Λ (Ω → X.geometry.Amb)}

omit [Fintype Ω] in
theorem sup : Jumps X T Z Z' → Jumps X T W W' → Jumps X T (fun m => Z m ⊔ W m) fun j => Z' j ⊔ W' j := fun ⟨κ, _, v, f, a, b, c⟩ ⟨κ', _, v', f', a', b', c'⟩ =>
  ⟨κ ⊕ κ', inferInstance, Sum.elim v v', Sum.elim f f', Sum.rec a a', fun m => by rw [iSup_sum]; exact congrArg₂ _ (b m) (b' m),
    (c.and c').mono fun _ h => by rw [iSup_sum]; exact congrArg₂ _ h.1 h.2⟩

theorem tendsto (h : Jumps X T Z Z') : ∀ᶠ j in fast, X.geometry.G (Z' j) ⊥ ≠ ∞ ∧ Tendsto (fun m => X.geometry.G (Z m) ⊥) late (𝓝 (X.geometry.G (Z' j) ⊥)) := by
  classical
  obtain _ | ne := isEmpty_or_nonempty Ω
  · simp [Subsingleton.elim (Z _) ⊥, Subsingleton.elim (Z' _) ⊥]
  have o := ne.some
  obtain ⟨κ, _, v, f, mem, e, e'⟩ := h
  obtain ⟨S, count, lies⟩ := exists_lies f
  obtain ⟨E₀, _, u, -, disj, off⟩ := Hall.exists_units (R := K) (ι := Ω) count
  let φ : K →ₒ X.Lim := (UltraPower.diag late).comp (emb K X.F)
  have units : Hall.IsUnits fun i j => φ (E₀ i j) := ⟨fun _ _ _ _ => by rw [← map_mul, u.mul]; split_ifs <;> simp, by rw [← map_sum, u.sum, map_one]⟩
  have const (c) : φ c ∈ consts X.Lim := ⟨.mk late fun _ => c, emb_mk _⟩
  have comm (k ω m p q) : Commute (f k ω m) (φ (E₀ p q)) := ((((lies.apply k).apply ω).apply m).apart ((OpHom.lies_iff φ).2 (off p q)) disj).comm
  have pack {f : κ → Ω → X.Lim} (c : ∀ k ω p q, Commute (f k ω) (φ (E₀ p q))) : X.geometry.G (⨆ k, (X.geometry.Γ (T - v k)).map (column _ _ (f k))) ⊥ =
      Fintype.card Ω * .ofReal (Rk (X.tower.image (fun k => ∑ ω, φ (E₀ ω o) * f k ω) fun k => real fun _ => T - v k) ⊥).toReal := by
    rw [ENNReal.ofReal_toReal (Rk_ne_top (X.tower.fg_image ..) _)]
    simp only [← Rat.cast_sub]
    exact Image.len_pack X.geometry.G units o c fun _ _ _ _ => X.geometry.const_smul_mem (const _)
  have left (c x) : ∀ᶠ j in fast, jump j (φ c * x ·) = φ c * jump j x := ((jump_mul (fun _ => φ c) x).and (fastSubsequence_diag (emb K X.F c))).mono fun _ h => h.1.trans (congrArg (· * _) h.2)
  have right (c x) : ∀ᶠ j in fast, jump j (x · * φ c) = jump j x * φ c := ((jump_mul x fun _ => φ c).and (fastSubsequence_diag (emb K X.F c))).mono fun _ h => h.1.trans (congrArg _ h.2)
  filter_upwards [e', tendsto_jump X.tower (a := fun _ => T) (t := fun k _ => T - v k) (x := fun k m => ∑ ω, φ (E₀ ω o) * f k ω m) fun k m => by
      rw [show (fun _ : Unit => T) - (fun _ => T - v k) = fun _ => v k by ext; simp]; exact sum_mem fun ω _ => const_mul_mem (const _) (mem k ω m),
    eventually_all.2 fun k => jump_sum .univ fun ω m => φ (E₀ ω o) * f k ω m,
    eventually_all.2 fun x : κ × Ω × Ω × Ω => (left (E₀ x.2.2.1 x.2.2.2) (f x.1 x.2.1)).and (right (E₀ x.2.2.1 x.2.2.2) (f x.1 x.2.1))] with j e' lim sum mul
  simp only [Prod.forall] at mul
  simp only [sum, fun k ω p q => (mul k ω p q).1] at lim
  rw [e', pack fun k ω p q => by rw [Commute, SemiconjBy, ← (mul ..).1, ← (mul ..).2]; simp only [(comm ..).eq]]
  simp only [e, fun m => pack (comm · · m)]
  exact ⟨by finiteness, ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal lim) (by simp)⟩

theorem eventually_le (h : Jumps X T Z Z') (k : Jumps X T W W') {r ε : ℝ≥0∞} (l : ∀ᶠ j in fast, X.geometry.G (Z' j) (W' j) ≤ r) (p : 0 < ε) :
    ∀ᶠ m in late, X.geometry.G (Z m) (W m) ≤ r + ε := by
  obtain rfl | fin := eq_or_ne r ∞; simp
  obtain ⟨j, l, a, b⟩ := (l.and ((k.sup h).tendsto.and k.tendsto)).exists
  have lim := ENNReal.Tendsto.sub a.2 b.2 (.inl a.1)
  simp only [Gauge.sup_left, sup_bot_eq, ENNReal.add_sub_cancel_left b.1] at lim
  filter_upwards [lim.eventually_le_const (l.trans_lt (ENNReal.lt_add_right fin p.ne')), b.2.eventually_ne b.1] with m x y
  rwa [ENNReal.add_sub_cancel_left y] at x

end Jumps

def mixed (k : X.Lim) (j : ℕ → ℕ) (A : Set (ℚ × X.Lim) × Set (ℚ × X.Lim)) : Set (ℚ × X.Lim) := moved (k * ·) A.1 ∪ moved (fastSubsequence j) A.2

theorem exists_constants [Finite α] {A B : α → Set (ℚ × X.Lim) × Set (ℚ × X.Lim)} {T : α → ℚ} {r : α → ℝ≥0∞} (fa : ∀ a, (A a).1.Finite ∧ (A a).2.Finite)
    (fb : ∀ a, (B a).1.Finite ∧ (B a).2.Finite) :
    let P (k j) := ∀ a, X.geometry.G (idealInDegree X.geometry.toSpace (mixed X k j (A a)) (T a)) (idealInDegree X.geometry.toSpace (mixed X k j (B a)) (T a)) ≤ r a
    (∀ᶠ j in fast, ∃ k ∈ consts X.Lim, P k j) → ∃ k : ℕ → X.Lim, (∀ m, k m ∈ consts X.Lim) ∧ ∀ᶠ j in fast, jump j k ∈ consts X.Lim ∧ P (jump j k) j := by
  intro P h
  let rep (f : X.Lim) := (UltraPower.mk_surjective late f).choose
  let z (A : Set (ℚ × X.Lim) × Set (ℚ × X.Lim)) (c : K) (m n : ℕ) : A.1 ⊕ A.2 → X.F := Sum.elim (fun p => emb K X.F c * rep p.1.2 m) fun p => rep p.1.2 n
  let t (A : Set (ℚ × X.Lim) × Set (ℚ × X.Lim)) (T : ℚ) : A.1 ⊕ A.2 → Unit → ℝ := Sum.elim (fun p _ => T - p.1.1) fun p _ => T - p.1.1
  have eq (c : ℕ → K) (j A T) : idealInDegree X.geometry.toSpace (mixed X (.mk late (emb K X.F <| c ·)) j A) T = X.tower.image (fun i => .mk late fun m => z A (c m) m (j m) i) (t A T) := by
    rw [mixed, generatedSubmodule_union, generatedSubmodule_moved, generatedSubmodule_moved, Tower.image, iSup_sum]
    refine congrArg (· ⊔ _) (iSup_congr fun p => congrArg (X.tower.im · _) ?_)
    exact (congrArg _ (UltraPower.mk_surjective late p.1.2).choose_spec.symm).trans (map_mul ..).symm
  let Q (ε m n c) := ∀ a : {a // r a ≠ ∞}, ∀ᶠ i in late, Close K ε (X.tower.κ i * ((r a).toReal + ε))
    (X.tower.row (z (A a) c m n) (fun l => approx (t (A a) (T a) l) m) i) (X.tower.row (z (B a) c m n) (fun l => approx (t (B a) (T a) l) m) i)
  have iff (c : ℕ → K) (j) : P (.mk late (emb K X.F <| c ·)) j ↔ ∀ ε > 0, ∀ᶠ m in late, Q ε m (j m) (c m) := by
    have := fun a => (fa a).1.fintype; have := fun a => (fa a).2.fintype; have := fun a => (fb a).1.fintype; have := fun a => (fb a).2.fintype
    simp only [P, eq, Q, eventually_all]
    refine ⟨fun h ε p a => (X.tower.Rk_le_iff ENNReal.toReal_nonneg).1 ((h a).trans (ENNReal.ofReal_toReal a.2).ge) ε p, fun h a => ?_⟩
    obtain e | fin := eq_or_ne (r a) ∞; simp [e]
    exact ((X.tower.Rk_le_iff ENNReal.toReal_nonneg).2 (h · · ⟨a, fin⟩)).trans ENNReal.ofReal_toReal_le
  obtain ⟨c, good⟩ := exists_selection (P := Q) (fun _ _ _ _ _ l h a => (h a).mono fun _ k => k.weaken l (by gcongr)) <| h.mono fun j => by
    rintro ⟨_, ⟨k, rfl⟩, h⟩
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late k
    exact ⟨c, (iff c j).1 (emb_mk (F := X.F) c ▸ h)⟩
  refine ⟨fun m => .mk late (emb K X.F <| c m ·), fun m => ⟨.mk late (c m), emb_mk _⟩, ?_⟩
  filter_upwards [good, jump_mk fun m n => emb K X.F (c m n)] with j good e
  exact e ▸ ⟨⟨.mk late fun m => c m (j m), emb_mk _⟩, (iff ..).2 good⟩

end FormsAsCovers.Blur.ModuleRanks.Layer
