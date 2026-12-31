import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Products
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Ideals
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Equations Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {Y A Y' A' B : Ω.Sub Unit} {Z : Set Site} {s s' : Set ℝ} {t θ ε δ c : ℝ}

variable (S) in
theorem _root_.SteinbergRankThree.Equations.isCell : ∀ᶠ E in plateau G t, S.IsCell E := by
  filter_upwards [plateau_support S.nhd_mem, plateau_ne_zero] with E s z using ⟨s, z⟩

variable [IsRich Ω]

theorem eventually_acts_le {T : ℝ} (a : v.field A) (p : 0 < t) (l : t ≤ T) (h : ∀ᶠ E in plateau G T, v.acts E Y A < (t / T) ^ 2 * ε) :
    ∀ᶠ E in plateau G t, v.acts E Y A < ε := by
  have q := p.trans_le l
  have r := div_pos q p
  filter_upwards [(div_mul_cancel₀ T p.ne' ▸ tendsto_smul_plateau r).eventually (h.and (isCell S))] with E ⟨h, e⟩
  have k := v.area_mul_acts_mono e a (E' := E) (fun g => by simpa [r.le] using le_mul_of_one_le_left (E.nonneg g) ((one_le_div p).2 l)) Y
  have x : E.area = ((T / t) • E).area * (t / T) ^ 2 := by rw [Divisor.area_smul, max_eq_left r.le]; field_simp
  rw [x, mul_assoc] at k
  exact lt_of_mul_lt_mul_left ((le_of_mul_le_mul_left k e.pos).trans_lt h) (sq_nonneg _)

namespace Symmetries
variable (R : v.Symmetries Φ)

def Jumps (s : Set ℝ) (t t' : ℝ) : Prop := ∀ ε > 0, ∃ ρ > 0, ∃ Y A, R.Holds s t (ε * ρ) Y A ∧ ∃ᶠ E in plateau G t', ρ ≤ v.acts E Y A

structure Still (θ ε : ℝ) (B : Ω.Sub Unit) : Prop where
  mem : R.field B
  le (φ) : ∃ V ∈ 𝓝 (1 : G), ∀ E : Profile G, tsupport E ⊆ V → E.peak ≤ θ * (R.scaling φ).scale → v.acts E (R.act φ B) (R.act φ B) ≤ ε

variable {R}

theorem Still.act (h : R.Still θ ε B) (χ) : R.Still (θ * (R.scaling χ).scale) ε (R.act χ B) := ⟨R.act.mem χ h.1, fun φ => by
  simpa only [R.act.mul_apply _ _ h.1, R.scale_mul, mul_assoc] using h.le (χ * φ)⟩

theorem Still.translate (h : R.Still θ ε B) (u) : R.Still θ ε (v.act u B) := by
  obtain ⟨φ, s, e⟩ := R.translate u
  simpa [s, e h.1] using h.act φ

namespace Holds
variable (h : R.Holds s t ε Y A)
include h

theorem mono (l : ε ≤ δ) : R.Holds s t δ Y A := ⟨h.1, h.2, fun φ m => (h.le φ m).mono fun _ k => k.trans l⟩

theorem copy (g) : R.Holds s t ε (perm g Y) (perm g A) := ⟨R.field.perm_mem g h.1, R.field.perm_mem g h.2, fun φ m => by
  filter_upwards [h.le φ m, isCell S] with E l e
  rwa [(R.act φ).map_perm g h.1, (R.act φ).map_perm g h.2, v.acts_perm e (R.field_le (R.act.mem φ h.2))]⟩

theorem act (χ) (l : ∀ a ∈ s', (R.scaling χ).scale * a ∈ s) : R.Holds s' ((R.scaling χ).scale * t) ε (R.act χ Y) (R.act χ A) :=
  ⟨R.act.mem χ h.1, R.act.mem χ h.2, fun φ m => by
    simpa only [R.act.mul_apply _ _ h.1, R.act.mul_apply _ _ h.2, R.scale_mul, mul_assoc, mul_left_comm] using h.le (χ * φ) (R.scale_mul χ φ ▸ l _ m)⟩

theorem translate (u) : R.Holds s t ε (v.act u Y) (v.act u A) := by
  obtain ⟨φ, k, e⟩ := R.translate u
  simpa [k, e h.1, e h.2] using h.act (s' := s) φ

theorem sum (k : R.Holds s t δ Y' A') (y : On Z Y) (a : On Z A) (y' : On Zᶜ Y') (a' : On Zᶜ A') :
    R.Holds s t (ε * exc ⊤ A' + δ * exc ⊤ A) (Y ⊔ Y') (A ⊔ A') := ⟨Class.sup _ h.1 k.1, Class.sup _ h.2 k.2, fun φ m => by
  filter_upwards [h.le φ m, k.le φ m, isCell S] with E l l' e
  have r {A : Ω.Sub Unit} (a : R.field A) : exc ⊤ (R.act φ A) = exc ⊤ A := by simp [exc, PartialRankEmbedding.rk_eq _ a]
  have := exc_nonneg ⊤ A; have := exc_nonneg ⊤ A'
  grw [PHom.map_sup _ h.1 k.1, PHom.map_sup _ h.2 k.2, v.acts_sum_le e (R.field_le (R.act.mem φ h.2)) (R.field_le (R.act.mem φ k.2))
    ((R.act φ).on h.1 y) ((R.act φ).on h.2 a) ((R.act φ).on k.2 a') ((R.act φ).on k.1 y'), r h.2, r k.2, l, l']⟩

end Holds

variable (R) in
def Binomial (θ ε : ℝ) (k : ℕ) (Y A : Ω.Sub Unit) : Prop := ∀ j : ℕ, R.Holds .univ (j * θ) ((2 * ε) ^ k / ε ^ j) Y A

theorem binomial_zero (p : 0 < ε) (l : ε ≤ 1) : R.Binomial θ ε 0 ⊤ ⊥ := fun j => ⟨Class.top _, Class.bot _, fun φ _ => (isCell S).mono fun _ e => by
  grw [v.acts_le_rk e (R.field_le (R.act.mem φ (Class.bot _))), rk_le_one]
  exact (one_le_div (by positivity)).2 (pow_le_one₀ p.le l)⟩

theorem Binomial.succ {k} (h : R.Binomial θ ε k Y A) (pθ : 0 < θ) (pε : 0 < ε) (b : R.Still (8 * θ) (ε / 514) B) (z : Z.Countable) (on : On Z B)
    (y : On Zᶜ Y) (a : On Zᶜ A) : R.Binomial θ ε (k + 1) (B ⊓ Y) (B ⊔ A) := fun j => by
  obtain ⟨fY, fA, -⟩ := h 0
  refine ⟨Class.inf _ b.1 fY, Class.sup _ b.1 fA, fun φ m => ?_⟩
  obtain _ | j := j
  · exact plateau_bounds.mono fun E e => (e.1 (le_antisymm (fun g => by simpa using e.2 g) E.nonneg)).elim
  obtain ⟨V, n, s⟩ := b.le φ
  have := R.scale_pos φ
  have lt : (j / (j + 1) : ℝ) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
  have prev : ∀ᶠ E in plateau G ((R.scaling φ).scale * ((j + 1 : ℕ) * θ)),
      (j / (j + 1) : ℝ) ^ 2 * v.acts ((j / (j + 1) : ℝ) • E) (R.act φ Y) (R.act φ A) ≤ (2 * ε) ^ k / ε ^ j := by
    obtain rfl | p := j.eq_zero_or_pos
    · exact .of_forall fun _ => by simp; positivity
    have e : (j / (j + 1) : ℝ) * ((R.scaling φ).scale * ((j + 1 : ℕ) * θ)) = (R.scaling φ).scale * (j * θ) := by push_cast; field_simp
    exact ((e ▸ tendsto_smul_plateau (by positivity)).eventually ((h j).le φ m)).mono fun _ =>
      (mul_le_of_le_one_left (v.acts_nonneg ..) (pow_le_one₀ (by positivity) lt.le)).trans
  filter_upwards [prev, (h (j + 1)).le φ m, v.acts_still_mul (t := (R.scaling φ).scale * ((j + 1 : ℕ) * θ)) (R.field_le (R.act.mem φ b.1))
    (mul_pos this pθ) (by positivity) lt (by push_cast; field_simp; ring) n (fun E a b => s E a (by linarith)) (R.field_le (R.act.mem φ fA)) z
    ((R.act φ).on b.1 on) ((R.act φ).on fY y) ((R.act φ).on fA a)] with E l₁ l₂ l
  grw [PHom.map_inf _ b.1 fY, PHom.map_sup _ b.1 fA, l, l₁, l₂]
  exact le_of_eq (by simp only [pow_succ]; field_simp; ring)

variable (R) in
inductive Word (θ ε : ℝ) : Set Site → ℕ → Ω.Sub Unit → Ω.Sub Unit → Prop
  | one {Z : Set Site} {B} : Z.Countable → On Z B → R.Still (8 * θ) (ε / 514) B → Word θ ε Z 1 B B
  | mul {Z Z' k k' Y A Y' A'} : Word θ ε Z k Y A → Word θ ε Z' k' Y' A' → Disjoint Z Z' → Word θ ε (Z ∪ Z') (k' + k) (Y ⊓ Y') (A ⊔ A')

namespace Word
variable {k : ℕ} (w : R.Word θ ε Z k Y A)
include w

theorem spec : Z.Countable ∧ (v.field.toClass ⊓ On Z) Y ∧ (v.field.toClass ⊓ On Z) A := by
  induction w with
  | one z o b => exact ⟨z, ⟨R.field_le b.1, o⟩, R.field_le b.1, o⟩
  | mul _ _ _ h k =>
    exact ⟨h.1.union k.1, Class.inf _ ⟨h.2.1.1, On.inl h.2.1.2⟩ ⟨k.2.1.1, On.inr k.2.1.2⟩, Class.sup _ ⟨h.2.2.1, On.inl h.2.2.2⟩ ⟨k.2.2.1, On.inr k.2.2.2⟩⟩

theorem copy (g : Equiv.Perm Site) : R.Word θ ε (g '' Z) k (perm g Y) (perm g A) := by
  induction w with
  | one z o b =>
    refine .one (z.image g) (On.image o g) ⟨R.field.perm_mem g b.1, fun φ => ?_⟩
    obtain ⟨V, n, h⟩ := b.le φ
    refine ⟨_, inter_mem n S.nhd_mem, fun E s l => le_of_eq_of_le ?_ (h E (s.trans Set.inter_subset_left) l)⟩
    obtain rfl | z := eq_or_ne E 0
    · simp [acts]
    · rw [(R.act φ).map_perm g b.1, v.acts_perm ⟨s.trans Set.inter_subset_right, z⟩ (R.field_le (R.act.mem φ b.1))]
  | mul _ _ d h k => simpa [Set.image_union] using h.mul k (Set.disjoint_image_of_injective g.injective d)

theorem translate (u) : R.Word θ ε Z k (v.act u Y) (v.act u A) := by
  induction w with
  | one z o b => exact .one z ((v.act u).on (R.field_le b.1) o) (b.translate u)
  | mul w w' d h k => rw [PHom.map_inf _ w.spec.2.1.1 w'.spec.2.1.1, PHom.map_sup _ w.spec.2.2.1 w'.spec.2.2.1]; exact h.mul k d

theorem binomial (pθ : 0 < θ) (pε : 0 < ε) {n} (h : R.Binomial θ ε n Y' A') (y : On Zᶜ Y') (a : On Zᶜ A') : R.Binomial θ ε (n + k) (Y ⊓ Y') (A ⊔ A') := by
  induction w generalizing n Y' A' with
  | one z o b => exact h.succ pθ pε b z o y a
  | mul _ w d ih ih' =>
    rw [← add_assoc, inf_assoc, sup_assoc]
    exact ih (ih' h (On.mono y (by simp)) (On.mono a (by simp)))
      (Class.inf _ (On.mono w.spec.2.1.2 d.subset_compl_left) (On.mono y (by simp))) (Class.sup _ (On.mono w.spec.2.2.2 d.subset_compl_left) (On.mono a (by simp)))

end Word

theorem exists_word (o : v.AddsOrders) : ∃ c > (0 : ℝ), ∀ {θ ε Θ ρ B}, 0 < Θ → 0 < ρ → R.Still (8 * θ) (ε / 514) B → (∃ᶠ E in plateau G Θ, ρ ≤ v.acts E B B) →
    ∀ n : ℕ, ∃ Z Y A, R.Word θ ε Z (2 ^ n) Y A ∧ ∃ᶠ E in plateau G (2 * 2 ^ n * Θ), (c * ρ) ^ 2 ^ n / 4 ≤ v.acts E Y A := by
  obtain ⟨C, o⟩ := o
  refine ⟨(8 ^ C)⁻¹, by positivity, fun {θ ε Θ ρ B} pΘ pρ b f n => ?_⟩
  have big (n : ℕ) : Θ ≤ 2 ^ n * Θ := le_mul_of_one_le_left pΘ.le (one_le_pow₀ one_le_two)
  obtain ⟨Z, Y, A, w, low⟩ : ∃ Z Y A, R.Word θ ε Z (2 ^ n) Y A ∧
      ∃ᶠ E in plateau G (2 * 2 ^ n * Θ - Θ), ((8 ^ C)⁻¹ * ρ) ^ 2 ^ n * (8 * 2 ^ n) ^ C ≤ v.acts E Y A := by
    induction n with
    | zero =>
      obtain ⟨Z, z, on, -⟩ := Sys.exists_sites B B
      exact ⟨Z, B, B, .one z on b, by simpa [two_mul, mul_right_comm _ ρ] using f⟩
    | succ n ih =>
      obtain ⟨Z, Y, A, w, low⟩ := ih
      obtain ⟨z, y, a⟩ := w.spec
      obtain ⟨g, d⟩ := Site.exists_disjoint z z
      obtain ⟨-, y', a'⟩ := (w.copy g).spec
      have big := big n
      have pT : 0 < 2 * 2 ^ (n + 1) * Θ - Θ := by rw [pow_succ]; linarith
      obtain ⟨u, low⟩ := o (t := 2 * 2 ^ n * Θ - Θ) (t' := 2 * 2 ^ n * Θ - Θ) (T := 2 * 2 ^ (n + 1) * Θ - Θ) pΘ (by linarith) (by linarith) (by rw [pow_succ]; linarith)
        y.1 a.1 y'.1 a'.1 y.2 a.2 (On.mono y'.2 d.subset_compl_left) (On.mono a'.2 d.subset_compl_left) (by positivity) (by positivity) low
        (low.mp ((isCell S).mono fun E e => (v.acts_perm e a.1 g Y).ge.trans'))
      refine ⟨_, _, _, Nat.two_pow_succ n ▸ (w.translate u).mul (w.copy g) d, low.mono fun _ => le_trans ?_⟩
      grw [← show (8 * 2 ^ (n + 1) / (8 * 2 ^ n) / (8 * 2 ^ n) : ℝ) ≤ Θ / (2 * 2 ^ (n + 1) * Θ - Θ) by rw [le_div_iff₀ pT, pow_succ]; field_simp; linarith]
      rw [div_pow, div_pow, Nat.two_pow_succ n, pow_add _ (2 ^ n)]; exact le_of_eq (by field_simp)
  refine ⟨Z, Y, A, w, fun no => low ?_⟩
  have big := big n
  simp only [not_le] at no ⊢
  refine eventually_acts_le w.spec.2.2.1 (by linarith) (sub_le_self _ pΘ.le) (no.mono fun _ h => h.trans_le ?_)
  grw [← show 1 / 2 ≤ (2 * 2 ^ n * Θ - Θ) / (2 * 2 ^ n * Θ) by rw [le_div_iff₀ (by positivity)]; linarith,
    ← one_le_pow₀ (a := (8 * 2 ^ n : ℝ)) (by linarith [one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two])]
  linarith

end Symmetries

namespace Setting
variable (R : v.Setting Φ) (o : v.AddsOrders)
include o

theorem exists_ratio : ∃ r > 0, ∀ t > 0, R.Jumps .univ t (r * t) := by
  obtain ⟨c, pc, powers⟩ := R.exists_word o
  obtain ⟨ρ, pρ, Θ, pΘ, B, b, f⟩ := v.exists_varies R
  obtain ⟨η, p, l, small⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ (c * ρ) ^ 2 / 8 := ⟨min 1 _, by positivity, min_le_left .., min_le_right 1 ((c * ρ) ^ 2 / 8)⟩
  obtain ⟨θ, pθ, still⟩ := R.still b (η / 514) (by positivity)
  refine ⟨32 * Θ / θ, by positivity, fun t pt ε e => ?_⟩
  obtain ⟨n, tail⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)).eventually_le_const (div_pos e four_pos)).exists
  obtain ⟨s, x⟩ : ∃ s, Real.exp s = 8 * t / θ / 2 ^ n := ⟨_, Real.exp_log (by positivity)⟩
  have := plateau_neBot (G := G) (t := Real.exp s * Θ) (by positivity)
  have still := (⟨b, still⟩ : R.Still θ _ B).act (R.Fr s)
  rw [show θ * (R.scaling (R.Fr s)).scale = 8 * (t / 2 ^ n) by rw [R.scale_Fr, x]; field_simp] at still
  obtain ⟨Z, Y, A, w, low⟩ := powers (by positivity) pρ still (f s).frequently (n + 1)
  rw [show 2 * 2 ^ (n + 1) * (Real.exp s * Θ) = 32 * Θ / θ * t by rw [x]; field_simp; ring, pow_succ', pow_mul] at low
  have h := w.binomial (by positivity) p (Symmetries.binomial_zero p l) (Class.top _) (Class.bot _) (2 ^ n)
  rw [show ((2 ^ n : ℕ) : ℝ) * (t / 2 ^ n) = t by push_cast; field_simp, inf_top_eq, sup_bot_eq, zero_add, pow_succ', pow_mul, ← div_pow] at h
  refine ⟨_, by positivity, Y, A, h.mono ?_, low⟩
  calc _ ≤ (1 / 2 * (c * ρ) ^ 2) ^ 2 ^ n := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p).2 (by nlinarith)) _
    _ ≤ _ := by grw [mul_pow, show (1 / 2 : ℝ) ^ 2 ^ n ≤ _ from tail]; linarith

theorem frequently_jumps (f : s.Finite) {q : ℝ} (l : 1 < q) : ∃ᶠ t in 𝓝[>] 0, ∃ a ∈ Set.Ioc 0 q, R.Jumps s t (a * t) := by
  obtain ⟨r, pr, jumps⟩ := R.exists_ratio o
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt r l
  obtain ⟨a, pa, rfl⟩ : ∃ a > 0, a ^ (n + 1) = r := ⟨_, Real.rpow_pos_of_pos pr _, Real.rpow_inv_natCast_pow pr.le n.succ_ne_zero⟩
  have le : a ≤ q := le_of_pow_le_pow_left₀ n.succ_ne_zero (by linarith) (big.le.trans (pow_le_pow_right₀ l.le n.le_succ))
  intro no
  have no : ∀ᶠ t in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ > 0, ∀ Y A, R.Holds s t (δ * ρ) Y A → ∀ᶠ E in plateau G (a * t), v.acts E Y A ≤ ρ := no.mono fun t h => by
    have h : ¬R.Jumps s t (a * t) := fun k => h ⟨a, ⟨pa, le⟩, k⟩
    unfold Symmetries.Jumps at h; push Not at h
    obtain ⟨ε, e, h⟩ := h
    filter_upwards [Ioo_mem_nhdsGT e] with δ d ρ p Y A k using (h ρ p Y A (k.mono (by grw [d.2]))).mono fun _ => le_of_lt
  have main (n : ℕ) : ∀ M : Set ℝ, M.Finite → ∀ᶠ t in 𝓝[>] 0, ∃ ε > 0, ∀ ρ > 0, ∀ Y A, R.Holds .univ t (ε * ρ) Y A → R.Holds M (a ^ n * t) ρ Y A := by
    induction n with
    | zero => exact fun M _ => .of_forall fun t => ⟨1, one_pos, fun ρ _ Y A h => ⟨h.1, h.2, fun φ _ => by simpa using h.le φ trivial⟩⟩
    | succ n ih =>
      intro M m
      have lim {c : ℝ} (p : 0 < c) : Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] (0 : ℝ)))
      filter_upwards [ih _ (m.mul f), (m.inter_of_left (.Ioi 0)).eventually_all.2 fun c p => ((lim p.2).comp (lim (pow_pos pa n))).eventually no] with t ⟨ε, e, ih⟩ no
      obtain ⟨δ, no, d⟩ := (((m.inter_of_left _).eventually_all.2 no).and self_mem_nhdsWithin).exists
      refine ⟨ε * δ, mul_pos e d, fun ρ p Y A h => ⟨h.1, h.2, fun φ k => ?_⟩⟩
      convert no _ ⟨k, R.scale_pos φ⟩ ρ p _ _ ((ih _ (mul_pos d p) Y A (by rwa [← mul_assoc])).act φ fun _ => Set.mul_mem_mul k) using 2
      dsimp; ring
  obtain ⟨t, ⟨ε, e, main⟩, p⟩ := ((main (n + 1) {1} (by simp)).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, p, Y, A, h, f⟩ := jumps t p _ (half_pos e)
  have k := (main _ (half_pos p) Y A (h.mono (by linarith))).le 1 (by simp)
  rw [R.scale_one, one_mul, R.act.one_apply h.1, R.act.one_apply h.2] at k
  exact f (k.mono fun _ _ => by linarith)

end Setting
end SteinbergRankThree.Surface.Var
