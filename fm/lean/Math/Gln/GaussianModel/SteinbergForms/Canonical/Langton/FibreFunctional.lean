import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FibreModules

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset
open Theory hiding h_tensor
open Lifting (Nets)
open Lifting.Nets (window mem_window)

section
variable {σ : Type} {𝔅 : Bundles σ} {K : Theory 𝔅} {F : Cx 𝔅} {N c : ℕ} {ρ m : ℝ} {W : Window σ}

variable (𝔅) in
abbrev cell (w : σ → ℝ) : Cx 𝔅 := free (𝔅.O w) Unit 0

theorem h_cell (K : Theory 𝔅) (w) : K.h (F ⊠ cell 𝔅 w) = (K.twist 0 w).h F := h_tensor K

theorem Invariant.cell_cell (δ : Invariant 𝔅) (v w) : δ (F ⊠ cell 𝔅 v ⊠ cell 𝔅 w) = δ (F ⊠ cell 𝔅 (v + w)) := by
  simpa [δ.assoc (F := F), δ.comm (F := F)] using (δ.tensor F).pure' ((pure_free v Unit 0).tensor (pure_free w Unit 0) rfl)

def Flat (K : Theory 𝔅) (F : Cx 𝔅) (c : ℕ) (ρ m : ℝ) : Prop := ∀ j ≠ 0, Int.natAbs j ≤ c → ∀ w : σ → ℝ, (∀ s, |w s| ≤ ρ) → (K.twist j w).h F ≤ m

theorem flat (d : K.Dim N) (p : 0 ≤ m) (h : ∀ j ≠ 0, Int.natAbs j ≤ c + N → ∀ k, Int.natAbs k ≤ 2 * N + 1 → (K.tw j (k * ρ)).h F ≤ m) : Flat K F c ρ (3 ^ N * m) := by
  intro j n l w b
  obtain ⟨s, z, v⟩ := (show (K.twist j w).Dim N from d.tensor _) (2 * ρ) (ρ - w ·) fun s => by have := abs_le.1 (b s); constructor <;> linarith
  have e (t i u) : ((((K.twist j w).tw 0 t).twist 0 (ρ - w ·)).tw i u) = K.tw (j + i) (t + ρ + u) := by simp only [tw, twist_twist, add_zero]; congr 1; ext; simp; ring
  obtain n | n := n.lt_or_gt
  · simpa using h_pred_le v (z.tw 0 0) p fun k _ => by rw [e]; convert h (j + -k) (by omega) (by omega) (2 * k + 1) (by omega) using 3; push_cast; ring
  · simpa using h_succ_le v (z.tw 0 (-(2 * ρ))) p fun k _ => by rw [e]; convert h (j + k) (by omega) (by omega) (-(2 * k + 1)) (by omega) using 3; push_cast; ring

theorem le_size (K : Theory 𝔅) {j w} (m : (j, w) ∈ W) (F) : (K.twist j w).h F ≤ size K W (𝟙 F) := by grw [size, ← single_le_sum (by simp) m]
theorem le_defect (K : Theory 𝔅) {j w} (m : (j, w) ∈ W) (n : j ≠ 0) (F) : (K.twist j w).h F ≤ defect K W F := le_size K (by simp [m, n]) F
theorem defect_nonneg (K : Theory 𝔅) (W F) : 0 ≤ defect K W F := sum_nonneg (by simp)

theorem adds_length (K : Theory 𝔅) : Adds K (Icc (-1 : ℤ) 1 ×ˢ ({0} : Finset (σ → ℝ))) (probe K (𝟙 𝔅.unit)) := by
  refine ⟨fun F => ?_, fun {F G} f => ?_⟩ <;> simp only [probe_val, Theory.unit]
  · grw [← le_size K (j := 0) (w := 0) (by simp)]; simp [abs_of_nonneg]
  grw [← le_defect K (j := 1) (w := 0) (by simp) (by simp) F, ← le_defect K (j := -1) (w := 0) (by simp) (by simp) (cone f), ← defect_nonneg, abs_le]
  change -((K.tw 1 0).h _ + 0 + (K.tw (-1) 0).h _) ≤ _ ∧ _ ≤ (K.tw 1 0).h _ + 0 + (K.tw (-1) 0).h _
  constructor <;> linarith [K.h_cone f, h_le_fibre K f, K.le_source f, (K.tw 1 0).le_source f, (K.tw 1 0).nonneg f]

end

open Lifting Degrees Nets in
theorem exists_nearShort (n V : ℕ) : ∃ U : ℕ, ∀ {A : Nets (Fin 2) n} {S : Unit → A.Parts} {ν} (F : Functional S ν V) {C : RamanujanBound.LenCat ℚ} {M N P : A.Mod C} (u : M ⟶ N)
    (v : N ⟶ P), u ≫ v = 0 → Tors S M → Tors S N → Tors S P →
      |F N.ranks - F M.ranks - F P.ranks| ≤ U * (A.defect U M + A.defect U P + ∑ a ∈ Nets.window _ U, shortError (u.app a) (v.app a)) := by
  by_contra! h
  choose A S ν F C M N P u v z a b c h using h
  have p i a : 0 ≤ shortError ((u i).app a) ((v i).app a) := shortError_nonneg congr(($(z i)).app a)
  have q i U := sum_nonneg (s := Nets.window _ U) fun a _ => p i a
  have d i := (A i).defect_nonneg (C := C i)
  obtain ⟨t, no⟩ := Lifting.Tiny.of_lt (d := fun i U => (A i).defect U (M i) + (A i).defect U (P i) + ∑ a ∈ Nets.window _ U, shortError ((u i).app a) ((v i).app a))
    (fun i U => add_nonneg (add_nonneg (d ..) (d ..)) (q ..))
    (fun i => ((defect_mono ..).add (defect_mono ..)).add fun _ _ l => sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 fun _ => l) fun _ _ _ => p ..) h
  refine no (NearShort.adds (fun i => (F i).valid.1) ⟨z, fun a => ?_⟩ (regular_iff.2 fun U => (t U).of_le (d · _ _) fun i => ?_)
    (regular_iff.2 fun U => (t U).of_le (d · _ _) fun i => ?_) a b c).abs
  · obtain ⟨U, m⟩ := exists_window a
    exact (t U).of_le (p · _) fun i => by grw [← d, ← d, ← single_le_sum (fun _ _ => p ..) m]; simp
  all_goals linarith [d i U (M i), d i U (P i), q i U]

namespace Fibre

theorem homology_le {𝔅 K r S n V c ν} (Y : @Fibre 𝔅 K r S n V c ν) {L Z} (e : Y.L.tensor Z = L) {F m} {a : Fin 2 → ℕ} {k : Fin 2} (p : 0 ≤ m)
    (h : ∀ j ≤ n, ∀ i ≠ 0, Int.natAbs i ≤ n + 2 → (L.twist i (c.d (a + Pi.single k j))).h F ≤ m) :
    ((Y.M L).obj F).homology (fun j => a + Pi.single k j) (Y.A.x k) ≤ (n + 1 : ℕ) * (2 * ((n + 1 : ℕ) * (2 ^ n * m))) := by
  obtain ⟨T, z⟩ := (Y.net k).exists_tower Y.scalar Y.dim.choose_spec Y.acyclic (fun s => mul_nonneg (by simp) (c.pos s).le) (c.d a)
  rw [homology_M]
  refine T.gaps (fun i => by rw [← e, ← tensor_tensor]; exact z ..) (by positivity) fun j l i x y => ?_
  rw [← tw_tensor, h_faces, tw, twist_twist, ← map_nsmul, ← map_add, ← Pi.single_smul]
  exact mul_le_mul (mod_cast n.choose_le_two_pow j) (by simpa [← Pi.zero_def] using h j l i x (by omega)) (by simp) (by simp)

theorem exists_adds (n V : ℕ) : ∃ U ≥ V, ∃ C : NNReal, 0 < C ∧ ∀ {𝔅 K r S c ν} (Y : @Fibre 𝔅 K r S n V c ν) {W : Window _},
    (∀ j, Int.natAbs j ≤ n + 2 → ∀ a ∈ window _ U, (j, c.d a) ∈ W) →
      (∀ F, Y.A.defect V ((Y.M Y.L).obj F) ≤ C * defect Y.L W F) ∧ Adds (C • Y.L) W (Y.number Y.L) := by
  obtain ⟨U, short⟩ := exists_nearShort n V
  obtain ⟨A, a⟩ : ∃ A : ℕ, #(window (Fin 2) (U + V)) * (2 * ((n + 1) * (2 * ((n + 1) * 2 ^ n)))) = A := ⟨_, rfl⟩
  obtain ⟨C, C₀, C₁, C₂, C₃⟩ : ∃ C : ℕ, 0 < C ∧ A ≤ C ∧ V * #(window (Fin 2) V) ≤ C ∧ U * (A + #(window (Fin 2) U)) ≤ C :=
    ⟨A + V * #(window (Fin 2) V) + U * (A + #(window (Fin 2) U)) + 1, by omega⟩
  refine ⟨U + V + n, by omega, C, by simpa, fun {𝔅 K r S c ν} Y W h => ?_⟩
  replace h {j a U'} (m : a ∈ window _ U') (l : U' ≤ U + V + n) (u : Int.natAbs j ≤ n + 2) := h j u a (Iic_subset_Iic.2 (fun _ => l) m)
  have d {U'} (l : U' ≤ U + V) F : Y.A.defect U' ((Y.M Y.L).obj F) ≤ A * defect Y.L W F := by
    refine (Y.A.defect_mono _ l).trans ((sum_le_sum fun a m => sum_le_sum fun k _ => Y.homology_le (tensor_unit _) (defect_nonneg _ W F) fun j l i x y =>
      le_defect _ (h (mem_window.2 fun s => add_le_add (mem_window.1 m s) ?_) le_rfl y) x F).trans_eq (by simp [← a, mul_assoc]))
    by_cases s = k <;> simp [*]
  refine ⟨fun F => by have := defect_nonneg Y.L W F; grw [d (by omega), C₁]; rfl, fun F => ?_, fun {F G} f => ?_⟩ <;>
    simp only [number_eq, size_smul, defect_smul, NNReal.coe_natCast]
  · have : 0 ≤ size Y.L W (𝟙 F) := sum_nonneg (by simp)
    refine (Y.α.valid.abs_le (Y.tors _)).trans ?_
    grw [Nets.size, sum_le_sum fun a m => (Y.len_M ..).trans_le (le_size _ (h m (by omega) (by simp)) F), ← C₂]; simp [mul_assoc]
  have n : (Y.M Y.L).map f ≫ (Y.M Y.L).map (toMappingCone f) = 0 := by
    rw [← Functor.map_comp]; ext; exact RamanujanBound.rank_eq_zero_iff.1 ((Y.rank_M ..).trans (of_null _ (exact_cokernel₂ f).null))
  have x := defect_nonneg Y.L W F; have y := defect_nonneg Y.L W G; have z := defect_nonneg Y.L W (cone f)
  grw [short Y.α _ _ n (Y.tors _) (Y.tors _) (Y.tors _), d (by omega), d (by omega), sum_le_card_nsmul _ _ (defect Y.L W F + defect Y.L W (cone f)), ← C₃, ← y]
  · simp; linarith
  intro a m
  grw [← le_defect _ (h (j := 1) m (by omega) (by simp)) (by simp) F, ← le_defect _ (h (j := -1) m (by omega) (by simp)) (by simp), twist_eq _ 1, twist_eq _ (-1)]
  rw [Lifting.shortError, len_M, len_M, len_M, rank_M, rank_M]
  generalize Y.L.twist 0 _ = L
  linarith [L.exact (exact_cokernel₂ f), h_le_fibre L f, h_cone_le L f]

theorem exists_poly' (n : ℕ) [NeZero n] {W : Window (Fin 2)} {k : ℕ} {ρ : ℝ} (p : 0 < ρ) (u : ∀ q ∈ W, q.1.natAbs ≤ k) : ∃ C,
    ∀ {𝔅 K r S V c ν} (Y : @Fibre 𝔅 K r S n V c ν) {δ F m T}, 0 < T → W.Within (T * ρ) → Adds Y.L W δ → 0 ≤ m → Flat Y.L F (k + n + 1) (2 * (T * ρ)) m →
      ∃ G ∈ polys n, ∀ x : Fin 2 → ℝ, (∀ s, |x s| ≤ ρ) → |δ (F ⊠ cell _ (T • x)) - G x| ≤ C * m := by
  obtain ⟨C, h⟩ := whitney₂ n (neg_lt_self p)
  refine ⟨C * ((n + 1 : ℕ) * (3 * (#W * ((n + 1 : ℕ) * 2 ^ n)))), fun {𝔅 K r S V c ν} Y δ F m T pos w A z f => ?_⟩
  have box {q} (a : q ∈ W) {x : Fin 2 → ℝ} (b : ∀ s, x s ∈ Set.Icc (-ρ) ρ) (s) : |(q.2 + T • x) s| ≤ 2 * (T * ρ) := by
    grw [Pi.add_apply, abs_add_le, w q a, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos, abs_le.2 (b s), two_mul]
  obtain ⟨M, bound⟩ : ∃ M, ∀ x : Fin 2 → ℝ, (∀ s, x s ∈ Set.Icc (-ρ) ρ) → |δ (F ⊠ cell _ (T • x))| ≤ M := by
    obtain ⟨N, d⟩ := Y.dim
    choose M b using fun j => (d.tw j 0).exists_small F (2 * N)
    refine ⟨∑ q ∈ W, spread N ⌈2 * (T * ρ)⌉₊ * M q.1, fun x u => (A.abs_le _).trans (sum_le_sum fun q a => (h_cell ..).trans_le ?_)⟩
    simpa [tw, ← Pi.zero_def] using (d.tw q.1 0).twist_le (b _).nonneg (fun j l k _ => b _ j l k (by norm_cast; omega)) fun s => (box a u s).trans (Nat.le_ceil _)
  have step (x : ℕ → Fin 2 → ℝ) (s) {t} (o : 0 < t) (e : ∀ j, x 0 + j • Pi.single s t = x j) (b : ∀ j ≤ n, ∀ s, x j s ∈ Set.Icc (-ρ) ρ) :
      |alt n fun j => δ (F ⊠ cell _ (T • x j))| ≤ (n + 1 : ℕ) * (3 * (#W * ((n + 1 : ℕ) * (2 ^ n * m)))) := by
    replace o := mul_pos pos o
    replace e (j : ℕ) : T • x 0 + j • Pi.single s (T * t) = T • x j := by rw [← e j, smul_add, smul_comm T, ← Pi.single_smul' _ T]; rfl
    obtain ⟨y, h⟩ := Y.exists_net s _ o
    obtain ⟨T, v⟩ := h.exists_tower Y.scalar Y.dim.choose_spec Y.acyclic (by simp [o.le]) (T • x 0)
    refine le_of_eq_of_le (by simp [alt, (δ.tensor F).pure' (pure_cells _), e, δ.comm (A := F), -nsmul_eq_mul, -Invariant.tensor_val]; simp [δ.comm (A := F)])
      (T.euler (by positivity) (A.tensor F) (v F) u fun q a j l i x y => ?_)
    rw [← twist_tensor, h_faces, e, twist_twist, add_zero]
    exact mul_le_mul (mod_cast n.choose_le_two_pow j) (f i x y _ (box a (b j l))) (by simp) (by simp)
  have mem {y t} (a : -ρ ≤ y) (o : 0 < t) (b : y + n * t ≤ ρ) {j} (l : j ≤ n) : y + j * t ∈ Set.Icc (-ρ) ρ := ⟨le_add_of_le_of_nonneg a (by positivity), by grw [l, b]⟩
  simpa only [mul_assoc, abs_le (b := ρ), Set.mem_Icc] using h (fun x => δ (F ⊠ cell _ (T • x))) _ (by positivity) fun x v =>
    ⟨⟨⟨M, fun y u => bound _ (Fin.forall_fin_two.2 ⟨u, v⟩)⟩, fun y t a o b =>
      step _ 0 o (fun _ => funext (by simp [-Matrix.cons_add])) fun j l => Fin.forall_fin_two.2 ⟨mem a o b l, v⟩⟩,
    ⟨M, fun y u => bound _ (Fin.forall_fin_two.2 ⟨v, u⟩)⟩, fun y t a o b => step _ 1 o (fun _ => funext (by simp [-Matrix.cons_add])) fun j l => Fin.forall_fin_two.2 ⟨v, mem a o b l⟩⟩

theorem exists_poly (n : ℕ) [NeZero n] {W : Window (Fin 2)} {k : ℕ} {ρ} (p : 0 < ρ) (w : W.Within ρ) (u : ∀ q ∈ W, q.1.natAbs ≤ k) : ∃ C,
    ∀ {𝔅 K r S V c ν} (Y : @Fibre 𝔅 K r S n V c ν) {δ F m}, Adds Y.L W δ → 0 ≤ m → Flat Y.L F (k + n + 1) (2 * ρ) m →
      ∃ G ∈ polys n, ∀ x : Fin 2 → ℝ, (∀ s, |x s| ≤ ρ) → |δ (F ⊠ cell _ x) - G x| ≤ C * m :=
  (exists_poly' n p u).imp fun _ h _ _ _ _ _ _ _ Y _ _ _ => by simpa only [one_smul, one_mul] using h Y one_pos (by simpa)

end SteinbergForms.Canonical.Langton.Fibre
