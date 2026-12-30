import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Bogomolov

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal
open FormsAsCovers.Blur.Long (IsRow IsProduct HasVolume HasVolumes)

variable {K F σ α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d}
local notation "R" => UltraPower F late
local notation "𝔫" => d * Fintype.card σ

structure Flow.IsFiltration (φ : Flow X) (E : ℝ → Set R) (D : σ → ℝ) : Prop where
  sec (θ : ℝ) : E θ ⊆ X.𝒜 (θ • D)
  copy (θ : ℝ) (g : 𝔖) {f : R} : f ∈ E θ → g • f ∈ E θ
  one : 1 ∈ E 0
  mul (θ δ : ℝ) : E θ * E δ ⊆ E (θ + δ)
  unit {θ : ℝ} : 0 ≤ θ → ∃ u ∈ E θ, IsUnit u
  root {k : ℕ} : k ≠ 0 → ∀ θ, φ.root k '' E (k * θ) = E θ

variable {φ : Flow X} {t : σ → ℚ} {k : ℕ} {θ v : ℝ} {Y B : Set (UltraPower F late)}

namespace Flow.IsFiltration
variable {E E' : ℝ → Set (UltraPower F late)} {D D' : σ → ℝ} (h : φ.IsFiltration E D) (h' : φ.IsFiltration E' D')
include h

theorem ideal (θ) : IsIdeal X (E θ) := ⟨⟨_, h.sec θ⟩, h.copy θ⟩

theorem pow (θ) (k : ℕ) : E θ ^ k ⊆ E (k * θ) := by
  induction k with
  | zero => simpa using h.one
  | succ k i => simpa [pow_succ, add_mul] using (mul_subset_mul_right i).trans (h.mul _ θ)

theorem long (θ k) (ne : k ≠ 0) : φ.root k '' E θ ^ k ⊆ E θ := (image_mono (h.pow θ k)).trans_eq (h.root ne θ)

include h' in
theorem scale (ne : k ≠ 0) (θ δ t) : Flows.size X (E (k * θ) * E' (k * δ)) ((k : ℝ) • t) = k ^ 𝔫 * Flows.size X (E θ * E' δ) t := by
  rw [φ.size ne ((h.ideal _).mul (h'.ideal _)).1, image_mul, h.root ne, h'.root ne]

variable [NeZero d] [Serves K F]

theorem full (p : 0 ≤ θ) : φ.IsFull (E θ) := ⟨h.ideal θ, h.unit p, fun ne => (image_mono ((h.ideal θ).power le_rfl _)).trans (h.long _ _ ne)⟩

theorem size_pow (H : HasVolumes X) (p : Pos t) (k : ℕ) : Flows.size X (E 1 ^ k) (real t) = Flows.size X (E k) (real t) := by
  refine ((h.ideal _).1.size_le (by simpa using h.pow 1 k)).antisymm ?_
  obtain rfl | ne := eq_or_ne k 0
  · exact (size_le_len (h.sec _)).trans (by simpa using (IsIdeal.one (X := X)).1.len_le ⟨1, rfl, isUnit_one⟩)
  obtain ⟨t, q, rfl⟩ : ∃ t', Pos t' ∧ k • t' = t := ⟨fun j => t j / k, fun j => div_pos (p j) (by positivity), by ext; simp [mul_div_cancel₀, ne]⟩
  rw [real_nsmul, ← congrArg E (mul_one (k : ℝ)), φ.size ne (h.ideal _).1, h.root ne]
  exact (h.full zero_le_one).le_size_pow H q (h.long 1) ne

include h' in
theorem size_both (H : HasVolumes X) (p : Pos t) (a b : ℕ) : Flows.size X (E 1 ^ a * E' 1 ^ b) (real t) = Flows.size X (E a * E' b) (real t) := by
  rw [size_congr ((h.ideal 1).pow a).1 (h'.ideal b).1 (by simpa using h'.pow 1 b) (h'.size_pow H p b), ((h.ideal 1).pow a).size_comm (h'.ideal b),
    size_congr (h'.ideal b).1 (h.ideal a).1 (by simpa using h.pow 1 a) (h.size_pow H p a), (h.ideal a).size_comm (h'.ideal b)]

end Flow.IsFiltration

section
variable [DecidableEq α] {a : α → ℕ}

omit [Consts K F] in
theorem exists_subproduct {N N' : α → Set R} (h : IsProduct N' a B) (l : ∀ j, N j ⊆ N' j) : ∃ M ⊆ B, IsProduct N a M := by
  induction h with
  | one => exact ⟨1, le_rfl, .one⟩
  | mul j g _ apart i => obtain ⟨M, sub, p⟩ := i; exact ⟨_, mul_subset_mul (image_mono (l j)) sub, p.mul j g fun x m y n => apart x (l j m) y (sub n)⟩

variable (X) in
structure Exhausts (N : Finset R → α → Set R) (Z : α → Set R) : Prop where
  ideal (j) : IsIdeal X (Z j)
  row (s j) : IsRow X (N s j)
  sub (s j) : N s j ⊆ Z j
  large {j M} : M ⊆ Z j → M.Finite → ∀ᶠ s in atTop, M ⊆ N s j

variable (X) in
def Fills (N : Finset R → α → Set R) (t : σ → ℝ) (a : α → ℕ) (Y : Set R) : Prop :=
  IsIdeal X Y ∧ ∃ B : Finset R → Set R, (∀ s, IsProduct (N s) a (B s)) ∧ (∀ s, B s ⊆ Y) ∧ ∀ c < size X Y t, ∀ᶠ s in atTop, c < size X (B s) t

variable [NeZero d] [Serves K F] {N : Finset (UltraPower F late) → α → Set (UltraPower F late)} {Z : α → Set (UltraPower F late)}

theorem Exhausts.mul (h : Exhausts X N Z) {t} (f : Fills X N t a Y) (j) : Fills X N t (a + Pi.single j 1) (Z j * Y) := by
  obtain ⟨y, B, prod, sub, near⟩ := f
  have fin (s) := (isRow_product (h.row s) (prod s)).finite
  choose g apart using fun s => exists_copy (h.row s j).finite (fin s)
  refine ⟨(h.ideal j).mul y, _, fun s => (prod s).mul j (g s) (apart s), fun s => mul_subset_mul ((h.ideal j).image (h.sub s j) _) (sub s), fun c l => ?_⟩
  obtain ⟨M, le, f, l⟩ := exists_factors (h.ideal j).1 y.1 l
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) M.ncard
  filter_upwards [h.large le f, near _ (sub_lt_self _ p)] with s big near
  have e : ((g s)⁻¹ • ·) '' ((g s • ·) '' N s j * B s) = N s j * ((g s)⁻¹ • ·) '' B s :=
    (image_mul (MulSemiringAction.toRingHom 𝔖 R (g s)⁻¹)).trans (by simp only [image_image, MulSemiringAction.toRingHom_apply, inv_smul_smul, image_id'])
  have x := size_mul_le (t := t) ((h.ideal j).1.mono le) f y.1 (y.image (sub s) (g s)⁻¹)
  rw [size_copy (fin s)] at x
  rw [← size_copy (((h.row s j).finite.image _).mul (fin s)) (g s)⁻¹, e]
  exact lt_of_lt_of_le (by nlinarith [M.ncard.cast_nonneg (α := ℝ)]) ((Graded.mul (h.row s j).sec (y.1.mono (y.image (sub s) (g s)⁻¹))).size_le (t := t) (mul_subset_mul_right big))

theorem Exhausts.pow (h : Exhausts X N Z) {t} (f : Fills X N t a Y) (j k) : Fills X N t (a + Pi.single j k) (Z j ^ k * Y) := by
  induction k with
  | zero => simpa
  | succ k i => simpa only [Pi.single_add, add_assoc, pow_succ', mul_assoc] using h.mul i j

theorem volume_mem (h : Exhausts X N Z) {V : ℝ} (fills : ∀ m : ℕ, ∃ Y, Fills X N ((m : ℝ) • real t) (m • a) Y ∧ (m ≠ 0 → size X Y ((m : ℝ) • real t) = m ^ 𝔫 * V)) {s}
    (vol : HasVolume X (N s) a t v) : v ∈ Icc (X.len (real t)) V := by
  choose Y f e using fills
  choose B prod sub _ using fun m => (f m).2
  exact ⟨len_le_volume (h.row s) vol (prod · s), le_of_tendsto (tendsto_volume vol (prod · s)) <| (eventually_ne_atTop 0).mono fun m ne =>
    (div_le_iff₀' (by positivity)).2 (((f m).1.1.size_le (sub m s)).trans_eq (e m ne))⟩

theorem limit_eq [Fintype α] (H : HasVolumes X) (h : Exhausts X N Z) (p : Pos t) {V : ℝ}
    (fills : ∀ m : ℕ, ∃ Y, Fills X N ((m : ℝ) • real t) (m • a) Y ∧ (m ≠ 0 → size X Y ((m : ℝ) • real t) = m ^ 𝔫 * V)) {w : Finset R → ℝ}
    (vol : ∀ s, ∀ m : ℕ, m ≠ 0 → HasVolume X (N s) (m • a) (m • t) (m ^ 𝔫 * w s)) {l} [NeBot l] (le : l ≤ atTop) (lim : Tendsto w l (𝓝 v)) : V = v := by
  have one (s) : HasVolume X (N s) a t (w s) := by simpa using vol s 1 one_ne_zero
  obtain ⟨pos, upper⟩ := isClosed_Icc.mem_of_tendsto lim (.of_forall fun s => volume_mem h fills (one s))
  replace pos := (len_pos X (t := real t) fun j => Rat.cast_pos.2 (p j)).trans_le pos
  choose D sec using fun j => (h.ideal j).1
  have deg {s a B} (prod : IsProduct (N s) a B) : B ⊆ X.𝒜 (∑ j, (a j : ℝ) • D j) := by
    induction prod with
    | one => simpa using one_sec
    | mul j g _ _ i => simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply, add_comm] using mul_sec (((h.ideal j).image (h.sub s j) g).trans (sec j)) i
  set L := X.len (∑ j, (a j : ℝ) • D j + real t)
  have key (s) (ε) (q : ε > 0) : (V - ε - w s) * w s ≤ L * (v - w s + ε) := by
    obtain ⟨m, ne, key⟩ := bogomolov H (h.row s) p (one s) q
    obtain ⟨Y, ⟨-, B, prod, -, near⟩, e⟩ := fills m
    refine ge_of_tendsto (((lim.sub_const _).add_const _).const_mul _) (le ?_)
    filter_upwards [eventually_all.2 fun j => h.large (h.sub s j) (h.row s j).finite, near (m ^ 𝔫 * (V - ε)) (by rw [e ne]; gcongr; linarith)] with s' big near
    obtain ⟨M, sub, small⟩ := exists_subproduct (prod s') big
    refine le_trans ?_ (key small (h.row s') (prod s') sub (by simpa [Finset.smul_sum, mul_smul] using deg (prod s')) (vol s' m ne))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ((le_div_iff₀' (by positivity)).2 near.le) _) ((X.len_nonneg _).trans (volume_mem h fills (one s)).1)
  have := le_of_tendsto_of_tendsto' ((lim.const_sub V).mul lim) ((lim.const_sub v).const_mul L) fun s => by simpa using le_of_small (key s)
  exact upper.antisymm' (by nlinarith)

end

variable [NeZero d] [Serves K F] {E : Fin 2 → ℝ → Set (UltraPower F late)} {D : Fin 2 → σ → ℝ}

theorem exists_form (H : HasVolumes X) (h : ∀ j, φ.IsFiltration (E j) (D j)) [Fintype β] [Nonempty β] {T : β → σ → ℚ} (p : ∀ i, Pos (T i)) :
    ∃ c : (Fin 𝔫 → Fin 2 ⊕ β) → ℝ, ∀ (a : Fin 2 → ℕ) (b : β → ℕ), b ≠ 0 → size X (E 0 (a 0) * E 1 (a 1)) (real (∑ i, b i • T i)) = ∑ f, c f * ∏ j, (Sum.elim a b (f j) : ℕ) := by
  choose u mem unit using fun j => (h j).unit zero_le_one
  let N (s : Finset R) (j) := insert (u j) (↑s ∩ E j 1)
  have sub (s j) : N s j ⊆ E j 1 := insert_subset (mem j) inter_subset_right
  have ex : Exhausts X N (E · 1) := ⟨fun j => (h j).ideal 1, fun s j => ⟨(s.finite_toSet.inter_of_left _).insert _, ⟨_, .inl rfl, unit j⟩, ((h j).ideal 1).1.mono (sub s j)⟩, sub,
    fun l f => (eventually_ge_atTop f.toFinset).mono fun s k x m => .inr ⟨k (f.mem_toFinset.2 m), l m⟩⟩
  have fills (a : Fin 2 → ℕ) {t} (p : Pos t) (m : ℕ) : ∃ Y, Fills X N ((m : ℝ) • real t) (m • a) Y ∧
      (m ≠ 0 → size X Y ((m : ℝ) • real t) = m ^ 𝔫 * size X (E 0 (a 0) * E 1 (a 1)) (real t)) := by
    refine ⟨E 0 1 ^ (m * a 0) * E 1 1 ^ (m * a 1), ?_, fun ne => ?_⟩
    · convert ex.pow (ex.pow (t := (m : ℝ) • real t) ⟨.one, fun _ => 1, fun _ => .one, fun _ => le_rfl, fun _ l => .of_forall fun _ => l⟩ 1 (m * a 1)) 0 (m * a 0) using 1
      · simp [funext_iff, Fin.forall_fin_two]
      · rw [mul_one]
    · rw [← real_nsmul, (h 0).size_both (h 1) H (pos_nsmul ne p), real_nsmul, Nat.cast_mul, Nat.cast_mul, (h 0).scale (h 1) ne]
  have pos {b : β → ℕ} (ne : b ≠ 0) : Pos (∑ i, b i • T i) := fun j => by
    obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
    rw [Finset.sum_apply]; exact Finset.sum_pos' (fun i _ => nsmul_nonneg (p i j).le _) ⟨i, by simp, pos_nsmul ne (p i) j⟩
  choose c nonneg vol using fun s => H.form (ex.row s) p
  obtain ⟨V, bound⟩ : ∃ V, ∀ s, c s ≤ fun _ => V := ⟨_, fun s f => le_trans (by simpa using Finset.single_le_sum (fun f _ => nonneg s f) (Finset.mem_univ f))
    (volume_mem ex (fills 1 (pos one_ne_zero)) (vol s 1 1 one_ne_zero)).2⟩
  obtain ⟨c', -, lim⟩ := (isCompact_Icc (a := 0) (b := fun _ => V)).ultrafilter_le_nhds ((Ultrafilter.of atTop).map c) (le_principal_iff.2 (mem_map.2 (univ_mem' fun s => ⟨nonneg s, bound s⟩)))
  refine ⟨c', fun a b ne => limit_eq H ex (pos ne) (fills a (pos ne)) (fun s m k => ?_) (Ultrafilter.of_le _)
    (tendsto_finsetSum _ fun f _ => (tendsto_pi_nhds.1 (show Tendsto c _ _ from lim) f).mul_const _)⟩
  have e (i) : Sum.elim (m • a) (m • b) i = m * Sum.elim a b i := by cases i <;> rfl
  convert vol s (m • a) (m • b) (smul_ne_zero k ne) using 1
  · simp only [Finset.smul_sum, Pi.smul_apply, smul_assoc]
  · simp only [e]; simp [Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]

end FormsAsCovers.Blur.Flows
