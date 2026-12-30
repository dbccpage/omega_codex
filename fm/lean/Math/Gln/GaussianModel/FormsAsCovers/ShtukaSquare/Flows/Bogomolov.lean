import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Lengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.FiniteRows

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal
open FormsAsCovers.Blur.Long (IsRow IsProduct HasVolume HasVolumes)

variable {K F σ α : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ}
local notation "R" => UltraPower F late
local notation "𝔫" => d * Fintype.card σ

def frame : Frame := Classical.arbitrary _

def power (N : Set F) : ℕ → Set F
  | 0 => 1
  | k + 1 => fresh frame k '' N * power N k

section
variable {M N : Set F} {k j : ℕ} {y : F}

theorem power_apart (l : k ≤ j) (x : F) (m : y ∈ power N k) : y ⫫ fresh frame j x := by
  induction k generalizing y with
  | zero => exact Set.mem_one.1 m ▸ Apart.one
  | succ k i => obtain ⟨_, ⟨z, -, rfl⟩, _, m, rfl⟩ := m; exact (fresh_apart_fresh frame (by omega) ..).mul (i (by omega) m)

theorem power_mono (l : M ⊆ N) : ∀ k, power M k ⊆ power N k
  | 0 => le_rfl
  | k + 1 => mul_subset_mul (image_mono l) (power_mono l k)

theorem power_finite (f : N.Finite) : ∀ k, (power N k).Finite
  | 0 => finite_one
  | k + 1 => (f.image _).mul (power_finite f k)

theorem image_power (φ : F →ₒ F) (k) : φ '' power N k = power (φ '' N) k := by induction k <;> simp [power, image_mul, image_image, singleton_one, *]

theorem power_mul (k) : power (M * N) k ⊆ power M k * power N k := by
  induction k with
  | zero => simp [power]
  | succ k i =>
    rintro _ ⟨_, ⟨_, ⟨x, m, y, n, rfl⟩, rfl⟩, _, h, rfl⟩
    obtain ⟨a, p, b, q, rfl⟩ := i h
    refine ⟨_, mul_mem_mul (mem_image_of_mem _ m) p, _, mul_mem_mul (mem_image_of_mem _ n) q, ?_⟩
    simp only [fresh_mul]; exact (power_apart le_rfl y p).commute.mul_mul_mul_comm ..

theorem isProduct_power (f : N.Finite) (k : ℕ) : IsProduct (fun _ : Unit => N) (k • 1) (power N k) := by
  induction k with
  | zero => exact .one
  | succ k i =>
    obtain ⟨g, e : ∀ x ∈ N, fresh frame k x = g • x⟩ := Variety.exists_move_on (copySites frame k) f.countable
    rw [power, image_congr e, show (k + 1) • (1 : Unit → ℕ) = k • 1 + Pi.single () 1 by ext; simp]
    exact i.mul () g fun x m y n => e x m ▸ (power_apart le_rfl x n).symm

end

theorem le_of_small {f g : ℝ → ℝ} (h : ∀ ε > 0, f ε ≤ g ε) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : f 0 ≤ g 0 :=
  closure_minimal (s := Ioi 0) h (isClosed_le a b) (by simp)

variable {X : Tower K F late σ d} {N Y Z : Set (UltraPower F late)} {D D' : σ → ℝ} {t : σ → ℚ} {k : ℕ} {v w ε : ℝ}

variable (X) in
structure Flow where
  root : ℕ → R →ₒ R
  onto {k : ℕ} : k ≠ 0 → Function.Surjective (root k)
  const {k : ℕ} : k ≠ 0 → ∀ c, ∃ c', root k (emb (UltraPower K late) R c') = emb (UltraPower K late) R c
  mem {k : ℕ} {s : R} {D : σ → ℝ} : k ≠ 0 → (root k s ∈ X.𝒜 D ↔ s ∈ X.𝒜 ((k : ℝ) • D))
  size {k : ℕ} {M : Set R} : k ≠ 0 → Graded X M → ∀ t, size X M ((k : ℝ) • t) = k ^ 𝔫 * size X (root k '' M) t

structure Flow.IsFull (φ : Flow X) (Z : Set R) : Prop extends IsIdeal X Z where
  unit : ∃ u ∈ Z, IsUnit u
  long {k : ℕ} : k ≠ 0 → φ.root k '' power Z k ⊆ Z

variable {φ : Flow X}

theorem Flow.IsFull.mul (y : φ.IsFull Y) (z : φ.IsFull Z) : φ.IsFull (Y * Z) where
  toIsIdeal := y.1.mul z.1
  unit := let ⟨_, a, u⟩ := y.unit; let ⟨_, b, v⟩ := z.unit; ⟨_, mul_mem_mul a b, u.mul v⟩
  long ne := (image_mono (power_mul _)).trans ((image_mul _).trans_le (mul_subset_mul (y.long ne) (z.long ne)))

theorem IsIdeal.power (z : IsIdeal X Z) (l : N ⊆ Z) : ∀ k, power N k ⊆ Z ^ k
  | 0 => le_rfl
  | k + 1 => pow_succ' Z k ▸ mul_subset_mul (image_subset_iff.2 fun x m => let ⟨g, e⟩ := exists_fresh_eq frame k x; mem_preimage.2 (e ▸ z.copy g (l m))) (z.power l k)

omit [Fintype σ] in
theorem real_nsmul (k : ℕ) (t : σ → ℚ) : real (k • t) = (k : ℝ) • real t := by ext; simp [real]

theorem long_size (k : ℕ) : Long.size X N (k • t) = size X N ((k : ℝ) • real t) := by rw [← real_nsmul]; rfl

theorem tendsto_volume [DecidableEq α] {N : α → Set R} {a} (h : HasVolume X N a t v) {M : ℕ → Set R} (p : ∀ m, IsProduct N (m • a) (M m)) :
    Tendsto (fun m => size X (M m) ((m : ℝ) • real t) / m ^ 𝔫) atTop (𝓝 v) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => (h ε q).mono fun m h => by rw [← long_size]; exact h _ (p m)

theorem bogomolov (H : HasVolumes X) [Fintype α] [DecidableEq α] {N : α → Set R} {a} (rows : ∀ j, IsRow X (N j)) (p : Pos t) (h : HasVolume X N a t v) (q : 0 < ε) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ {N' : α → Set R} {b M B D w}, IsProduct N (m • a) M → (∀ j, IsRow X (N' j)) → IsProduct N' b B → M ⊆ B → B ⊆ X.𝒜 ((m : ℝ) • D) →
      HasVolume X N' b (m • t) (m ^ 𝔫 * w) → (size X B ((m : ℝ) • real t) / m ^ 𝔫 - v) * v ≤ X.len (D + real t) * (w - v + ε) := by
  obtain ⟨m, k, ne⟩ := ((H.bogomolov rows p h q).and (eventually_ne_atTop 0)).exists
  refine ⟨m, ne, fun a b c e f g => ?_⟩
  have := k a b c e f g
  have p : (0 : ℝ) < m ^ 𝔫 := by positivity
  simp only [long_size, real_nsmul, ← smul_add, len_smul m.cast_nonneg] at this
  generalize (m : ℝ) ^ 𝔫 = u at *
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (this.trans_eq ?_)) (mul_pos p p)
  · field_simp
  · ring

variable (X) in
def volume (t : σ → ℚ) (N : Set R) : ℝ := limUnder atTop fun m => size X (power N m) ((m : ℝ) • real t) / m ^ 𝔫

variable (H : HasVolumes X)
include H

theorem hasVolume (r : IsRow X N) (p : Pos t) : HasVolume X (fun _ : Unit => N) 1 t (volume X t N) := by
  obtain ⟨c, -, h⟩ := H.form (fun _ : Unit => r) fun _ : Unit => p
  replace h := h 1 1 one_ne_zero
  rw [Fintype.sum_unique, Pi.one_apply, one_smul] at h
  rwa [volume, (tendsto_volume h (isProduct_power r.finite)).limUnder_eq]

theorem tendsto_power (r : IsRow X N) (p : Pos t) : Tendsto (fun m => size X (power N m) ((m : ℝ) • real t) / m ^ 𝔫) atTop (𝓝 (volume X t N)) :=
  tendsto_volume (hasVolume H r p) (isProduct_power r.finite)

variable [NeZero d] [Serves K F]

omit H in
theorem power_sec (m : N ⊆ X.𝒜 D) (k : ℕ) : power N k ⊆ X.𝒜 ((k : ℝ) • D) := ((isIdeal_sec D).power m k).trans (pow_sec le_rfl k)

omit H in
theorem isRow_product [DecidableEq α] {N : α → Set R} {a} (r : ∀ j, IsRow X (N j)) (h : IsProduct N a Y) : IsRow X Y := by
  induction h with
  | one => exact ⟨finite_one, ⟨1, rfl, isUnit_one⟩, IsIdeal.one.1⟩
  | mul j g _ _ i =>
    obtain ⟨f, ⟨u, m, k⟩, D, s⟩ := r j
    obtain ⟨v, n, l⟩ := i.unit
    exact ⟨(f.image _).mul i.finite, ⟨_, mul_mem_mul (mem_image_of_mem _ m) n, (k.map (MulSemiringAction.toRingHom 𝔖 R g)).mul l⟩,
      Graded.mul ⟨D, (isIdeal_sec D).image s g⟩ i.sec⟩

omit H in
theorem len_le_volume [DecidableEq α] {N : α → Set R} {a} (r : ∀ j, IsRow X (N j)) (h : HasVolume X N a t v) {M : ℕ → Set R} (p : ∀ m, IsProduct N (m • a) (M m)) :
    X.len (real t) ≤ v := ge_of_tendsto (tendsto_volume h p) <| (eventually_ne_atTop 0).mono fun m ne => by
  rw [le_div_iff₀' (by positivity), ← len_smul m.cast_nonneg]
  exact Graded.len_le (isRow_product r (p m)).sec (isRow_product r (p m)).unit

variable (φ) in
theorem Flow.tendsto (r : IsRow X N) (p : Pos t) : Tendsto (fun m => Flows.size X (φ.root m '' power N m) (real t)) atTop (𝓝 (volume X t N)) :=
  (tendsto_power H r p).congr' <| (eventually_ne_atTop 0).mono fun m ne => by
    obtain ⟨D, s⟩ := r.sec
    simp only [φ.size ne ⟨_, power_sec s m⟩]; field_simp

omit H [Fintype σ] in
theorem pos_nsmul (ne : k ≠ 0) (p : Pos t) : Pos (k • t) := fun j => nsmul_pos (p j) ne

theorem Flow.volume_eq (ne : k ≠ 0) (r : IsRow X N) (r' : IsRow X (φ.root k '' N)) (p : Pos t) : volume X (k • t) N = k ^ 𝔫 * volume X t (φ.root k '' N) := by
  obtain ⟨D, s⟩ := r.sec
  refine tendsto_nhds_unique (tendsto_power H r (pos_nsmul ne p)) (((tendsto_power H r' p).const_mul _).congr fun m => ?_)
  rw [real_nsmul, smul_comm, φ.size ne ⟨_, power_sec s m⟩, image_power, mul_div_assoc]

namespace Flow.IsFull
variable (z : φ.IsFull Z) (p : Pos t)
include z p

theorem closure_le (l : Z ⊆ Y) (y : Y ⊆ X.𝒜 D) (bound : ∀ N ⊆ Y, IsRow X N → volume X t N ≤ w) (m : v ∈ closure (volume X t '' {N | N ⊆ Z ∧ IsRow X N})) :
    (Flows.size X Y (real t) - v) * v ≤ X.len (D + real t) * (w - v) := by
  refine closure_minimal (t := {v | (Flows.size X Y (real t) - v) * v ≤ X.len (D + real t) * (w - v)}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) m
  rintro _ ⟨N, ⟨sub, r⟩, rfl⟩
  have h := hasVolume H r p
  have pos := (X.len_nonneg _).trans (len_le_volume (fun _ => r) h (isProduct_power r.finite))
  generalize volume X t N = v at h pos
  suffices ∀ ε > 0, (Flows.size X Y (real t) - ε - v) * v ≤ X.len (D + real t) * (w - v + ε) by simpa using le_of_small this
  intro ε q
  obtain ⟨m, ne, key⟩ := Flows.bogomolov H (fun _ => r) p h q
  obtain ⟨M, le, fin, near⟩ := Graded.exists_finite ⟨D, y⟩ (sub_lt_self (Flows.size X Y (real t)) q)
  obtain ⟨u, mu, unit⟩ := z.unit
  obtain ⟨u, rfl⟩ := φ.onto ne u
  let B := φ.root m ⁻¹' insert (φ.root m u) M ∪ Flows.power N m
  have inside : φ.root m '' B ⊆ Y := image_subset_iff.2 <|
    union_subset (preimage_mono (insert_subset (l mu) le)) ((power_mono sub m).trans (image_subset_iff.1 ((z.long ne).trans l)))
  have sec : B ⊆ X.𝒜 ((m : ℝ) • D) := fun _ k => (φ.mem ne).1 (y (inside (mem_image_of_mem _ k)))
  have mem : u ∈ B := .inl (.inl rfl)
  have row : IsRow X B := ⟨((fin.insert _).preimage (φ.root m).injective.injOn).union (power_finite r.finite m), ⟨u, mem, by simpa [isUnit_iff_rank] using unit⟩, _, sec⟩
  have row' : IsRow X (φ.root m '' B) := ⟨row.finite.image _, ⟨_, mem_image_of_mem _ mem, unit⟩, D, inside.trans y⟩
  have single : IsProduct (fun _ : Unit => B) 1 B := by
    convert (IsProduct.one (N := fun _ : Unit => B)).mul () 1 (by rintro x - _ rfl; exact Apart.one.symm) using 1
    · ext; simp
    · simp
  have := key (isProduct_power r.finite m) (fun _ => row) single subset_union_right sec (φ.volume_eq H ne row row' p ▸ hasVolume H row (pos_nsmul ne p))
  rw [φ.size ne row.sec, mul_div_cancel_left₀ _ (by positivity)] at this
  refine le_trans ?_ (this.trans ?_) <;> gcongr
  · exact near.le.trans (Graded.size_le row'.sec fun f k => let ⟨g, e⟩ := φ.onto ne f; ⟨g, .inl (.inr (e ▸ k)), e⟩)
  · exact X.len_nonneg _
  · exact bound _ inside row'

theorem mem_closure : Flows.size X Z (real t) ∈ closure (volume X t '' {N | N ⊆ Z ∧ IsRow X N}) := by
  obtain ⟨u, m, unit⟩ := z.unit
  have row : IsRow X {u} := ⟨finite_singleton u, ⟨u, rfl, unit⟩, z.graded.mono (singleton_subset_iff.2 m)⟩
  have mem := mem_image_of_mem (volume X t) (a := {N | N ⊆ Z ∧ IsRow X N}) ⟨singleton_subset_iff.2 m, row⟩
  have upper : Flows.size X Z (real t) ∈ upperBounds (volume X t '' {N | N ⊆ Z ∧ IsRow X N}) := forall_mem_image.2 fun N ⟨sub, r⟩ =>
    le_of_tendsto (φ.tendsto H r p) ((eventually_ne_atTop 0).mono fun k ne => z.graded.size_le ((image_mono (power_mono sub k)).trans (z.long ne)))
  obtain ⟨v, lub⟩ := Real.exists_isLUB ⟨_, mem⟩ ⟨_, upper⟩
  obtain ⟨D, sec⟩ := z.graded
  have := z.closure_le H p le_rfl sec (fun N a b => lub.1 ⟨N, ⟨a, b⟩, rfl⟩) (lub.mem_closure ⟨_, mem⟩)
  have pos := (len_pos X (t := real t) fun j => Rat.cast_pos.2 (p j)).trans_le ((len_le_volume (fun _ => row) (hasVolume H row p) (isProduct_power row.finite)).trans (lub.1 mem))
  exact (lub.2 upper).antisymm (by nlinarith) ▸ lub.mem_closure ⟨_, mem⟩

theorem le_size_pow (long : ∀ k ≠ 0, φ.root k '' Z ^ k ⊆ Z) (ne : k ≠ 0) : k ^ 𝔫 * Flows.size X Z (real t) ≤ Flows.size X (Z ^ k) ((k : ℝ) • real t) := by
  rw [← le_div_iff₀' (by positivity)]
  refine closure_minimal (t := Iic _) ?_ isClosed_Iic (z.mem_closure H p)
  rintro _ ⟨N, ⟨sub, r⟩, rfl⟩
  refine le_of_tendsto ((tendsto_power H r p).comp (tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero ne))) ((eventually_ne_atTop 0).mono fun m pos => ?_)
  have := (z.1.pow (m * k)).1.size_le (t := (m : ℝ) • (k : ℝ) • real t) (z.1.power sub _)
  rw [φ.size pos (z.1.pow _).1, pow_mul Z, image_pow] at this
  simp only [Function.comp_apply, id, Nat.cast_mul, mul_smul, mul_pow]
  grw [this, (z.1.pow k).1.size_le (pow_subset_pow_left (long m pos)), mul_div_mul_left _ _ (by positivity)]

end Flow.IsFull
end FormsAsCovers.Blur.Flows
