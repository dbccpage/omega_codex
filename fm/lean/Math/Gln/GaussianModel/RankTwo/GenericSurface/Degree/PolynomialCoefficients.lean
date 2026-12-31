import Gln.GaussianModel.RankTwo.GenericSurface.Degree.IntegerPolynomialOperators
import Gln.GaussianModel.RankTwo.Planes.Matrices.AdditiveFunctor

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} {ι : Type} [Finite ι] {v n m θ : ℝ} {a : ℤ} {c : τ → ℤ} {j k : ℕ} {f g x : ℤ[X]} {h : τ → ℤ[X]} {S T U : τ → ℤ[X] → ℤ[X]}

def dim (v : ℝ) (i : τ) : ℕ := ⌈v * τ.N i⌉₊

theorem ratio_dim (p : 0 ≤ v) : (Width.N τ).Ratio (dim v) v := Width.ratio_ceil _ p
@[gcongr] theorem dim_mono (l : v ≤ n) (i : τ) : dim v i ≤ dim n i := by unfold dim; gcongr
theorem short_dim (v) : Short (dim v : τ → ℕ) := (Short.of_ratio (ratio_dim (abs_nonneg v))).mono (.of_forall (dim_mono (le_abs_self v)))
theorem dim_add (i : τ) : dim (v + n) i ≤ dim v i + dim n i := by simpa only [dim, add_mul] using Nat.ceil_add_le ..
theorem dim_mul (i : τ) : dim (k * v) i ≤ k * dim v i := Nat.ceil_le.2 (by grw [Nat.cast_mul, dim, ← Nat.le_ceil, mul_assoc])

theorem eventually_dim (p : 0 ≤ n) (q : 0 ≤ θ) (l : k * (n + θ) < m) : ∀ᶠ i : τ in τ.𝒰, k * (dim n i + dim θ i) ≤ dim m i :=
  (((Width.ratio_add _ (ratio_dim p) (ratio_dim q)).const_mul _).eventually_lt (ratio_dim (le_trans (by positivity) l.le)) l).mono fun i h => by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (mod_cast τ.N_pos i)] at h; exact_mod_cast h.le

def blocks (v : ℝ) : ℕ := ⌈v⌉₊

abbrev Blocks (v : ℝ) := Fin (blocks v)

theorem dim_le (v : ℝ) (i : τ) : dim v i ≤ blocks v * τ.N i := Nat.ceil_le.2 (by grw [Nat.cast_mul, blocks, ← Nat.le_ceil])

def space (v : ℝ) : Space (.N τ) (fun i => Fin (dim v i)) (Blocks v) :=
  ⟨fun i k => finProdFinEquiv.symm (k.castLE (dim_le v i)), .of_forall fun i => (Equiv.injective _).comp (Fin.castLE_injective (dim_le v i))⟩

def mat (v n : ℝ) (T : τ → ℤ[X] → ℤ[X]) (i : τ) : Matrix (Fin (dim n i)) (Fin (dim v i)) Qbar := .of fun j k => (T i (X ^ k.1)).coeff j

theorem entries_mat {P : (τ → Qbar) → Prop} [SumClosed P]
    (H : ∀ j k : τ → ℕ, (∀ᶠ i in τ.𝒰, j i < dim n i) → (∀ᶠ i in τ.𝒰, k i < dim v i) → P fun i => (T i (X ^ k i)).coeff (j i)) : Entries P (mat v n T) :=
  .of_nat (fun i j k => (T i (X ^ k)).coeff j) H

theorem Tame.adm (t : Tame T) (j : τ → ℕ) {k : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, k i < dim v i) : Adm fun i => ((T i (X ^ k i)).coeff (j i) : Qbar) :=
  let ⟨s, _, e, h⟩ := t.le 1
  ((e.mul (.pow s ((short_dim v).mono (l.mono fun _ => le_of_lt)))).mono fun i => le_major.trans (h i _)).adm

def null (a : ℤ) (k : ℕ) : Ideal ℤ[X] := .span {C a, X ^ k}

theorem null_of_dvd (d : X ^ k ∣ f) : f ∈ null a k := Ideal.mem_of_dvd _ d (Ideal.subset_span (by simp))
theorem null_of_C_dvd (d : C a ∣ f) : f ∈ null a k := Ideal.mem_of_dvd _ d (Ideal.subset_span (.inl rfl))

theorem dvd_coeff (m : f ∈ null a k) (l : j < k) : a ∣ f.coeff j := by
  obtain ⟨f, g, rfl⟩ := Ideal.mem_span_pair.1 m
  simp [coeff_mul_X_pow', l.not_ge]

theorem pow_mem_span (d : C a ∣ x - g) {e : ℕ} (l : k + j ≤ e) : x ^ e ∈ Ideal.span {C (a ^ j), g ^ k} := by
  rw [← add_sub_cancel g x]
  exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span (.inr rfl))
    (Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd d j) (Ideal.subset_span (.inl C_pow.symm))) (l.trans e.le_succ)

theorem pow_null (d : a ∣ x.coeff 0) {e : ℕ} (l : k + j ≤ e) : x ^ e ∈ null (a ^ j) k := by
  refine Ideal.span_le.2 (Set.pair_subset (null_of_C_dvd dvd_rfl) (null_of_dvd (pow_dvd_pow_of_dvd (X_dvd_sub_C (p := x)) k))) (pow_mem_span ?_ l)
  simpa using _root_.map_dvd C d

variable (τ L) in
structure Act where
  R : (τ → Qbar) → Prop
  [ring : RingClosed R]
  acts : Acts (.N τ) R L
  int {x : τ → ℤ} : (Adm fun i => (x i : Qbar)) → R fun i => x i

namespace Act
attribute [instance] ring
variable (𝒜 : Act τ L) {A A' : L.Sub ι} {y : Blocks v × ι → L.M}

def op (v n : ℝ) (T : τ → ℤ[X] → ℤ[X]) : L.Map (Blocks v × ι) (Blocks n × ι) := (𝒜.acts.op (space v) (space n) (mat v n T)).left ι

def polys (n : ℝ) (A : L.Sub ι) : L.Sub (Blocks n × ι) := (𝒜.acts.sub (space n)).tens A

def Kills (c : τ → ℤ) : Prop := ∀ v n T, Tame T → (∀ᶠ i in τ.𝒰, ∀ k < dim v i, T i (X ^ k) ∈ null (c i) (dim n i)) →
  𝒜.acts.op (space v) (space n) (mat v n T) = 0

theorem entries (t : Tame T) : Entries 𝒜.R (mat v n T) := entries_mat fun j _ _ l => 𝒜.int (t.adm j l)

theorem kills_zero (z : ∀ i, c i = 0 := by simp) : 𝒜.Kills c := fun _ _ _ t H =>
  (𝒜.acts.op_congr _ _ (𝒜.entries t) (H.mono fun i h => by ext j k; simpa [mat, z] using dvd_coeff (h k k.2) j.2)).trans (𝒜.acts.op_zero ..)

@[gcongr] theorem polys_mono (l : A ≤ A') : 𝒜.polys n A ≤ 𝒜.polys n A' := Lin.Sub.tens_mono le_rfl l

theorem op_mem (t : Tame T) (s : 𝒜.acts.Stable A) (m : y ∈ 𝒜.polys v A) : 𝒜.op v n T y ∈ 𝒜.polys n A :=
  ⟨Lin.Sub.mem_left.2 fun _ => by simpa [op] using 𝒜.acts.op_mem _ _ (𝒜.entries t) _, 𝒜.acts.op_mem_right _ _ (𝒜.entries t) s m.2⟩

theorem op_top (t : Tame T) : 𝒜.op v n T y ∈ 𝒜.polys n ⊤ := by simpa [op, polys] using fun _ => 𝒜.acts.op_mem _ _ (𝒜.entries t) _

theorem op_id (m : y ∈ 𝒜.polys v A) : 𝒜.op v v (fun _ f => f) y = y := by
  have : mat v v (fun (_ : τ) f => f) = fun _ => 1 := by ext; simp [mat, coeff_X_pow, Matrix.one_apply, Fin.val_inj]
  ext p; simp [op, this, (𝒜.acts.mem_sub _).1 (Lin.Sub.mem_left.1 m.1 _)]

theorem op_add (s : Tame S) (t : Tame T) : 𝒜.op v n (fun i f => S i f + T i f) y = 𝒜.op v n S y + 𝒜.op v n T y := by
  have : mat v n (fun i f => S i f + T i f) = fun i => mat v n S i + mat v n T i := by ext; simp [mat]
  ext; simp [op, this, 𝒜.acts.op_add _ _ (𝒜.entries s) (𝒜.entries t)]

theorem op_sum {α : Type} (s : Finset α) {T : α → τ → ℤ[X] → ℤ[X]} (t : ∀ a, Tame (T a)) :
    ∑ a ∈ s, 𝒜.op v n (T a) y = 𝒜.op v n (fun i f => ∑ a ∈ s, T a i f) y := by
  have : mat v n (fun i f => ∑ a ∈ s, T a i f) = fun i => ∑ a ∈ s, mat v n (T a) i := by ext; simp [mat, Matrix.sum_apply]
  ext; simp [op, this, 𝒜.acts.op_sum _ _ fun a _ => 𝒜.entries (t a)]

theorem op_op (s : Tame S) (t : Tame T) : 𝒜.op n m S (𝒜.op v n T y) = 𝒜.op v m (fun i f => S i (cut (dim n i) (T i f))) y := by
  simp only [op, Lin.Map.left_apply, 𝒜.acts.op_op _ _ _ (𝒜.entries s) (𝒜.entries t)]
  congr! 4 with _ i
  ext; simp [mat, Matrix.mul_apply, s.map_cut, Finset.sum_range, mul_comm (G := Qbar)]

variable {𝒜}

theorem Kills.congr (z : 𝒜.Kills c) (s : Tame S) (t : Tame T) (H : ∀ᶠ i in τ.𝒰, ∀ k < dim v i, S i (X ^ k) - T i (X ^ k) ∈ null (c i) (dim n i)) :
    𝒜.op v n S y = 𝒜.op v n T y := by
  refine congrArg (Lin.Map.left ι · y) ?_
  rw [← sub_eq_zero, ← 𝒜.acts.op_sub _ _ (𝒜.entries s) (𝒜.entries t), ← z v n _ (s.sub t) H]
  exact congrArg _ (by ext; simp [mat])

theorem Kills.eq_zero (z : 𝒜.Kills c) (t : Tame T) (H : ∀ i f, C (c i) ∣ T i f) : 𝒜.op v n T y = 0 := by
  ext; simp [op, z v n T t (.of_forall fun i _ _ => null_of_C_dvd (H i _))]

theorem Kills.op_op (z : 𝒜.Kills c) (s : Tame S) (t : Tame T) (H : ∀ᶠ i in τ.𝒰, ∀ g, S i (X ^ dim n i * g) ∈ null (c i) (dim m i)) :
    𝒜.op n m S (𝒜.op v n T y) = 𝒜.op v m (fun i f => S i (T i f)) y := by
  refine (𝒜.op_op s t).trans (z.congr (s.comp ((Tame.cut _).comp t)) (s.comp t) (H.mono fun i h k _ => ?_))
  obtain ⟨g, e⟩ : X ^ dim n i ∣ cut (dim n i) (T i (X ^ k)) - T i (X ^ k) := by simp +contextual [X_pow_dvd_iff]
  rw [← s.map_sub, e]; exact h g

@[elab_without_expected_type] theorem Kills.mem (z : 𝒜.Kills c) (a : 𝒜.acts.Stable A) (s : Tame S) (t : Tame T) (h : 𝒜.op v n T y ∈ 𝒜.polys n A)
    (H : ∀ᶠ i in τ.𝒰, ∀ g, S i (X ^ dim n i * g) ∈ null (c i) (dim m i)) : 𝒜.op v m (fun i f => S i (T i f)) y ∈ 𝒜.polys m A :=
  z.op_op s t H (y := y) ▸ 𝒜.op_mem s a h

variable (𝒜)

theorem op_congr (s : Tame S) (t : Tame T) (H : ∀ i, ∀ k < dim v i, X ^ dim n i ∣ S i (X ^ k) - T i (X ^ k)) : 𝒜.op v n S y = 𝒜.op v n T y :=
  (𝒜.kills_zero (c := 0)).congr s t (.of_forall fun i k l => null_of_dvd (H i k l))

theorem op_op_eq (s : Tame S) (t : Tame T) (u : Tame U) (H : ∀ i, ∀ k < dim v i, (T i (X ^ k)).natDegree < dim n i ∧ S i (T i (X ^ k)) = U i (X ^ k)) :
    𝒜.op n m S (𝒜.op v n T y) = 𝒜.op v m U y :=
  (𝒜.op_op s t).trans (𝒜.op_congr (s.comp ((Tame.cut _).comp t)) u fun i k l => by simp [cut_eq (H i k l).1, (H i k l).2])

theorem op_incl (s : Tame S) (l : v ≤ n) : 𝒜.op n m S (𝒜.op v n (fun _ f => f) y) = 𝒜.op v m S y :=
  𝒜.op_op_eq s .id s fun i _ h => by simpa using h.trans_le (dim_mono l i)

theorem mul_mem (a : 𝒜.acts.Stable A) (s : Small h) (t : Tame T) (m : 𝒜.op v n T y ∈ 𝒜.polys n A) : 𝒜.op v n (fun i f => h i * T i f) y ∈ 𝒜.polys n A :=
  (𝒜.kills_zero (c := 0)).mem a (.mul s .id) t m (.of_forall fun _ _ => null_of_dvd ((dvd_mul_right ..).mul_left _))

theorem Kills.cancel {𝒜 : Act τ L} {d e : τ → ℕ} {b : ℤ} (o : b ≠ 0) (z : 𝒜.Kills (a ^ d ·)) (sd : Short d) (se : Short e) (u : ∀ e, Short e → 𝒜.R ((b : Qbar)⁻¹ ^ e ·))
    (dvd : a ∣ b - g.coeff 0) (s : 𝒜.acts.Stable A) (t : Tame T) (m : 𝒜.op v n (fun i f => g ^ e i * T i f) y ∈ 𝒜.polys n A) : 𝒜.op v n T y ∈ 𝒜.polys n A := by
  obtain ⟨h, sh, -, H⟩ := exists_small g (C b - g) se ((short_dim n).add sd)
  have sum := se.add ((short_dim n).add sd)
  replace m := 𝒜.mul_mem s sh (t.mul (.pow g se)) m
  rw [z.congr ((t.mul (.pow g se)).mul sh) (t.mul (.pow (C b) sum)) (.of_forall fun i k _ => ?_)] at m
  · refine ⟨(𝒜.op_top t).1, ?_⟩
    have i : Entries 𝒜.R fun i => _ • (1 : Matrix (Fin (dim n i)) _ Qbar) := .scalar (u _ sum)
    convert 𝒜.acts.op_mem_right (space n) (space n) i s m.2 using 0
    simp only [op, Lin.Map.left_apply, 𝒜.acts.op_op _ _ _ i (𝒜.entries (t.mul (.pow (C b) sum)))]
    refine iff_of_eq (congrArg (· ∈ A.right _) ?_)
    congr! 4 with _ i
    ext; simp [mat, ← C_pow, -eq_intCast, -map_pow, o]
  · rw [← mul_assoc, ← sub_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_sub_comm.1 (by simpa only [add_sub_cancel] using H i)) (pow_null (by simpa using dvd) le_rfl))

end Act

attribute [irreducible] Act.op Act.polys dim blocks

end RankTwoForms.Degree
