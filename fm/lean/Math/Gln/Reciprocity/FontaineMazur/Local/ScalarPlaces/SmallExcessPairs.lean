import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Rays
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLengthAdditivity
import Gln.Reciprocity.FontaineMazur.Local.Kernel.PairLattices

noncomputable section

open MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Local.NewPlaces.Divisible

open IndexRelabelling Move Kernel

variable {Λ : DepthSpace} {G : Ground Λ} {I : Ideals G} {a b Y Z : I.Lat} {A B A' B' : G.Sub} {m e e' : ℝ}

local notation "𝐥" => Tensor.left (Ground.tensor G)
local notation "𝐫" => Tensor.right (Ground.tensor G)

theorem isLoss (Y : I.Lat) : IsLoss (I.loss Y) := ⟨I.loss_bot Y, fun h k le => I.loss_mono h k le Y, fun h k => I.liouville h k Y⟩

theorem loss_even (h : A.FinDeg) (Y : I.Lat) : I.loss (I.rename even Y) (𝐥 A) = I.loss Y A := by rw [G.left_eq, I.loss_rename h]

theorem loss_apart (h : A.FinDeg) (Y : I.Lat) : I.loss (I.rename even Y) (𝐫 A) = -(val A * val Y) := by
  rw [← I.mul_top, I.loss_mul_right h, I.top_loss h, zero_sub]

def beside (Z : I.Lat) (B : G.Sub) : I.Lat := I.add (𝐫 B) (I.rename even Z)

def remainder (Z : I.Lat) (A B : G.Sub) : ℝ := I.loss (beside Z B) (𝐫 A)

section

variable (hA : A.FinDeg) (hB : B.FinDeg)
include hB

theorem val_beside (Z : I.Lat) : val (beside Z B) = (1 - val B) * val Z := by
  rw [beside, I.val_add (by finite_degree), loss_apart hB, I.val_rename]; ring

theorem beside_mono (le : Y ≤ Z) : beside Y B ≤ beside Z B :=
  I.add_mono (by finite_degree) (by finite_degree) le_rfl (OrderHomClass.mono _ le)

theorem beside_inf (Y Z : I.Lat) : beside (Y ⊓ Z) B = beside Y B ⊓ beside Z B := by
  have sup : beside Y B ⊔ beside Z B = beside (Y ⊔ Z) B := eq_of_forall_ge_iff fun X => by
    simp only [beside, map_sup, sup_le_iff, I.add_le_iff (G.tensor.finDeg_right hB)]; tauto
  refine eq_of_le_of_val_le (le_inf (beside_mono hB inf_le_left) (beside_mono hB inf_le_right)) ?_
  have := val_sup_add_val_inf (beside Y B) (beside Z B)
  simp only [sup, val_beside hB] at this ⊢
  linear_combination this - (1 - val B) * val_sup_add_val_inf Y Z

include hA

theorem remainder_sup (Z : I.Lat) : remainder Z (A ⊔ B) B = -(relVal A B * val Z) := by
  rw [remainder, beside, I.loss_add_of_le (by finite_degree) (by finite_degree) (G.tensor.right_mono le_sup_right),
    loss_apart hB, loss_apart (hA.sup hB), relVal_eq_val_sup_sub]; ring

theorem le_remainder (Z : I.Lat) : -(relVal A B * val Z) ≤ remainder Z A B + missing A B := by
  have := (isLoss (beside Z B)).sup_le (𝐫 A) (𝐫 B)
  have gap : missing (𝐫 A) (𝐫 B) = missing A B := by rw [G.right_eq, missing_sub _ hA hB]
  rwa [← map_sup, ← remainder, remainder_sup hA hB, gap, beside, I.loss_add_self (by finite_degree), add_zero] at this

theorem remainder_inf_le (Y Z : I.Lat) : remainder (Y ⊓ Z) A B ≤ remainder Y A B + remainder Z A B := by
  have h := G.tensor.finDeg_right hA
  simp only [remainder, beside_inf hB]
  linarith [I.loss_submodular h (beside Y B) (beside Z B), I.loss_nonneg h (beside Y B ⊔ beside Z B)]

theorem remainder_le_add (Y Z : I.Lat) : remainder Z A B ≤ remainder Y A B + relVal Y Z * relVal A B := by
  have h := G.tensor.finDeg_right hA
  have h₁ := I.loss_anti h (beside_mono hB (inf_le_right : Y ⊓ Z ≤ Z))
  have h₂ := I.loss_sub_loss_mono h (G.tensor.finDeg_right (hA.sup hB)) (G.tensor.right_mono le_sup_left)
    (beside_mono hB (inf_le_left : Y ⊓ Z ≤ Y))
  simp only [← remainder.eq_1, remainder_sup hA hB] at h₁ h₂
  rw [relVal]; linarith

theorem remainder_rename (f) (Z : I.Lat) : remainder (I.rename f Z) A B = remainder Z A B := by
  have fix (S : G.Sub) : (G.rename (both f (.refl ℕ))).sub (𝐫 S) = 𝐫 S := by rw [G.right_eq, G.rename_rename_sub, odd_trans_both]; rfl
  have := I.loss_rename (G.tensor.finDeg_right hA) (both f (.refl ℕ)) (beside Z B)
  rwa [beside, I.rename_add (by finite_degree), fix, fix, I.rename_rename, even_trans_both, ← I.rename_rename] at this

theorem loss_add_rename (ha : OnNoFactor a) (f) : I.loss (I.add ((G.rename f).sub B) a) ((G.rename f).sub A) = I.loss (I.add B a) A := by
  rw [← I.loss_rename hA f, I.rename_add hB, ha]

theorem remainder_eq (ha : OnNoFactor a) : remainder a A B = I.loss (I.add B a) A := by
  rw [remainder, beside, ha, G.right_eq, loss_add_rename hA hB ha]

theorem remainder_mul_le (hA' : A'.FinDeg) (le : A' ≤ A) (ha : OnNoFactor a) (hb : OnNoFactor b) :
    remainder (I.mul b a) A' B ≤ remainder b A B + remainder a A' (A ⊓ B) := by
  have hC := hA.inf hB
  have l {S : G.Sub} (h : S.FinDeg) := G.tensor.finDeg_left h
  rw [remainder_eq hA' hB (hb.mul ha), remainder_eq hA hB hb, remainder_eq hA' hC ha, ← loss_add_rename hA' hB (hb.mul ha) even,
    ← loss_add_rename hA' hC ha even, ← G.left_eq]
  have eq : I.add (𝐥 B) (I.mul b a) = I.add (𝐥 B) (I.mul (I.add B b) a) := by
    refine eq_of_le_of_val_le (I.add_mono (l hB) (l hB) le_rfl (I.mul_mono (I.le_add hB b) le_rfl)) ?_
    simp only [I.val_add (l hB), I.val_mul, I.loss_mul_left hB, I.val_add hB, I.loss_add_self hB]; linarith
  have below : I.mul (I.add B b) a ≤ a := (I.mul_mono le_top le_rfl).trans_eq ((I.top_mul _).trans (ha _))
  have h₁ := I.loss_anti (l hA') (I.add_mono (l hC) (l hB) (G.tensor.left_mono inf_le_right) (le_refl (I.mul (I.add B b) a)))
  have h₂ := I.loss_sub_loss_mono (l hA') (l hA) (G.tensor.left_mono le) (I.add_mono (l hC) (l hC) le_rfl below)
  simp only [I.loss_add_of_le (l hC) (l hA) (G.tensor.left_mono inf_le_left), I.loss_mul_left hA, I.loss_mul_left hC,
    ha.loss_eq (l hA), ha.loss_eq (l hC), G.tensor.val_left, G.dim_eq] at h₂
  rw [eq]; linarith [I.loss_nonneg hC (I.add B b)]

theorem remainder_le_excess (hA' : A'.FinDeg) (hB' : B'.FinDeg) (span : A' ⊔ B' = ⊤) (zA : I.loss Y A' = 0) (zB : I.loss Y B' = 0) :
    remainder Y A B ≤ excess A' B' A B := by
  have f := isLoss (beside Y B)
  have hN := finDeg_common hA' hB' hA hB
  have small {S : G.Sub} (h : S.FinDeg) : I.loss (beside Y B) (𝐥 S) ≤ I.loss Y S :=
    (I.loss_anti (by finite_degree) (I.le_add (by finite_degree) _)).trans (loss_even h Y).le
  have h₁ : remainder Y A B ≤ I.loss (beside Y B) (common A' B' A B ⊔ 𝐥 B') := f.mono <| by
    rw [common_sup, span, map_top, top_inf_eq]; exact le_sup_of_le_left le_sup_right
  have h₂ := f.mono (S := common A' B' A B) (T := 𝐥 A' ⊔ 𝐫 B) inf_le_left
  rw [f.sup_eq (I.loss_add_self (by finite_degree) _) (missing_left_right G.tensor hA' hB)] at h₂
  have h₃ := missing_add_contact_le hN (G.tensor.finDeg_left hB') (le_refl (0 : Λ))
  rw [contact_zero] at h₃
  rw [excess, gap]; linarith [f.sup_le (common A' B' A B) (𝐥 B'), small hA', small hB']

end

structure Misses (l : Filter (G.Sub × G.Sub)) (m : ℝ) : Prop where
  finDeg : ∀ᶠ p in l, p.1.FinDeg ∧ p.2.FinDeg
  le : ∀ ε > 0, ∃ᶠ p in l, 0 < relVal p.1 p.2 ∧ missing p.1 p.2 ≤ (m + ε) * relVal p.1 p.2

def Divides (Z : I.Lat) (l : Filter (G.Sub × G.Sub)) (e : ℝ) : Prop := ∀ᶠ p in l, remainder Z p.1 p.2 ≤ e * relVal p.1 p.2

variable {l : Filter (G.Sub × G.Sub)}

theorem Divides.weaken (h : Divides Z l e) (le : e ≤ e') : Divides Z l e' :=
  Eventually.mono h fun _ h => h.trans (mul_le_mul_of_nonneg_right le (relVal_nonneg ..))

structure IsLimit (l : Filter (G.Sub × G.Sub)) (m : ℝ) (a : I.Lat) : Prop where
  val_eq : val a = -m
  divides : ∀ ε > 0, Divides a l ε

theorem IsLimit.mono {l'} (h : IsLimit l m a) (le : l' ≤ l) : IsLimit l' m a := ⟨h.1, fun ε pos => le (h.2 ε pos)⟩

namespace Misses

variable (h : Misses l m)
include h

theorem top : Divides (⊤ : I.Lat) l 0 := h.1.mono fun p f =>
  (I.loss_anti (G.tensor.finDeg_right f.1) (I.le_add (G.tensor.finDeg_right f.2) _)).trans (by simp [I.top_loss (G.tensor.finDeg_right f.1)])

theorem inf (hY : Divides Y l e) (hZ : Divides Z l e') : Divides (Y ⊓ Z) l (e + e') := by
  filter_upwards [h.1, hY, hZ] with p f hY hZ
  linarith [remainder_inf_le f.1 f.2 Y Z]

theorem rename (hZ : Divides Z l e) (f) : Divides (I.rename f Z) l e := by
  filter_upwards [h.1, hZ] with p fin hZ
  rwa [remainder_rename fin.1 fin.2]

theorem move (hY : Divides Y l e) (Z : I.Lat) : Divides Z l (e + relVal Y Z) := by
  filter_upwards [h.1, hY] with p f hY
  linarith [remainder_le_add f.1 f.2 Y Z]

theorem neg_val_le (hZ : Divides Z l e) : -val Z ≤ m + e := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨p, ⟨pos, le⟩, f, hZ⟩ := ((h.2 ε pos).and_eventually (h.1.and hZ)).exists
  exact le_of_mul_le_mul_right (by linarith [le_remainder f.1 f.2 Z]) pos

theorem dist_le (hY : Divides Y l e) (hZ : Divides Z l e') : dist Y Z ≤ (val Y + m + 2 * e) + (val Z + m + 2 * e') := by
  rw [dist_eq_val_add_sub]; linarith [h.neg_val_le (h.inf hY hZ)]

theorem unique (ha : IsLimit l m a) (hb : IsLimit l m b) : a = b := eq_of_forall_dist_le fun ε pos => by
  linarith [h.dist_le (ha.2 (ε / 4) (by positivity)) (hb.2 (ε / 4) (by positivity)), ha.1, hb.1]

theorem onNoFactor (ha : IsLimit l m a) : OnNoFactor a := fun f =>
  h.unique ⟨(I.val_rename ..).trans ha.1, fun ε pos => h.rename (ha.2 ε pos) f⟩ ha

variable (I) (near : ∀ ε > 0, ∃ A B : G.Sub, A.FinDeg ∧ B.FinDeg ∧ A ⊔ B = ⊤ ∧ 0 < relVal A B ∧
  (m - ε) * relVal A B ≤ missing A B ∧ ∀ᶠ p in l, excess A B p.1 p.2 ≤ ε * relVal A B * relVal p.1 p.2)
include near

theorem exists_long {t : ℝ} (pos : 0 < t) (one : t ≤ 1) : ∃ Z : I.Lat, Divides Z l (t * -val Z) ∧ val Z + m ≤ 2 * t := by
  obtain ⟨A, B, hA, hB, span, dim, long, exc⟩ := near (t * t) (by positivity)
  obtain ⟨Y, zA, zB, vY⟩ := I.exists_span hA hB span
  have hY : Divides Y l (t * t * relVal A B) := by
    filter_upwards [h.1, exc] with p f le using (remainder_le_excess f.1 f.2 hA hB span zA zB).trans le
  by_contra! short
  have all (n : ℕ) : ∃ Z : I.Lat, Divides Z l (t * -val Z) ∧ val Z ≤ -(n * (t * relVal A B)) := by
    induction n with
    | zero => exact ⟨⊤, by simpa using h.top, by simp⟩
    | succ n ih =>
      obtain ⟨Z, hZ, le⟩ := ih
      have f := G.tensor.finDeg_right hB
      have sup : beside Z B ≤ I.rename even Z ⊔ I.rename odd Y := (I.add_le_iff f).2 ⟨le_sup_left,
        ((I.loss_anti f le_sup_right).trans (by rw [G.right_eq, I.loss_rename hB, zB])).antisymm (I.loss_nonneg f _)⟩
      have gain : val (I.rename even Z ⊓ I.rename odd Y) ≤ val Z - t * relVal A B := by
        have h₁ := val_sup_add_val_inf (I.rename even Z) (I.rename odd Y)
        have h₂ := val_mono sup
        rw [I.val_rename, I.val_rename] at h₁
        rw [val_beside hB, show 1 - val B = relVal A B by simp [relVal_eq_val_sup_sub, span]] at h₂
        nlinarith [mul_le_mul_of_nonneg_right (show t ≤ val Z + m - t * t by nlinarith [short Z hZ]) dim.le]
      exact ⟨_, (h.inf (h.rename hZ even) (h.rename hY odd)).weaken (by nlinarith), by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (m / (t * relVal A B))
  obtain ⟨Z, hZ, le⟩ := all n
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [short Z hZ]

theorem exists_isLimit [CompleteSpace I.Lat] : ∃ a : I.Lat, IsLimit l m a := by
  have m0 : 0 ≤ m := by simpa using h.neg_val_le (h.top (I := I))
  have step {ε : ℝ} (pos : 0 < ε) (one : ε ≤ 1) : ∃ Z : I.Lat, Divides Z l ε ∧ val Z + m ≤ ε := by
    obtain ⟨t, t0, rfl⟩ : ∃ t > 0, ε = t * (2 * m + 2) := ⟨ε / (2 * m + 2), by positivity, by field_simp⟩
    have half : t ≤ 1 / 2 := by nlinarith
    obtain ⟨Z, hZ, le⟩ := h.exists_long I near t0 (by linarith)
    exact ⟨Z, hZ.weaken (mul_le_mul_of_nonneg_left (by nlinarith [h.neg_val_le hZ, I.val_nonpos Z]) t0.le), by nlinarith⟩
  choose Z hZ le using fun n : ℕ => step (ε := (1 / 2) ^ n) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have zero := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨a, lim⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := Z) (1 / 2) (9 / 2) (by norm_num) fun n => by
    linarith [h.dist_le (hZ n) (hZ (n + 1)), le n, le (n + 1), pow_succ (1 / 2 : ℝ) n]
  have divides (ε) (pos : ε > 0) : Divides a l ε := by
    obtain ⟨n, hn⟩ := ((zero.add (lim.relVal (tendsto_const_nhds (x := a)))).eventually_le_const (u := ε) (by simpa [relVal])).exists
    exact (h.move (hZ n) a).weaken hn
  refine ⟨a, le_antisymm ?_ (le_of_forall_pos_le_add fun ε pos => by linarith [h.neg_val_le (divides ε pos)]), divides⟩
  linarith [le_of_tendsto_of_tendsto' (((continuous_val.tendsto a).comp lim).add_const m) zero le]

end Misses

end FontaineMazurTheory.Local.NewPlaces.Divisible
