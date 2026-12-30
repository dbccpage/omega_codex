import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse Finset
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r m j q : ℕ} {v : Place k}

theorem absDet_of_mem_orderSet {a : G k n} (ha : a ∈ orderSet n v j) : absDet a = ((ResidueFieldSize v : ℝ) ^ j)⁻¹ := by
  have det {R : Type} [CommRing R] (f : Adele k →+* R) (h : ∀ i j, f (a i j) = f ((1 : G k n) i j)) : f a.1.det = 1 := by
    rw [f.map_det, show f.mapMatrix a.1 = f.mapMatrix 1 from Matrix.ext h, map_one, Matrix.det_one]
  have h0 : a.1.det.1 = 1 := det (RingHom.fst _ _) (ha.1 none (by simp))
  rw [absDet, h0, NumberField.FiniteAdeleRing.norm_def, tprod_eq_mulSingle v]
  · rw [NumberField.FinitePlace.norm_def, ha.2.2, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [ResidueFieldSize, WithZero.toAdd_unzero_eq_log]
  · intro w hw
    rw [show a.1.det.2 w = 1 from det (compAt w) (ha.1 (some w) (by simpa)), norm_one]

theorem vecMul_eq_self {a : G k r} (ha : a ∈ atPlaces r {some v}) {z : Fin r → Adele k} (hz : ∀ j, (z j).2 v = 0) :
    z ᵥ* a.1 = z := by
  conv_rhs => rw [← Matrix.vecMul_one z]
  funext j
  simp only [Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun i _ => adele_ext ?_ fun w => ?_
  · exact congrArg ((z i).1 * ·) (ha none (by simp) i j)
  rcases eq_or_ne w v with rfl | h
  · simp [hz]
  · exact congrArg ((z i).2 w * ·) (ha (some w) (by simpa) i j)

open Classical in
theorem card_gluings {a : G k r} {C : Finset (Fin r → Adele k)} (hC : IsResidues v a C) {w : Fin (m + 1) → Adele k}
    (hw : ∀ i, IsInt (w i)) {i : Fin (m + 1)} (hi : Valued.v ((w i).2 v) = 1) :
    #{c ∈ Fintype.piFinset fun _ : Fin (m + 1) => C | ∀ j, Divides v 0 ((w ᵥ* .of c ᵥ* (a⁻¹).1) j)} = #C ^ m := by
  have ne : (w i).2 v ≠ 0 := fun h => by simp [h] at hi
  let x (c : Fin m → Fin r → Adele k) (j : Fin r) : Adele k := -singleAt v ((w i).2 v)⁻¹ * ∑ l, w (i.succAbove l) * c l j
  have key (c : Fin (m + 1) → Fin r → Adele k) (j) :
      Divides v 0 ((w ᵥ* .of c ᵥ* (a⁻¹).1) j) ↔ Divides v 0 (((x (i.removeNth c) - c i) ᵥ* (a⁻¹).1) j) := by
    have : ((w ᵥ* .of c ᵥ* (a⁻¹).1) j).2 v = -(w i).2 v * (((x (i.removeNth c) - c i) ᵥ* (a⁻¹).1) j).2 v := by
      simp only [Matrix.vecMul, dotProduct, Prod.snd_sum, fin_sum_apply, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_succAbove _ i]
      simp only [x, Matrix.of_apply, Pi.sub_apply, Fin.removeNth, Prod.snd_mul, Prod.snd_add, Prod.snd_sub, Prod.snd_neg,
        fin_mul_apply, fin_add_apply, fin_sub_apply, fin_neg_apply, singleAt_self]
      field_simp
      ring
    rw [Divides, this, map_mul, Valuation.map_neg, hi, one_mul, Divides]
  have ex (c : Fin m → Fin r → Adele k) (hc : ∀ l, c l ∈ C) := hC.unique (x c) fun j => by
    have : Valued.v (∑ l, (w (i.succAbove l)).2 v * (c l j).2 v) ≤ 1 := Valuation.map_sum_le _ fun l _ => by
      rw [map_mul]; exact mul_le_one' (hw _ v) (by simpa [Divides] using (hC.mem _ (hc l) j).2.2)
    simpa [Divides, x, hi, Prod.snd_sum] using this
  rw [← Fintype.card_piFinset_const C m]
  refine card_bij (fun c _ => i.removeNth c) ?_ ?_ ?_ <;> simp only [mem_filter, Fintype.mem_piFinset, key]
  · exact fun c hc l => hc.1 _
  · intro c hc c' hc' h
    rw [← Fin.insertNth_self_removeNth i c, ← Fin.insertNth_self_removeNth i c',
      (ex (i.removeNth c) fun _ => hc.1 _).unique ⟨hc.1 i, hc.2⟩ ⟨hc'.1 i, h ▸ hc'.2⟩, h]
  · intro c hc
    obtain ⟨y, hy, -⟩ := ex c hc
    exact ⟨i.insertNth y c, ⟨by simpa [Fin.forall_iff_succAbove i, hy.1], by simpa only [Fin.removeNth_insertNth,
      Fin.insertNth_apply_same] using hy.2⟩, Fin.removeNth_insertNth ..⟩

variable [IsImaginaryQuadratic k] (e : r + (m + 1) = n) {f : G k n → ℂ} {y : ℝ} {h : G k r} {z z' : Fin r → Adele k}
  {g : G k (m + 1)} {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

def IsPrimitive (v : Place k) (g : G k (m + 1)) : Prop := ∃ i, Valued.v ((g (Fin.last m) i).2 v) = 1

theorem sharp_frame_eq (hf : Fixed (PrincipalCongruenceAdelic k n q) f) (inf : ∀ j, (z j - z' j).1 = 0) (int : ∀ j, IsInt (z j - z' j))
    (fin : ∀ j v, (z j - z' j).2 v ≠ 0 → ¬below v ∣ q ∧ IsPrimitive v g) :
    sharp e f (frame e h z g) = sharp e f (frame e h z' g) := by
  refine sharp_frame_congr e hf (fun j => sub_eq_zero.1 (inf j)) fun j v => ?_
  by_cases h0 : (z j - z' j).2 v = 0
  · exact ⟨0, by rw [h0]; simp⟩
  obtain ⟨hq, i, hi⟩ := fin j v h0
  exact ⟨i, by rw [Prod.snd_mul, fin_mul_apply, map_mul, hi, val_natCast_eq_one_iff.2 hq, mul_one]; exact int j v⟩

theorem sum_gluings (hf : IsTest p₀ ψ y f) (hv : ¬below v ∣ p₀ ^ 2) (hz : ∀ j, (z j).2 v = 0)
    (prim : ∀ z, sharp e f (frame e h z g) ≠ 0 → IsPrimitive v g) {a : G k r} {C} (hC : IsResidues v a C) :
    ∑ c ∈ Fintype.piFinset fun _ : Fin (m + 1) => C, sharp e f (frame e h (z - g (Fin.last m) ᵥ* .of c ᵥ* (a⁻¹).1) g) =
      #C ^ m * sharp e f (frame e h z g) := by
  classical
  by_cases! h0 : ∀ z, sharp e f (frame e h z g) = 0
  · simp [h0]
  obtain ⟨z₀, h0⟩ := h0
  obtain ⟨i, hi⟩ := prim _ h0
  rw [← Nat.cast_pow, ← card_gluings hC (fun i => ((isFramed_of_sharp_ne_zero e hf.support h0).lastRow i).1) hi,
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun c hc => ?_
  have hc (l j) := hC.mem _ (Fintype.mem_piFinset.1 hc l) j
  have off (j) (w) (hw : w ≠ v) : ((g (Fin.last m) ᵥ* .of c ᵥ* (a⁻¹).1) j).2 w = 0 := by
    simp only [Matrix.vecMul, dotProduct]; simp [Prod.snd_sum, fun l j => (hc l j).2.1 w hw]
  split_ifs with hd
  · refine (sharp_frame_eq e hf.level ?_ ?_ ?_).symm <;> simp only [Pi.sub_apply, sub_sub_cancel]
    · simp only [Matrix.vecMul, dotProduct]; simp [Prod.fst_sum, fun l j => (hc l j).1]
    · intro j w
      rcases eq_or_ne w v with rfl | hw
      · exact hd j
      · rw [off j w hw]; simp
    · intro j w hw
      obtain rfl : w = v := not_imp_comm.1 (off j w) hw
      exact ⟨hv, i, hi⟩
  · by_contra ne
    refine hd fun j => ?_
    have := ((isFramed_of_sharp_ne_zero e hf.support ne).row j).1 v
    rwa [Pi.sub_apply, Prod.snd_sub, fin_sub_apply, hz, zero_sub, Valuation.map_neg] at this

theorem sharp_act (hf : IsCompactWhittaker ψ f) (B : Poly k) : sharp e (act B f) = act B (sharp e f) := by
  obtain ⟨S, c, h, -⟩ := act_eq_sum n B
  have : act B f = ∑ a ∈ S, c a • right a⁻¹ f := by ext g; simp [h, right]
  rw [this, sharp_sum e S fun a _ => (hf.right _).smul _]
  ext g
  simp [h, sharp_smul, sharp_right]

theorem heckeT_sharp (hr : 1 ≤ r) (hf : IsTest p₀ ψ y f) (hv : ¬below v ∣ p₀ ^ 2) (hz : ∀ j, (z j).2 v = 0)
    (prim : ∀ h z g', absDet g ≤ absDet g' → sharp e f (frame e h z g') ≠ 0 → IsPrimitive v g') (j : ℕ) :
    heckeT v j (sharp e f) (frame e h z g) * (absDet g ^ (-(r / 2) : ℝ) : ℝ) = ∑ i ∈ range (j + 1),
      ((√(ResidueFieldSize v) ^ m / √(ResidueFieldSize v) : ℝ) : ℂ) ^ i * heckeT v i (fun h => heckeT v (j - i) (reduced e f z h) g) h := by
  choose R₁ h₁ e₁ using exists_isReps r v
  choose R₂ h₂ e₂ using exists_isReps (m + 1) v
  have (a : G k r) : ∃ C, ∀ i, a ∈ orderSet r v i → IsResidues v a C ∧ #C = ResidueFieldSize v ^ i := by
    by_cases! ha : ∃ i, a ∈ orderSet r v i
    · obtain ⟨i, hi⟩ := ha
      refine (exists_isResidues hi).imp fun C hC i' hi' => ?_
      obtain rfl : i = i' := by simpa using hi.2.2.symm.trans hi'.2.2
      exact hC
    · exact ⟨∅, fun i hi => (ha i hi).elim⟩
  choose C hC using this
  have fix : Fixed (congruence n {v} 0) f := fun a ha => hf.level a (Cong_le_principalCongruenceAdelic (S := {v}) (by simpa) ha)
  rw [heckeT_block e h₁ h₂ (fun i a ha => (hC a i ((h₁ i).mem a ha)).1) (fixed_sharp e fix), mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [e₁, mul_sum, sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun a₁ ha₁ => ?_
  rw [e₂, mul_sum, sum_mul, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a₂ ha₂ => ?_
  replace ha₁ := (h₁ _).mem _ ha₁
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [Nat.add_sub_cancel_left] at ha₂ ⊢
  have hd : absDet (g * a₂⁻¹) = absDet g * (ResidueFieldSize v : ℝ) ^ l := by
    rw [absDet_mul, absDet_inv, absDet_of_mem_orderSet ((h₂ _).mem _ ha₂), inv_inv]
  have (c : Fin (m + 1) → Fin r → Adele k) : sharp e f (frame e h z g * (block e a₁ (.of c) a₂)⁻¹) =
      sharp e f (frame e (h * a₁⁻¹) (z - (g * a₂⁻¹) (Fin.last m) ᵥ* .of c ᵥ* (a₁⁻¹).1) (g * a₂⁻¹)) := by
    rw [frame, block_inv, block_mul, sharp_block, Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 2
    change (Fin.snoc 0 z : Fin (m + 1) → Fin r → Adele k) (Fin.last m) ᵥ* (a₁⁻¹).1 - _ = _
    rw [Fin.snoc_last, vecMul_eq_self ((SubgroupAtPlaces k r {some v}).inv_mem ha₁.1) hz]
    rfl
  simp only [this]
  have one : (1 : ℝ) ≤ ResidueFieldSize v := by exact_mod_cast one_le_two.trans (two_le_placeNorm₃ v)
  rw [sum_gluings e hf hv hz (fun z => prim _ z _ (hd ▸ le_mul_of_one_le_right (absDet_pos g).le (one_le_pow₀ one)))
    (hC _ _ ha₁).1, (hC _ _ ha₁).2, reduced, hd, Real.mul_rpow (absDet_pos g).le (by positivity),
    Real.rpow_neg (x := _ ^ l) (by positivity), ← Real.rpow_pow_comm (by positivity),
    Real.rpow_div_two_eq_sqrt _ (placeNorm_pos₈ v).le, Real.rpow_natCast]
  have sq : (ResidueFieldSize v : ℂ) = ((√(ResidueFieldSize v) : ℝ) : ℂ) ^ 2 := by norm_cast; simp
  have ne : ((√(ResidueFieldSize v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (placeNorm_pos₈ v)).ne'
  generalize sharp e f _ = W
  generalize absDet g ^ (-(r / 2) : ℝ) = A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show n - 1 = r + 1 + m by omega, Nat.add_sub_cancel]
  push_cast
  rw [sq, div_pow]
  field_simp
  ring

end AutomorphicGLn.Family.Orthogonal
