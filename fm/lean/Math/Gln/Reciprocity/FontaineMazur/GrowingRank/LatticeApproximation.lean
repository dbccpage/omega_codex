import Gln.Reciprocity.FontaineMazur.GrowingRank.Colength
import Gln.Reciprocity.FontaineMazur.GrowingRank.BoundedHeight

noncomputable section

open Filter Topology NumberField IsDedekindDomain Matrix Submodule
open Fintype (card)

namespace FontaineMazurTheory.Format

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {𝔭 : HeightOneSpectrum (𝓞 F)}

variable (𝔭) in
theorem exists_small_residues : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (x : 𝓞 F),
    ∃ y : 𝓞 F, y - x ∈ 𝔭.asIdeal ^ n ∧ house (y : F) ≤ C * 𝔭.residueChar ^ n := by
  let b := RingOfIntegers.basis F
  refine ⟨∑ i, house (b i : F), Finset.sum_nonneg fun _ _ => house_nonneg _, fun n x =>
    ⟨∑ i, (b.repr x i % 𝔭.residueChar ^ n : ℤ) * b i, ?_, ?_⟩⟩
  · nth_rw 2 [← b.sum_repr x]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => Ideal.mem_of_dvd _ ⟨-((b.repr x i / 𝔭.residueChar ^ n : ℤ) * b i), ?_⟩
      (Ideal.pow_mem_pow (𝔭.natCast_mem_iff.2 dvd_rfl) n)
    rw [Int.emod_def, zsmul_eq_mul]; push_cast; ring
  have pos : (0 : ℤ) < 𝔭.residueChar ^ n := by have := 𝔭.residueChar_prime.pos; positivity
  simp only [map_sum, _root_.map_mul, map_intCast, Finset.sum_mul]
  refine (house_sum_le_sum_house ..).trans (Finset.sum_le_sum fun i _ => (house_mul_le ..).trans ?_)
  rw [house_intCast, mul_comm, abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
  exact mul_le_mul_of_nonneg_left (by simpa using (Int.cast_le (R := ℝ)).2 (Int.emod_lt_of_pos (b.repr x i) pos).le) (house_nonneg _)

theorem conditions_congr [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)} {e : ι → ℕ} {n : ℕ} (le : ∀ i, e i ≤ n)
    (near : ∀ i j, t' i j - t i j ∈ 𝔭.asIdeal ^ (n + 1)) (unit : t.det ∉ 𝔭.asIdeal) :
    t'.det ∉ 𝔭.asIdeal ∧ conditions 𝔭 t' e = conditions 𝔭 t e := by
  have eq {I : Ideal (𝓞 F)} (le : 𝔭.asIdeal ^ (n + 1) ≤ I) : t'.map (Ideal.Quotient.mk I) = t.map (Ideal.Quotient.mk I) :=
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (le (near i j))
  refine ⟨?_, Submodule.ext fun x => ?_⟩
  · simpa only [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, RingHom.mapMatrix_apply,
      eq (Ideal.pow_le_self n.succ_ne_zero)] using unit
  · simp only [mem_conditions, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_mulVec,
      eq (Ideal.pow_le_pow_right ((le _).trans n.le_succ))]

def zerosOf (t : Matrix ι ι (𝓞 F)) (s : ι → Prop) [DecidablePred s] : Submodule F (ι → F) :=
  LinearMap.ker (mapAlgebraMap F (.of fun j i => if s j then t j i else 0)).mulVecLin

variable {t : Matrix ι ι (𝓞 F)} {s : ι → Prop} [DecidablePred s] {x : ι → 𝓞 F}

omit [NumberField F] in
theorem mem_points_zerosOf : x ∈ points (zerosOf t s) ↔ ∀ j, s j → (t *ᵥ x) j = 0 := by
  refine funext_iff.trans (forall_congr' fun j => (RingHom.map_mulVec (algebraMap (𝓞 F) F) _ x j).symm.congr_left.trans ?_)
  rw [Pi.zero_apply, FaithfulSMul.algebraMap_eq_zero_iff]
  by_cases h : s j <;> simp [h, mulVec]

theorem mem_reduce_zerosOf [DecidableEq ι] (unit : t.det ∉ 𝔭.asIdeal) {n : ℕ} :
    x ∈ reduce 𝔭 n (zerosOf t s) ↔ ∀ j, s j → (t *ᵥ x) j ∈ 𝔭.asIdeal ^ n := by
  constructor
  · intro h j hj
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 h
    rw [mulVec_add, Pi.add_apply, mem_points_zerosOf.1 hy j hj, zero_add]
    exact mem_conditions.1 (above_conditions (fun _ => le_rfl) hz) j
  refine fun h => above_reduce.mem_of_smul_mem unit (mem_sup.2
    ⟨_, ?_, t.cramer fun j => if s j then (t *ᵥ x) j else 0, ?_, sub_add_cancel ..⟩)
  · exact mem_points_zerosOf.2 fun j hj => by simp [mulVec_sub, mulVec_smul, hj]
  · exact smul_top_le_comap_smul_top _ t.cramer (mem_smul_top.2 fun j => by split_ifs with c; exacts [h j c, zero_mem _])

variable {α β : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] {L L' : ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)}

variable (α) in
class Narrow : Prop where
  le : ∃ C : ℝ, ∀ᶠ h in atTop, card (α h) ≤ Real.exp (C * h)

theorem Narrow.of_le (C : ℝ) (le : ∀ᶠ h in atTop, card (α h) ≤ C * h + 1) : Narrow α :=
  ⟨C, le.mono fun _ h => h.trans (Real.add_one_le_exp _)⟩

instance : Narrow fun _ => ι := .of_le 1 ((eventually_ge_atTop (card ι : ℝ)).mono fun _ _ => by linarith)

instance (n : ℝ) : Narrow fun h => Fin (⌊n * h⌋₊ + 1) := .of_le |n| <| (eventually_ge_atTop 0).mono fun h _ => by
  grw [← Nat.floor_le (a := |n| * h) (by positivity), ← le_abs_self]
  simp

instance [a : Narrow α] [b : Narrow β] : Narrow fun h => α h × β h := by
  obtain ⟨C, a⟩ := a
  obtain ⟨D, b⟩ := b
  exact ⟨C + D, (a.and b).mono fun h ⟨a, b⟩ => by rw [Fintype.card_prod, Nat.cast_mul, add_mul, Real.exp_add]; gcongr⟩

variable (𝔭 L) in
def Bounded : Prop := ∃ d : ℝ, ∀ᶠ h in atTop, Above 𝔭 ⌊d * h⌋₊ (L h)

section
omit [NumberField F] [∀ h, Fintype (α h)]

theorem Bounded.eventually (hL : Bounded 𝔭 L) : ∀ᶠ d : ℝ in atTop, ∀ᶠ h in atTop, Above 𝔭 ⌊d * h⌋₊ (L h) :=
  eventually_atTop.2 <| hL.imp fun _ hL _ le => (hL.and (eventually_ge_atTop 0)).mono fun _ ⟨h, _⟩ => h.mono (by gcongr)

theorem Bounded.mono (hL : Bounded 𝔭 L) (le : ∀ᶠ h in atTop, L h ≤ L' h) : Bounded 𝔭 L' :=
  hL.imp fun _ hL => (hL.and le).mono fun _ h => h.1.trans h.2

theorem Bounded.inf (hL : Bounded 𝔭 L) (hL' : Bounded 𝔭 L') : Bounded 𝔭 (L ⊓ L') :=
  (hL.eventually.and hL'.eventually).exists.imp fun _ h => (h.1.and h.2).mono fun _ h => le_inf h.1 h.2

theorem Bounded.sup (hL : Bounded 𝔭 L) (L') : Bounded 𝔭 (L ⊔ L') := hL.mono (.of_forall fun _ => le_sup_left)

theorem Bounded.of_tendsto {n : ℝ → ℕ} {d : ℝ} (lim : Tendsto (fun h => n h / h) atTop (𝓝 d))
    (above : ∀ᶠ h in atTop, Above 𝔭 (n h) (L h)) : Bounded 𝔭 L := ⟨d + 1, by
  filter_upwards [above, lim.eventually_le_const (lt_add_one d), eventually_gt_atTop 0] with h above le pos
  exact above.mono (Nat.le_floor ((div_le_iff₀ pos).1 le))⟩

theorem Bounded.smul {n : ℝ → ℕ} {d : ℝ} (hL : Bounded 𝔭 L) (lim : Tendsto (fun h => n h / h) atTop (𝓝 d)) :
    Bounded 𝔭 fun h => 𝔭.asIdeal ^ n h • L h := by
  obtain ⟨b, hL, pos⟩ := (hL.eventually.and (eventually_ge_atTop 0)).exists
  exact .of_tendsto (n := fun h => n h + ⌊b * h⌋₊) ((lim.add (tendsto_nat_floor_mul_div_atTop pos)).congr (by simp [add_div]))
    (hL.mono fun _ h => by rw [Above, pow_add, mul_smul]; exact smul_mono_right _ h)

end

theorem bounded_reduce (d : ℝ) (U : ∀ h, Submodule F (α h → F)) : Bounded 𝔭 fun h => reduce 𝔭 ⌊d * h⌋₊ (U h) :=
  ⟨d, .of_forall fun _ => above_reduce⟩

theorem Bounded.exists_flag [narrow : Narrow α] (hL : Bounded 𝔭 L) {ε : ℝ} (pos : 0 < ε) :
    ∃ (m : ℕ) (U : Fin (m + 1) → ∀ h, Submodule F (α h → F)), (∀ j, Moderate (U j)) ∧ ∀ᶠ h in atTop,
      L h ≤ ⨅ j, reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h) ∧
      colength (L h) ≤ colength (⨅ j, reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h)) + ⌈ε * h⌉₊ * card (α h) := by
  classical
  obtain ⟨d, hL, d0⟩ := (hL.eventually.and (eventually_ge_atTop 0)).exists
  obtain ⟨C, C0, small⟩ := exists_small_residues 𝔭
  obtain ⟨A, hA⟩ := narrow
  have ex (h) (above : Above 𝔭 ⌊d * h⌋₊ (L h)) : ∃ (t : Matrix _ _ (𝓞 F)) (e : α h → ℕ),
      (∀ i j, house (t i j : F) ≤ C * 𝔭.residueChar ^ (⌊d * h⌋₊ + 1)) ∧ (∀ i, e i ≤ ⌊d * h⌋₊) ∧
      t.det ∉ 𝔭.asIdeal ∧ conditions 𝔭 t e = L h := by
    obtain ⟨t, e, unit, le, eq⟩ := above.exists_conditions
    choose t' near size using fun i j => small (⌊d * h⌋₊ + 1) (t i j)
    exact ⟨.of t', e, size, le, eq ▸ conditions_congr le near unit⟩
  choose! t e size le unit eq using ex
  refine ⟨⌊d / ε⌋₊, fun j h => zerosOf (t h) (⌊j.1 * ε * h⌋₊ ≤ e h ·), fun j =>
    ⟨_, (heightLE_ker_range (c := |A| + d * 𝔭.residueChar) (C * 𝔭.residueChar) (by positivity) ?_).1⟩, ?_⟩
  · filter_upwards [hL, hA, eventually_ge_atTop 0] with h above hA h0 i
    have pow : (𝔭.residueChar : ℝ) ^ ⌊d * h⌋₊ ≤ Real.exp (d * h * 𝔭.residueChar) := calc
      _ ≤ Real.exp 𝔭.residueChar ^ ⌊d * h⌋₊ := by gcongr; linarith [Real.add_one_le_exp 𝔭.residueChar]
      _ ≤ _ := by grw [← Real.exp_nat_mul, Nat.floor_le (by positivity)]
    calc _ ≤ ∑ _ : α h, C * 𝔭.residueChar ^ (⌊d * h⌋₊ + 1) := Finset.sum_le_sum fun k _ => by
          rw [of_apply]
          split_ifs
          exacts [size h above .., le_of_eq_of_le (b := 0) (by simp [house]) (by positivity)]
      _ ≤ _ := by
          grw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA, pow_succ, pow, ← le_abs_self, add_mul, Real.exp_add]
          exact le_of_eq (by ring_nf)
  filter_upwards [hL, eventually_gt_atTop 0] with h above h0
  refine (and_iff_left_of_imp fun inside => ?_).2 (le_iInf fun j x hx => (mem_reduce_zerosOf (unit h above)).2 fun i hi =>
    Ideal.pow_le_pow_right hi (mem_conditions.1 ((eq h above).ge hx) i))
  grw [← Above.colength_anti (L' := conditions 𝔭 (t h) (e h · - ⌈ε * h⌉₊)) (above.trans inside) fun x hx => ?_]
  · rw [← eq h above, colength_conditions (unit h above), colength_conditions (unit h above)]
    exact (Finset.sum_le_sum fun i _ => le_tsub_add (a := ⌈ε * h⌉₊)).trans (by simp [Finset.sum_add_distrib, mul_comm])
  refine mem_conditions.2 fun i => ?_
  have j0 : ⌊e h i / (ε * h)⌋₊ < ⌊d / ε⌋₊ + 1 := Nat.lt_succ_of_le <| Nat.floor_mono <| by
    grw [le h above, Nat.floor_le (by positivity), mul_div_mul_right _ _ h0.ne']
  have j1 := (le_div_iff₀ (mul_pos pos h0)).1 (Nat.floor_le (a := e h i / (ε * h)) (by positivity))
  have j2 := (div_lt_iff₀ (mul_pos pos h0)).1 (Nat.lt_floor_add_one (e h i / (ε * h)))
  refine Ideal.pow_le_pow_right ?_ ((mem_reduce_zerosOf (unit h above)).1 ((mem_iInf _).1 hx ⟨_, j0⟩) i
    (Nat.floor_le_of_le (by dsimp only; linarith)))
  rw [tsub_le_iff_right, ← Nat.floor_add_natCast (by positivity)]
  exact Nat.le_floor (by dsimp only; linarith [Nat.le_ceil (ε * h)])

end FontaineMazurTheory.Format
