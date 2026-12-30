import Gln.GaussianModel.SteinbergForms.Legs.Heights.ReductionsAtInfinity
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Place

noncomputable section
namespace SteinbergForms.Legs.Ordinary
open Abelian Heights NumberField Matrix IsDedekindDomain
open scoped NNReal

variable {I R : Type} [Fintype I] [Fintype R]

section
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E] (v : Valuation k ℝ≥0)

theorem exists_extension (f : (I → k) →ₗ[k] k) {c} (U : Submodule k (I → k)) (h : ∀ z ∈ U, (∀ i, v (z i) ≤ 1) → v (f z) ≤ c) :
    ∃ y : I → k, (∀ i, v (y i) ≤ c) ∧ ∀ z ∈ U, f z = y ⬝ᵥ z := by
  classical
  induction U using WellFoundedLT.induction with | _ U ih
  obtain rfl | n := eq_or_ne U ⊥
  · exact ⟨0, by simp⟩
  obtain ⟨u, m, j, one, le⟩ : ∃ u ∈ U, ∃ j, u j = 1 ∧ ∀ i, v (u i) ≤ 1 := by
    obtain ⟨u, m, z⟩ := U.ne_bot_iff.1 n
    obtain ⟨i, z⟩ := Function.ne_iff.1 z
    have : Nonempty I := ⟨i⟩
    obtain ⟨j, l⟩ := Finite.exists_max (v <| u ·)
    exact ⟨(u j)⁻¹ • u, U.smul_mem _ m, j, inv_mul_cancel₀ fun e => z (by simpa [e] using l i), fun i => by simpa using inv_mul_le_one_of_le₀ (l i) zero_le⟩
  obtain ⟨y, small, e⟩ := ih (U ⊓ LinearMap.ker (.proj j)) (inf_lt_left.2 fun l => by simpa [one] using l m) fun z m => h z m.1
  refine ⟨y + Pi.single j (f u - y ⬝ᵥ u), fun i => v.map_add_le (small i) ?_, fun z n => ?_⟩
  · rw [Pi.single_apply]; split_ifs; swap; simp
    exact v.map_sub_le (h u m le) (v.map_sum_le fun i _ => by grw [map_mul, small, le, mul_one])
  have := e (z - z j • u) ⟨U.sub_mem n (U.smul_mem _ m), by simp [one]⟩
  simp at this ⊢; linear_combination this

theorem exists_adapted {s : Set E} (f : s.Finite) : ∃ t ⊆ s, LinearIndepOn k id t ∧ s ⊆ Submodule.span v.integer t := by
  classical
  obtain ⟨t, ⟨l, span⟩, min⟩ := exists_minimal_of_wellFoundedLT (fun t : Finset E => ↑t ⊆ s ∧ s ⊆ Submodule.span v.integer (t : Set E)) ⟨f.toFinset, by simp⟩
  refine ⟨t, l, linearIndepOn_finset_iff.2 fun c e i m => by_contra fun z => ?_, span⟩
  obtain ⟨j, mem, le⟩ := t.exists_max_image (v <| c ·) ⟨i, m⟩
  have z : c j ≠ 0 := fun e => z (by simpa [e] using le i m)
  refine t.notMem_erase j (min ⟨subset_trans (t.erase_subset j) l, ?_⟩ (t.erase_subset j) mem)
  rwa [← Submodule.span_insert_eq_span (x := j), ← Finset.coe_insert, t.insert_erase mem]
  rw [← t.add_sum_erase _ mem, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ z, smul_neg, Finset.smul_sum] at e
  refine Set.mem_of_eq_of_mem e (neg_mem (sum_mem fun i m => ?_))
  rw [smul_smul]
  exact Submodule.smul_mem _ (⟨(c j)⁻¹ * c i, by simpa [Valuation.mem_integer_iff] using inv_mul_le_one_of_le₀ (le i (t.erase_subset j m)) zero_le⟩ : v.integer)
    (Submodule.subset_span m)

theorem mem_span_subfield {J : Type} (K : Subfield k) (f : J → E →ₗ[k] k) (inj : ∀ x, (∀ j, f j x = 0) → x = 0) {s : Set E} {x} (m : x ∈ Submodule.span k s)
    (h : ∀ y ∈ s, ∀ j, f j y ∈ K) (r : ∀ j, f j x ∈ K) : x ∈ Submodule.span K s := by
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 m
  obtain ⟨π, one⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' k)
  have key {a} (m : a ∈ K) (b) : (π (b * a)).1 = π b * a := by rw [mul_comm, mul_comm _ a]; exact congr($(π.map_smul ⟨a, m⟩ b).1)
  suffices x = ∑ i, π (c i) • (y i).1 from this ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (y i).2)
  refine sub_eq_zero.1 (inj _ fun j => ?_)
  have := key (r j) 1
  rw [one, K.coe_one, one_mul] at this
  rw [map_sub, ← this, ← e]; simp [key (h _ (y _).2 j), Subfield.smul_def]
end

variable (P : QPlace) {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {K : Finset Qbar}

omit [NumberField F] in
theorem isIntegral_map (x : 𝓞 F) : IsIntegral ℤ (j x) := (RingOfIntegers.isIntegral_coe x).map j.toIntAlgHom

def under : HeightOneSpectrum (𝓞 F) :=
  have le (x : 𝓞 F) := P.v_le_of_isIntegral (isIntegral_map j x)
  { asIdeal := ⟨⟨⟨{x | P.v (j x) < 1}, fun a b => by simpa using P.v.map_add_lt a b⟩, by simp⟩, fun c _ h => by simpa using (mul_le_of_le_one_left' (le c)).trans_lt h⟩
    isPrime := ⟨by simp [Ideal.eq_top_iff_one], fun {a b} h => by contrapose! h; simp at h ⊢; exact one_le_mul h.1 h.2⟩
    ne_bot := (Submodule.ne_bot_iff _).2 ⟨P.p, by simpa using P.v_lt, mod_cast P.prime.ne_zero⟩ }

variable {P j} in
theorem mem_under {x} : x ∈ (under P j).asIdeal ↔ P.v (j x) < 1 := .rfl

theorem exists_fraction {x : F} (h : P.v (j x) ≤ 1) : ∃ a b : 𝓞 F, b ∉ (under P j).asIdeal ∧ x * b = a := by
  obtain ⟨a, b, e | e⟩ := (under P j).exists_primeCompl_mul_eq_or_mul_eq x
  · exact ⟨a, b, b.2, e⟩
  refine ⟨b, a, fun l => b.2 (mem_under.2 ?_), e⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← e, map_mul, map_mul]; exact (mul_le_of_le_one_left' h).trans_lt l

theorem exists_near_one {x : I → Qbar} (m : ∀ i, x i ∈ fld K) (h : ∀ i, P.v (x i) ≤ 1) (k : ℕ) :
    ∃ s ∈ fieldIntegers K, P.v (1 - s) ≤ P.v P.p ^ k ∧ ∀ i, s * x i ∈ fieldIntegers K := by
  classical
  let j := (fld K).subtype
  have int (a : 𝓞 (fld K)) : j a ∈ fieldIntegers K := ⟨a.1.2, isIntegral_map j a⟩
  choose a b n e using fun i => exists_fraction P j (x := ⟨_, m i⟩) (h i)
  obtain ⟨t, r, l, one⟩ := (under P j).isMaximal.exists_inv (x := ∏ i, b i) (by simpa [Ideal.IsPrime.prod_mem_iff])
  obtain ⟨d, small⟩ := NNReal.exists_pow_lt_of_lt_one (pow_pos (P.v.pos_iff.2 (Nat.cast_ne_zero.2 P.prime.ne_zero)) k) (mem_under.1 l)
  refine ⟨_, int (1 - r ^ d), by simpa using small.le, fun i => ?_⟩
  obtain ⟨c, f⟩ := (((Finset.dvd_prod_of_mem b (Finset.mem_univ i)).mul_left t).trans (eq_sub_of_add_eq one).dvd).trans (one_sub_dvd_one_sub_pow r d)
  convert int (a i * c) using 1
  rw [f]; simp [← e, j]; ring

theorem exists_residue (K) : ∃ C, ∀ x ∈ fld K, P.v x ≤ 1 → ∀ k : ℕ, ∃ y ∈ fieldIntegers K, P.v (x - y) ≤ P.v P.p ^ k ∧ ∀ e : Qbar →+* ℂ, ‖e y‖ ≤ C * P.p ^ k := by
  obtain ⟨C, -, near⟩ := exists_near_int K
  refine ⟨C, fun x m h k => ?_⟩
  obtain ⟨s, -, l, int⟩ := exists_near_one P (fun _ : Unit => m) (fun _ => h) k
  obtain ⟨t, i, b⟩ := near (s * x / P.p ^ k) (div_mem (int ()).1 (pow_mem (natCast_mem ..) k))
  have z : (P.p : Qbar) ^ k ≠ 0 := by simp [P.prime.ne_zero]
  refine ⟨s * x - t * P.p ^ k, sub_mem (int ()) (mul_mem i (pow_mem (natCast_mem ..) k)), ?_, fun e => ?_⟩
  · rw [← sub_add, ← one_sub_mul]
    exact P.v.map_add_le (by grw [map_mul, l, h, mul_one]) (by grw [map_mul, P.v_le_of_isIntegral i.2, one_mul, map_pow])
  grw [← div_mul_cancel₀ (s * x) z, ← sub_mul, map_mul, norm_mul, b]; simp

theorem exists_row (K) : ∃ C, ∀ {I R : Type} [Fintype I] [Fintype R] (B : Matrix R I Qbar) (f : I → Qbar) (k : ℕ), (∀ r i, B r i ∈ fieldIntegers K) → (∀ i, f i ∈ fieldIntegers K) →
    (∀ z, B *ᵥ z = 0 → (∀ i, P.v (z i) ≤ 1) → P.v (f ⬝ᵥ z) ≤ P.v P.p ^ k) → ∃ c : R → Qbar, (∀ r (e : Qbar →+* ℂ), ‖e (c r)‖ ≤ C * P.p ^ k) ∧
      ∀ i, (c ᵥ* B) i ∈ fieldIntegers K ∧ P.v (f i - (c ᵥ* B) i) ≤ P.v P.p ^ k := by
  classical
  obtain ⟨C, -, near⟩ := exists_near_int K
  refine ⟨C, fun {I R} _ _ B f k mB mf h => ?_⟩
  obtain ⟨c, mc, l⟩ : ∃ c : R → Qbar, (∀ r, c r ∈ fld K) ∧ ∀ i, P.v (f i - (c ᵥ* B) i) ≤ P.v P.p ^ k := by
    let b (r) : (I → fld K) →ₗ[fld K] fld K := dotProductBilin (fld K) (fld K) fun i => ⟨_, (mB r i).1⟩
    let g : (I → fld K) →ₗ[fld K] fld K := dotProductBilin (fld K) (fld K) fun i => ⟨_, (mf i).1⟩
    have eb (r z) : (b r z).1 = B r ⬝ᵥ (z · |>.1) := (fld K).subtype.map_dotProduct ..
    have eg (z) : (g z).1 = f ⬝ᵥ (z · |>.1) := (fld K).subtype.map_dotProduct ..
    obtain ⟨y, small, e⟩ := exists_extension (P.v.comap (fld K).subtype) g (c := P.v P.p ^ k) (⨅ r, (b r).ker) fun z m i =>
      (congrArg P.v (eg z)).trans_le (h _ (funext fun r => (eb r z).symm.trans congr($((Submodule.mem_iInf _).1 m r).1)) i)
    obtain ⟨c, s⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker (L := b) (K := g - dotProductBilin (fld K) (fld K) y)
      fun z m => sub_eq_zero.2 (e z m))
    refine ⟨(c · |>.1), (c · |>.2), fun i => le_of_eq_of_le (congrArg P.v ?_) (small i)⟩
    have := congr(($s (Pi.single i 1)).1)
    simp [b, g] at this; simp [vecMul, dotProduct, this]
  have one (i) : P.v ((c ᵥ* B) i) ≤ 1 := by simpa using P.v.map_sub_le (P.v_le_of_isIntegral (mf i).2) ((l i).trans (pow_le_one' P.v_lt.le k))
  obtain ⟨s, ms, s1, int⟩ := exists_near_one P (x := c ᵥ* B) (fun i => sum_mem fun r _ => mul_mem (mc r) (mB r i).1) one k
  choose t mt b using fun r => near (s * c r / P.p ^ k) (div_mem (mul_mem ms.1 (mc r)) (pow_mem (natCast_mem ..) k))
  have z : (P.p : Qbar) ^ k ≠ 0 := by simp [P.prime.ne_zero]
  refine ⟨s • c - (P.p : Qbar) ^ k • t, fun r e => ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    grw [← div_mul_cancel₀ (s * c r) z, mul_comm _ (t r), ← sub_mul, map_mul, norm_mul, b]; simp
  have tB : (t ᵥ* B) i ∈ fieldIntegers K := sum_mem fun r _ => mul_mem (mt r) (mB r i)
  simp only [sub_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨sub_mem (int i) (mul_mem (pow_mem (natCast_mem ..) k) tB), ?_⟩
  rw [← sub_add, ← sub_add_sub_cancel _ ((c ᵥ* B) i), ← one_sub_mul]
  exact P.v.map_add_le (P.v.map_add_le (l i) (by grw [map_mul, s1, one, mul_one])) (by grw [map_mul, P.v_le_of_isIntegral tB.2, mul_one, map_pow])

end SteinbergForms.Legs.Ordinary
