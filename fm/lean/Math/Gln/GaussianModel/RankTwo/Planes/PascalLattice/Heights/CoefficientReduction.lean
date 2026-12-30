import Gln.GaussianModel.RankTwo.Planes.PascalLattice.PowerSeries
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.MixedLattice
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Heights.Factorial
import Mathlib.NumberTheory.NumberField.House

noncomputable section
namespace RankTwoForms.Planes.Pascal.Reduce
open Finset NumberField
open GaussianFoundations.Motives (Qbar)

variable {K : Subfield Qbar} {α β : Qbar} {S W C : ℝ} {m : ℕ × ℕ} {f : Pt → Qbar}

def Radius (K : Subfield Qbar) (C : ℝ) : Prop := ∀ x ∈ K, ∃ y ∈ subfieldIntegers₃ K, Below (x - y) C

theorem exists_radius (K : Subfield Qbar) [NumberField K] : ∃ C, Radius K C := by
  let b := integralBasis K
  refine ⟨∑ i, house (b i), fun x hx => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q : _ → ℚ, ∑ i, (q i : Qbar) * b i = x :=
    ⟨b.repr ⟨x, hx⟩, by simpa only [↓map_sum, Rat.smul_def, K.coe_mul, SubfieldClass.coe_ratCast, K.subtype_apply] using congrArg K.subtype (b.sum_repr ⟨x, hx⟩)⟩
  refine ⟨∑ i, (⌊q i⌋ : Qbar) * b i, sum_mem fun i _ => mul_mem (intCast_mem ..) (mem_subfieldIntegers.2 ⟨(b i).2, ?_⟩), fun σ => ?_⟩
  · rw [integralBasis_apply]
    exact (RingOfIntegers.isIntegral_coe _).map K.subtype.toIntAlgHom
  rw [← sum_sub_distrib, map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← sub_mul, ← Rat.cast_intCast, ← Rat.cast_sub, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Int.self_sub_floor]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mod_cast Int.abs_fract.trans_le (Int.fract_lt_one (q i)).le)).trans
    (norm_embedding_le_house (b i) (σ.comp K.subtype))

def lead (β : Qbar) (m : ℕ × ℕ) : Qbar := β ^ m.1 * (invFact m.1 * invFact m.2)

theorem lead_ne_zero (h : β ≠ 0) : lead β m ≠ 0 := by simp [lead, h, invFact_ne_zero]

def Short (α β : Qbar) (C : ℝ) (T : Finset (ℕ × ℕ)) (f : Pt → Qbar) : Prop :=
  ∃ c : ℕ × ℕ → Qbar, (∀ m ∈ T, Below (c m) C) ∧ f = ∑ m ∈ T, (c m * lead β m) • monom α m

theorem Short.insert {T a} (h : Short α β C T f) (hm : m ∉ T) (ha : Below a C) : Short α β C (insert m T) ((a * lead β m) • monom α m + f) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨Function.update c m a, by grind, ?_⟩
  rw [sum_insert hm, Function.update_self, add_right_inj]
  exact sum_congr rfl fun n hn => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hn hm)]

structure Setting (K : Subfield Qbar) (α β : Qbar) (S W C : ℝ) : Prop where
  s : 0 < S
  w : 0 < W
  radius : Radius K C
  mem : α ∈ K
  ne_zero : β ≠ 0
  int : β ∈ subfieldIntegers₃ K
  le : fldRange ≤ K
  mul : IsIntegral ℤ (β * α)
  choose (p : SplitPrime) : ∀ k ≤ ⌊S / W⌋₊, β ^ k * Ring.choose α k ∈ integersAtPrime₂ p.ideal

namespace Setting
variable (H : Setting K α β S W C)
include H

theorem lead_mem : lead β m ∈ K :=
  have h i : invFact i ∈ K := div_mem (intEmb_mem H.le _).1 (natCast_mem ..)
  mul_mem (pow_mem H.int.1 _) (mul_mem (h _) (h _))

theorem exists_leads (hm : m ∈ triangle S W) : ∃ f, IsInt K α S W f ∧ Leads α S W m (lead β m) f := by
  have smul {c f} (a) (h : Leads α S W m c f) : Leads α S W m (a * c) (a • f) := by
    rw [Leads, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h
  rw [← one_mul (lead β m), ← map_one intEmb]
  refine one_of_primes (fun d => ∃ f, IsInt K α S W f ∧ Leads α S W m (intEmb d * lead β m) f) ⟨0, .zero, by simp [Leads]⟩
    (fun a b ⟨f, i, h⟩ ⟨g, j, k⟩ => ⟨_, i.add j, by rw [Leads, map_add, add_mul, add_smul, add_sub_add_comm]; exact add_mem h k⟩)
    (fun a b ⟨f, i, h⟩ => ⟨_, i.smul (intEmb_mem H.le a), by rw [map_mul, mul_assoc]; exact smul _ h⟩) fun 𝔭 => ?_
  by_cases o : 𝔭 ∈ Set.range SplitPrime.ideal
  · obtain ⟨p, rfl⟩ := o
    have v {R : Subring Qbar} (a b : ℕ) : ∀ j k, Ring.choose (intEmb ((![a, b] : Pt) j)) k ∈ R := by simp [Ring.choose_natCast]
    obtain ⟨d, n, h⟩ := exists_isInt_smul p H.le H.s H.w (Submodule.smul_mem _ (β ^ m.1) ((agrees_cut α _).mem_polys H.s H.w hm)) fun a b =>
      ⟨basisF_cut_mem (R := K.toSubring) H.int.1 (fun k _ => K.mul_mem (pow_mem H.int.1 k) (choose_mem_field H.mem k)) m (v a b),
        basisF_cut_mem (mem_fractions H.int.2) (H.choose p) m (v a b)⟩
    refine ⟨d, n, _, h.smul (intEmb_mem H.le (cofactor m.1 * cofactor m.2)), ?_⟩
    convert smul _ (smul _ (smul _ ((agrees_cut ..).leads H.s H.w m))) using 1
    simp only [lead, invFact, map_mul]; ring
  obtain ⟨⟨d, a, x, e⟩, d', b, y, e'⟩ := And.intro (dvd_cofactor m.1 𝔭 o) (dvd_cofactor m.2 𝔭 o)
  have E : β ^ m.1 • monom α m = fun t => (β * intEmb (t 0) - β * α * intEmb (t 1)) ^ m.1 * intEmb (t 1) ^ m.2 := by
    ext t; simp [mul_assoc, ← mul_sub, mul_pow]
  have i := intEmb_mem H.le
  have h : IsInt K α S W (β ^ m.1 • monom α m) := by
    refine ⟨Submodule.smul_mem _ _ (monom_mem hm), fun t => ?_, ?_⟩ <;> rw [E]
    · exact mul_mem (pow_mem (sub_mem (mul_mem H.int (i _)) (mul_mem ⟨K.mul_mem H.int.1 H.mem, H.mul⟩ (i _))) _) (pow_mem (i _) _)
    · exact mixed.mul_mem (mixed.pow_mem (mixed.sub_mem (mixed.mul_mem (mixed.const H.int.2) (mixed.var 0))
        (mixed.mul_mem (mixed.const H.mul) (mixed.var 1))) _) (mixed.pow_mem (mixed.var 1) _)
  have k {d x : FldInt} {i : ℕ} (e : d * cofactor i = i.factorial * x) : intEmb x = intEmb d * invFact i := by
    rw [invFact, ← mul_div_assoc, ← map_mul, e]; simp [Nat.factorial_ne_zero]
  refine ⟨d * d', 𝔭.isPrime.mul_notMem a b, _, h.smul (i (x * y)), ?_⟩
  convert smul (intEmb (x * y)) (smul (β ^ m.1) (show Leads α S W m 1 (monom α m) by simp [Leads])) using 1
  simp only [lead, map_mul, k e, k e']; ring

theorem exists_int (hm : m ∈ triangle S W) :
    ∃ f, IsInt K α S W f ∧ f - lead β m • monom α m ∈ Submodule.span K (monom α '' {n | weight S W n < weight S W m}) :=
  (H.exists_leads hm).imp fun _ h => ⟨h.1, descend H.le H.mem h.2 fun t => K.sub_mem (h.1.2 t).1 (K.mul_mem H.lead_mem (monom_mem_field H.le H.mem m t))⟩

theorem reduce (T : Finset (ℕ × ℕ)) (sub : T ⊆ triangle S W) (low : ∀ m ∈ T, ∀ n, weight S W n < weight S W m → n ∈ T)
    (h : f ∈ Submodule.span K (monom α '' T)) : ∃ g, IsInt K α S W g ∧ Short α β C T (f - g) := by
  induction T using induction_on_max_value (weight S W) generalizing f with
  | empty => exact ⟨0, .zero, 0, by simp, by simpa using h⟩
  | insert m T hm top ih =>
    rw [coe_insert, Set.image_insert_eq] at h
    obtain ⟨a, f, hf, rfl⟩ := Submodule.mem_span_insert.1 h
    obtain ⟨y, hy, small⟩ := H.radius (a / lead β m) (div_mem a.2 H.lead_mem)
    obtain ⟨u, hu, rest⟩ := H.exists_int (sub (mem_insert_self ..))
    obtain ⟨g, hg, short⟩ := ih (f := f - y • (u - lead β m • monom α m)) ((subset_insert ..).trans sub) (by grind)
      (sub_mem hf (Submodule.smul_mem _ (⟨y, hy.1⟩ : K) (Submodule.span_mono (Set.image_mono fun n hn =>
        mem_of_mem_insert_of_ne (low m (mem_insert_self ..) n hn) (ne_of_apply_ne (weight S W) (ne_of_lt hn))) rest)))
    refine ⟨g + y • u, hg.add (hu.smul hy), ?_⟩
    convert short.insert hm small using 1
    rw [sub_mul, div_mul_cancel₀ _ (lead_ne_zero H.ne_zero), Subfield.smul_def]
    module

theorem round (h : f ∈ polys α S W) (hf : ∀ t, f t ∈ K) : ∃ g, IsInt K α S W g ∧ Short α β C (triangle S W) (f - g) :=
  H.reduce _ le_rfl (by simp only [mem_triangle_iff_weight H.s H.w]; grind) (descend H.le H.mem h hf)

theorem exists_short (hC : 1 ≤ C) (hm : m ∈ triangle S W) :
    ∃ f, IsInt K α S W f ∧ Leads α S W m (lead β m) f ∧ ∃ T ⊆ triangle S W, Short α β C T f := by
  obtain ⟨u, hu, rest⟩ := H.exists_int hm
  have sub : {n | weight S W n < weight S W m} ⊆ triangle S W := fun n hn =>
    (mem_triangle_iff_weight H.s H.w).2 ((le_of_lt hn).trans ((mem_triangle_iff_weight H.s H.w).1 hm))
  obtain ⟨T, hT⟩ := ((finite_toSet _).subset sub).exists_finset_coe
  have mem (n) : n ∈ T ↔ weight S W n < weight S W m := Set.ext_iff.1 hT n
  rw [← hT] at sub rest
  obtain ⟨g, hg, short⟩ := H.reduce T sub (by grind) rest
  refine ⟨u - g, hu.sub hg, ?_, insert m T, insert_subset hm sub, ?_⟩
  · obtain ⟨c, -, e⟩ := short
    rw [Leads, lighter, ← hT, sub_right_comm, e]
    exact sum_mem fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  · convert short.insert (m := m) (a := 1) (by simp [mem]) (fun σ => by simpa) using 1
    module

end Setting
end RankTwoForms.Planes.Pascal.Reduce
