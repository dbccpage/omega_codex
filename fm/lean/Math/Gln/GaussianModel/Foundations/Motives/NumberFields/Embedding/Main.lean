import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.GroupedBits
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Defs
import Gln.GaussianModel.Foundations.Integers.ThetaCodeExistence

noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Module Filter Topology Fields.NumberFieldEmbedding
open GaussianFoundations.Theta (ratPrimes)
open GaussianFoundations.Theta.Marks (HasCharges)
variable {L L' : Lin} [World L] [World L'] {K : Type} [Field K] [NumberField K]

def Splitting.push (S : Splitting L) (f : L.Div →ₗ[ℝ] L'.Div) (inf : ∀ U V, f (U ⊓ V) = f U ⊓ f V) (d : ∀ V, ddeg (f V) = ddeg V) : Splitting L' :=
  have mono := Monotone.of_map_inf inf
  { div p := f (S.div p)
    div_nonneg p := f.map_zero ▸ mono (S.div_nonneg p)
    divisorDegree_div p := (d _).trans (S.divisorDegree_div p)
    div_inf h := by rw [← inf, S.div_inf h, map_zero]
    part n 𝔭 := f (S.part n 𝔭)
    part_nonneg n 𝔭 := f.map_zero ▸ mono (S.part_nonneg n 𝔭)
    divisorDegree_part_pos n 𝔭 := d _ ▸ S.divisorDegree_part_pos n 𝔭
    part_inf h := by rw [← inf, S.part_inf h, map_zero]
    sum_part s h := by rw [← map_sum, S.sum_part s h]
    part_le l h := mono (S.part_le l h) }

def Splitting.map (S : Splitting L) (φ : Ext L L') : Splitting L' := S.push φ.div φ.div_inf φ.divisorDegree_div

@[simp] theorem Splitting.map_part (S : Splitting L) (φ : Ext L L') (n) : (S.map φ).part n = fun 𝔭 => φ.div (S.part n 𝔭) := rfl
@[simp] theorem Splitting.map_primes (S : Splitting L) (φ : Ext L L') : (S.map φ).toPrimeDivisors = φ.weak.primes S.toPrimeDivisors := rfl

theorem IsFieldCode.map {V : Ideles.Place K → L.Div} {A} (h : IsFieldCode V A) (φ : Ext L L') : IsFieldCode (fun 𝔭 => φ.div (V 𝔭)) fun t g => φ (A t g) where
  uniformContinuous g := φ.isometry.uniformContinuous.comp (h.uniformContinuous g)
  ht_le := h.ht_le.imp fun _ k t g => ⟨φ.bdl_iff.2 (k t g).1, (φ.ht_eq (k t g).1).trans_le (k t g).2⟩
  congruent := by simpa only [← map_smul, φ.distAt_eq] using h.congruent

variable (L) in
structure Base extends Splitting L where
  swaps : (Neutral : Class L).HasSwaps
  charges : ∃ C, HasCharges L C
  readings [GaussianBits] [ChargedBitReadingsExist] : HasReadings L
  rat : LargeMatrices ℚ L
  div_rat (p) : rat.div (some (ratPrimes p).1) = div p
  scaling (n) : ∃ (L' : Lin) (_ : World L') (𝓜 : LargeMatrices (layer n) L') (C : ℝ), HasCharges L' C ∧ Nonempty (Scaling 𝓜 (part n))

theorem NumberFieldEmbedding.under_rat {p : Nat.Primes} {𝔭 : Ideles.Place K} : under (Rat.castHom K) 𝔭 = (ratPrimes p).1 ↔ (p.1 : 𝓞 K) ∈ 𝔭.asIdeal := by
  have e (v : Ideles.Place ℚ) : v = (ratPrimes p).1 ↔ (p.1 : 𝓞 ℚ) ∈ v.asIdeal := open Rat.HeightOneSpectrum in
    (primesEquiv.eq_symm_apply.trans (Subtype.ext_iff.trans (Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) p.2).symm)).trans
      (by rw [natGenerator_dvd_iff, ← Ideal.symm_apply_mem_of_equiv_iff, map_natCast])
  rw [e]; exact Ideal.mem_comap.trans (by rw [map_natCast])

theorem exists_base [FirstChargedBitModelsExist] : ∃ (L : Lin) (_ : World L), Nonempty (Base L) := by
  classical
  obtain ⟨C, h⟩ : ∃ C, ∀ n, ∃ (L : Lin) (_ : World L) (_ : LargeMatrices (layer n) L) (B : Statement.BitPermutationGraphs L),
      (Neutral : Class L).HasSwaps ∧ (∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)) ∧ (GaussianBits → HasReadings L) := by
    by_cases h : GaussianBits
    · exact h.out.imp fun C h n => let ⟨L, w, m, B, k, s, r⟩ := h (layer n); ⟨L, w, m, B, s, k, fun _ => r⟩
    · exact ⟨4, fun n => let ⟨L, w, m, B, s, k⟩ := exists_uniform (layer n); ⟨L, w, m, B, s, k, h.elim⟩⟩
  choose L _ 𝓜 B swaps kurt read using h
  have pos n : (0 : ℝ) < finrank ℚ (layer n) := mod_cast finrank_pos
  have charges {𝒰 c} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 L c L') : ∃ C, HasCharges L' C := let ⟨B, C, k⟩ := limit_bits Λ B kurt; ⟨C, hasCharges B k⟩
  obtain ⟨L₀, _, ⟨Λ₀⟩⟩ := HasLimits.out _ L _ (Ultrafilter.of_le atTop) pos
  obtain ⟨rat, term⟩ := limit_matrices (Rat.castHom Qbar) 𝓜 Λ₀ (by simp)
  choose V t p d using fun k (𝔭 : Ideles.Place (layer k)) => Λ₀.exists_div_of_tendsto (C := weight (some 𝔭) / finrank ℚ (layer k))
    (above_nonneg (algebraMap (layer k) Qbar) 𝓜 (some 𝔭)) (tendsto_nhds_of_eventually_eq (Λ₀.le_atTop
      ((eventually_divisorDegree_above (algebraMap (layer k) Qbar) 𝓜 (some 𝔭)).mono fun n e => by have := pos n; rw [e]; field)))
  have w {k} (𝔭 : Ideles.Place (layer k)) : (0 : ℝ) < weight (some 𝔭) := mod_cast weight_pos _
  refine ⟨L₀, ‹_›, ⟨{
    div p := rat.div (some (ratPrimes p).1)
    div_nonneg _ := rat.div_nonneg _
    divisorDegree_div _ := rat.divisorDegree_div _
    div_inf h := rat.div_inf (((Option.some_injective _).comp (Subtype.val_injective.comp ratPrimes.injective)).ne h)
    part := V, part_nonneg := p, rat, div_rat _ := rfl, charges := charges Λ₀, swaps := Λ₀.hasSwaps_neutral swaps
    divisorDegree_part_pos k 𝔭 := d k 𝔭 ▸ div_pos (w 𝔭) (pos k)
    part_inf {k 𝔭 𝔮} h := Λ₀.div_ext (D := V k 𝔭 ⊓ V k 𝔮) (E := 0) fun n => by
      rw [Λ₀.term_inf, t, t, map_zero, inf_eq_zero (above_nonneg _ _ _ _) (above_nonneg _ _ _ _), above_mul _ _ (by simpa)]
    sum_part {k q} s h := Λ₀.div_ext (D := ∑ 𝔭 ∈ s, V k 𝔭) (E := rat.div (some (ratPrimes q).1)) fun n => by
      have := sum_above (algebraMap (layer k) Qbar) (n := n) 𝓜 (Rat.castHom _) (u := some (ratPrimes q).1) (s := s.map .some)
        (by rintro (_ | _) <;> simp [h, under_rat])
      rw [term, le_antisymm ((weight_le _).trans (finrank_self ℚ).le) (weight_pos _), Subsingleton.elim (Rat.castHom Qbar), ← this]; simp [t]
    part_le {m k 𝔭 𝔓} l h := (Λ₀.div_le_iff (D := V k 𝔓) (E := V m 𝔭)).2 fun n => by
      let f := (IntermediateField.inclusion (layer_mono l)).toRingHom
      obtain ⟨s, e, -⟩ := exists_fibre f (some 𝔭)
      rw [t, t]
      exact (Finset.single_le_sum (fun v _ => above_nonneg _ 𝓜 v n) ((e (some 𝔓)).2 (congrArg some (IsDedekindDomain.HeightOneSpectrum.ext h)))).trans_eq
        (sum_above (algebraMap (layer k) Qbar) 𝓜 f e)
    readings := ChargedBitReadingsExist.limit Λ₀.toEquivariantLimit fun n => read n ‹_›
    scaling k := ?_ }⟩⟩
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L _ (Ultrafilter.of_le atTop) fun n => div_pos (pos n) (pos k)
  obtain ⟨𝓜', term⟩ := limit_matrices (algebraMap (layer k) Qbar) 𝓜 Λ fun _ => rfl
  obtain ⟨C, H⟩ := charges Λ
  obtain ⟨φ, h⟩ := exists_rescale Λ Λ₀ fun n => div_le_self (pos n).le (Nat.one_le_cast.2 finrank_pos)
  refine ⟨L', _, 𝓜', C, H, ⟨φ, (h _).1, _, pos k, fun s q 𝔭 X Y => ?_⟩⟩
  obtain ⟨⟨_, x, x'⟩, _, y, y'⟩ := And.intro (h X).2 (h Y).2
  have := w 𝔭
  have := pos k
  refine le_of_eq_of_le ?_ (distAt_smul_mono X Y (𝓜'.div_nonneg _) (mul_pos (w 𝔭) q) (by gcongr; exact weight_le 𝔭))
  refine tendsto_nhds_unique (x'.tendsto_distAt y' (by rw [map_smul, d]; positivity))
    ((x.tendsto_distAt y (by rw [map_smul, 𝓜'.divisorDegree_div]; positivity)).congr fun n => ?_)
  rw [map_smul, map_smul, t, term, smul_smul, mul_comm _ s, mul_inv_cancel_right₀ (w 𝔭).ne']

theorem Base.eventually_theta (B : Base L) : ∀ᶠ c in atTop, ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'),
    ∃ (S : Splitting L') (Θ : Integers.Theta L'), S.toPrimeDivisors = Θ.primes ∧ ∀ n k 𝔭, Λ.term n (S.part k 𝔭) = c n • B.part k 𝔭 := by
  obtain ⟨_, bubbles⟩ := Theta.exists_bubbles B.rat
  have := Theta.Marks.marksSeparate B.rat bubbles B.charges.choose_spec
  filter_upwards [Theta.exists_faithful bubbles one_ne_zero ratPrimes] with c h 𝒰 L' _ Λ
  obtain ⟨Z, q, A, lie, lip, -, term, -⟩ := h Λ
  have := Theta.finite_ker q lie
  obtain ⟨X, u, h, ne⟩ := Integers.exists_invariant A lip
  have sup n (U V : L.Div) : c n • (U ⊔ V) = c n • U ⊔ c n • V := Subtype.ext (funext fun _ => mul_max_of_nonneg _ _ (Λ.pos n).le)
  have inf n (U V : L.Div) : c n • (U ⊓ V) = c n • U ⊓ c n • V := Subtype.ext (funext fun _ => mul_min_of_nonneg _ _ (Λ.pos n).le)
  choose d e using fun V : L.Div => Λ.exists_div (C := ddeg |V|) (c · • V) (.of_forall fun n => by
    rw [abs, ← smul_neg (c n) V, ← sup]; simp [abs, (Λ.pos n).ne'])
  let S := B.push ⟨⟨d, fun _ _ => Λ.div_ext (by simp [e])⟩, fun a _ => Λ.div_ext (by simp [e, smul_comm a])⟩ (fun _ _ => Λ.div_ext (by simp [e, inf]))
    fun V => tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e, (Λ.pos _).ne'])
  refine ⟨S, ⟨S.toPrimeDivisors, X, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
    h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩, rfl, fun n _ _ => e _ n⟩
  rw [show S.div p = A.div p from Λ.div_ext fun n => by rw [term, B.div_rat]; exact e _ n]
  have e := Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end GaussianFoundations.Motives.Fields
