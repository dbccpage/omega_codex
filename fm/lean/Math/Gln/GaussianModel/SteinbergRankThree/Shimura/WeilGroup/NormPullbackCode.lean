import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ThetaCodeGraph
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.PrimeNorms
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology RayClassTheory Module NumberField
open GaussianFoundations.Ideles (Place pnorm primeClass U)
open Maass (AllFields)
open Maass.Legs hiding Splits Artin
open Square (IsThetaCode)
variable {τ : Maass.Scale} {L : Lin} [World L] {W : AllFields τ L} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {i : F →+* Qbar} (f : K →+* F) {M : ℕ}

theorem primeDiv_le (w) : primeDiv W i w ≤ (finrank ℚ K : ℝ) • primeDiv W (i.comp f) (primeUnder f w) :=
  have l := (Finset.single_le_sum (fun v _ => W.part_nonneg i v) ((Maass.Adic.mem_placesAbove₂ f (v := some w) (u := some (primeUnder f w))).2
    rfl)).trans_eq (W.sum_part ..)
  ((le_smul_of_one_le_left ((W.wide _).div_nonneg _) (Nat.one_le_cast.2 (Fields.NumberFieldEmbedding.weight_pos _))).trans l).trans
    (smul_le_smul_of_nonneg_right (Nat.cast_le.2 (Fields.NumberFieldEmbedding.weight_le _)) ((W.wide _).div_nonneg _))

theorem log_pnorm_le (w) : Real.log (pnorm w) ≤ finrank ℚ F * Real.log (pnorm (primeUnder f w)) := by
  obtain ⟨p, m⟩ := exists_mem_primesAbove w
  obtain ⟨n, -, l, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 m)
  rw [e, Nat.cast_pow, Real.log_pow]; gcongr
  exacts [prime_pos p, le_pnorm ((under_mem_above f).2 m)]

variable (G : Ground W)

include G in
theorem isThetaCode_norm (C : IdeleCode (primeDiv W (i.comp f)) M) (d) : IsThetaCode (primeDiv W i) fun c => C.A (d * classNorm f c) where
  near ε e := let ⟨O, o, h⟩ := C.isThetaCode.near ε e
    ⟨_, (map_continuous (classNorm f)).tendsto' 1 1 (map_one _) o, fun c u m => by simpa [← mul_assoc] using h _ _ m⟩
  cheap ε e := (C.isThetaCode.cheap ε e).elim fun B h => ⟨B * Real.exp (Ideles.pos d), fun c => by simpa [Real.exp_add, mul_assoc] using h (d * classNorm f c)⟩
  congruent ε e := by
    have a : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
    have b : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
    obtain ⟨h, p, k⟩ := C.isThetaCode.congruent _ (div_pos e a)
    refine ⟨h * Real.exp (Ideles.pos d) / finrank ℚ K / finrank ℚ F, by positivity, ?_⟩
    filter_upwards [(tendsto_primeUnder f).eventually k, eventually_classNorm_primeClass f C.isTheta.ne_zero] with w k m c j
    obtain ⟨n, -, pow⟩ := exists_pnorm_eq_under f w
    obtain ⟨u, m, eq⟩ := m n pow
    replace k := k (d * classNorm f c) (n * j)
    rw [← C.isTheta.level _ (pow_mem m j), mul_assoc (d * _), pow_mul, ← mul_pow, ← eq, mul_assoc d, ← map_pow, ← map_mul,
      Ideles.pos_mul, pos_classNorm, Real.exp_add] at k
    have l := Real.log_pos (Nat.one_lt_cast.2 (Ideles.one_lt_pnorm w))
    have l' := Real.log_pos (Nat.one_lt_cast.2 (Ideles.one_lt_pnorm (primeUnder f w)))
    set t := h * (Real.exp (Ideles.pos d) * Real.exp (Ideles.pos c)) * Real.log (pnorm (primeUnder f w)) with ht
    have t0 : 0 < t := by positivity
    refine (GaussianFoundations.distAt_smul_mono _ _ ((G.factors i).nonneg w) (t := t / finrank ℚ K) (by positivity) ?_).trans ?_
    · grw [log_pnorm_le f w]; exact le_of_eq (by rw [ht]; field_simp)
    have := mul_distAt_mono (smul_nonneg (div_pos t0 b).le ((G.factors i).nonneg w)) (smul_le_smul_of_nonneg_left (primeDiv_le f w) (div_pos t0 b).le)
      (C.A (d * classNorm f (c * primeClass w ^ j))) (C.A (d * classNorm f c))
    rw [smul_smul, div_mul_cancel₀ _ b.ne', map_smul, map_smul, (G.factors _).divisorDegree_div, (G.factors _).divisorDegree_div, smul_eq_mul, smul_eq_mul] at this
    grw [k] at this
    exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (by positivity)

variable [Sheaves L] [Places L] [HasCopies L] {Z : Flow} {N : Cover G.Θ Z}

variable (i) in
theorem eventually_hasCodes : ∀ᶠ N in covers G.Θ, HasCodes (primeDiv W i) N.2 := eventually_countable_forall.2 fun M => eventually_imp_distrib_left.2 fun n => by
  obtain ⟨C⟩ := G.ideleCode i n
  obtain ⟨θ, -, code⟩ := Square.exists_classes (G.factors i)
  exact (eventually_fieldOf_le (code _ C.isThetaCode)).mono fun N l => ⟨C, fun d => l (fieldOf_self (fun z => C.A ((Ideles.toFlow F).symm z)) (Ideles.toFlow F d))⟩

variable {G}

theorem HasCodes.norm (H : HasCodes (primeDiv W (i.comp f)) N) {z c} (h : (z, c) ∈ (family N (G.factors i)).rel) :
    (z, classNorm f c) ∈ (family N (G.factors (i.comp f))).rel :=
  H.mem_rel _ G.hasNumberFields (by simpa using h.1) fun M n => (H M n).imp fun C m => ⟨m, fun d => by
    simpa using act_code h (isThetaCode_norm f G C d) (fun _ => m _) 1⟩

theorem HasCodes.comp (H : HasCodes (primeDiv W i) N) : HasCodes (primeDiv W (i.comp f)) N := fun M n => by
  obtain ⟨⟨Z', N'⟩, le, H'⟩ := ((eventually_le_covers N).and (eventually_hasCodes (i.comp f) G)).exists
  have up : HasCodes (primeDiv W i) N' := fun M n => (H M n).imp fun _ m d => le (m d)
  refine (H' M n).imp fun C m d => N'.facts.intermediate N.le le (m d) fun g fix => ?_
  simpa using act_code (H'.norm f (up.mem_rel (z := g.1) (c := 1) _ G.hasNumberFields (by simpa using Z'.mem_ker.1 g.2) fun M n =>
    (H M n).imp fun _ m => ⟨fun d => le (m d), fun d => by simpa using fix _ _ (m d)⟩)) C.isThetaCode m d

end SteinbergRankThree.Weil
