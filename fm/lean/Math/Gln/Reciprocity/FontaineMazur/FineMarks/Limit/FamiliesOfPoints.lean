import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.DeepBarycentres
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.ReadingAtStages
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.IntegralHullLattice
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseAlongMultiples
import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.GaloisStages
import Gln.Reciprocity.FontaineMazur.Character.Lattice.Defs

noncomputable section

open Filter Real NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Character FontaineMazurTheory.Monodromy
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {B : Base} {C : ℕ × ℕ} {p t n : ℕ} {A : Type} [Finite A] [Nonempty A]

theorem exists_eq_zero_of_dvd (B : Base) (r : ℝ) : ∃ n : ℕ, ∀ a ∈ B.ball r, B.ϖ ^ n ∣ a → a = 0 := by
  refine ((B.ball r).eventually_all (l := atTop).2 fun a _ => ?_).exists
  obtain rfl | ne := eq_or_ne a 0
  · simp
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (a := B.ϖ) (fun h => B.not_isUnit_gen (h.map _)) ne
  exact (eventually_gt_atTop n).mono fun m lt dvd => (hn ((pow_dvd_pow _ lt).trans dvd)).elim

theorem IsTameCentre.relabel {L : ℝ} {x : ℝ → Point G A} (h : IsTameCentre L x) (e : Equiv.Perm A) :
    IsTameCentre L fun u => (x u).relabel e :=
  h.mono fun u ⟨E, z, tame, eq⟩ => ⟨E, _, fun p v => (tame p v).relabel e,
    (((G.model E).isBarycentre _ 1 one_pos (exp_pos u)).unique
      (((G.model E).isBarycentre z 1 one_pos (exp_pos u)).relabel e)).trans (congrArg _ eq)⟩

namespace Member

variable (T : Member B (galoisSystem Ω bad C)) (ι : InfinitePlace B.E)

variable (G V) in
def groundMark (t n : ℕ) (u : ℝ) : Point G (T.Reg n × B.Digits t) :=
  deepCentre bad V (fun _ φ => fineDatum T.reader G.points t n (1⁻¹ * φ) (slope ι T.w (exp u) (T.trace φ))) (exp u)

variable (G V) in
def groundForm (t : ℕ) (u : ℝ) : Point G (T.Reg t × B.Digits t) :=
  deepCentre bad V (fun p φ => T.elementNoiseWeight φ •
    graphNoiseFibrePoint G.points t (T.ρ φ T.vec) (T.coord φ) (B.mul (T.formSlope (exp u) p φ) t t)) (exp u)

theorem rep_eq_of_act_eq {g g' : Gal(Ω/ℚ)} (h : T.act n g = T.act n g') : T.rep n g = T.rep n g' :=
  LinearMap.ext (Equiv.congr_fun h)

theorem dvd_form_sub {g g' : Gal(Ω/ℚ)} (h : T.act n g = T.act n g') :
    B.gen ^ n ∣ T.reader.form g T.vec - T.reader.form g' T.vec := by
  have := LinearMap.congr_fun (T.rep_eq_of_act_eq (n := n) (g := g⁻¹) (g' := g'⁻¹) (by simp [h])) (Submodule.Quotient.mk T.vec)
  rw [T.rep_mk, T.rep_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, B.mk_eq_zero] at this
  obtain ⟨f, e⟩ := this
  exact ⟨T.reader.form 1 f, by simpa [T.form_apply] using congrArg (T.reader.form 1) e.symm⟩

namespace IsLatticeOf

variable {T ι} {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup Gal(Ω/ℚ)} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {σ : PadicAlgCl ℓ →+* ℂ} {κ : ℂ} (h : T.IsLatticeOf bad H w τ σ ι κ)
include h

theorem isLevel_kernel (n : ℕ) : IsLevel bad (T.kernel n) := ⟨inferInstance, h.isOpen_kernel n, h.inertia_le_kernel n⟩

theorem factorsOver_of_bounded {a : Gal(Ω/ℚ) → 𝓞 B.E} {r : ℝ} (c : B.Adic) (i : ℤ) (spec : ∀ φ, IsGoodFrobenius bad p φ →
    algebraMap _ _ (a φ) = c * T.reader.form (φ ^ i) T.vec ∧ ‖B.emb (a φ)‖ ≤ r) : FactorsOver bad p a := by
  obtain ⟨n, hn⟩ := exists_eq_zero_of_dvd B (r + r)
  refine ⟨_, h.isLevel_kernel n, fun k hk φ g g' => sub_eq_zero.1 (hn _ (B.mem_ball.2 ?_) (B.gen_pow_dvd_iff.1 ?_))⟩
  · rw [map_sub]; exact norm_sub_le_of_le (spec _ g').2 (spec _ g).2
  · rw [map_sub, (spec _ g).1, (spec _ g').1, ← mul_sub]
    exact (T.dvd_form_sub (by simp [T.act_eq_one hk])).mul_left c

theorem factorsOver_trace (p i : ℕ) : FactorsOver bad p fun φ => T.trace (φ ^ i) :=
  h.factorsOver_of_bounded (r := T.bound * √((p : ℝ) ^ i) ^ T.w) 1 i fun _ g => by simpa using T.trace_pow_spec g i

variable (G) in
theorem factorsOver_mark (le : t ≤ n) (u : ℝ) (p : ℕ) :
    FactorsOver bad p fun φ => fineDatum T.reader G.points t n (1⁻¹ * φ) (slope ι T.w (exp u) (T.trace φ)) := by
  simpa using (h.factorsOver_trace p 1).comp (h.isLevel_kernel n)
    (fun φ a => fineDatum T.reader G.points t n φ (slope ι T.w (exp u) a)) fun k hk φ a => by
      rw [fineDatum, T.reader.displaced_mul _ le hk.1, T.act_eq_one hk]
      exact G.points.relabel_refl _

variable (G t) in
theorem factorsOver_form (u : ℝ) (p : ℕ) : FactorsOver bad p fun φ => T.elementNoiseWeight φ •
    graphNoiseFibrePoint G.points t (T.ρ φ T.vec) (T.coord φ) (B.mul (T.formSlope (exp u) p φ) t t) := by
  have dual : FactorsOver bad p T.dualTrace := h.factorsOver_of_bounded (r := T.bound * √p ^ T.w) (p ^ T.w) (-1)
    fun _ g => by simpa using T.dualTrace_spec g
  refine dual.comp (h.isLevel_kernel t) (fun φ a => T.elementNoiseWeight φ • graphNoiseFibrePoint G.points t (T.ρ φ T.vec) (T.coord φ)
    (B.mul ((√(exp u) ^ T.w / p ^ T.w) • B.emb a) t t)) fun k hk φ a => ?_
  have along (g x) : B.along t (T.ρ g T.vec) x = T.act t g (B.along t T.vec x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [B.along_mk, B.along_mk, T.act_apply, T.rep_mk, map_smul]
  have coord (g x) : B.atLevel t (T.coord g) x = B.atLevel t T.exists_coord.choose ((T.act t g).symm x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
  simp only [graphNoiseFibrePoint, along, coord, T.elementNoiseWeight_coarse_mul hk.1, (T.act t).map_mul, T.act_eq_one hk, one_mul]

variable (G V t) in
theorem exists_isTameCentre_mark : ∃ L, ∀ n ≥ t, IsTameCentre L (T.groundMark G V ι t n) := by
  obtain ⟨c, one, tame⟩ := B.exists_isTame_reading
  obtain ⟨m, hm⟩ := T.reader.exists_weight_le
  refine ⟨(1 + m) ^ 2 * (c * (t + 1)), fun n le => isTameCentre_deepCentre V (h.factorsOver_mark G le) fun u p φ => ?_⟩
  refine ((tame G.points (T.reader.fills_displaced le (1⁻¹ * φ) fun z : B.Digits t =>
    B.toTorus (B.seed z * slope ι T.w (exp u) (T.trace φ)))).smul (T.reader.weight (1⁻¹ * φ))).mono ?_
  have : (T.reader.weight (1⁻¹ * φ) : ℝ) ≤ m := mod_cast hm _
  gcongr

variable (G V t) in
theorem isFamily_form : IsFamily fun u => (T.groundForm G V t u).filt := by
  refine (isTameCentre_deepCentre (L := (1 + T.coarse.index) ^ 2 * √(t * B.unit)) V (h.factorsOver_form G t)
    fun u p φ => ?_).isFamily
  obtain ⟨mark, norm, -⟩ := FibrePointBoxesNoise.isMark_norm_mass_graphInfoSubWhole G.points (T.coord_vec φ) (B.mul (T.formSlope (exp u) p φ) t t)
  exact (((G.points.isTame_of_isMark mark).mono (le_sqrt_of_sq_le norm.le)).smul _).mono
    (by gcongr; exact T.elementNoiseWeight_le_index φ)

variable (fibres : G.HasGaloisFibres Ω V C)

theorem exists_stage {Q : _ → Prop} {Q' : _ → Prop} (deep : ∀ᶠ S in T.deep, Q S) (deep' : ∀ᶠ U in deepLevels Ω bad, Q' U) :
    ∃ (U : _) (l : IsLevel bad U), Q (fibres.stage l) ∧ Q' U := by
  have : Tendsto (fun U : {U // IsLevel bad U} => fibres.stage U.2) (comap Subtype.val (deepLevels Ω bad)) T.deep := by
    refine tendsto_iInf.2 fun X => tendsto_principal.2 ?_
    obtain ⟨N, a, b, c, sees⟩ := h.exists_sees X
    exact ((eventually_le_level ⟨a, b, c⟩).comap _).mono fun U le => sees _ le.2
  obtain ⟨U, l, q, q'⟩ := ((eventually_isLevel bad).and ((eventually_comap.1 (this.eventually deep)).and deep')).exists
  exact ⟨U, l, q ⟨U, l⟩ rfl, q'⟩

theorem eventually_fineMark (le : t ≤ n) : ∀ᶠ u in atTop, ∀ᶠ U in deepLevels Ω bad, ∀ l : IsLevel bad U,
    fineMark T.reader ι T.w T.trace (fibres.stage l) t n (exp u) 1 = T.groundMark G V ι t n u :=
  (eventually_eq_deepCentre V (h.factorsOver_mark G le)).mono fun _ h => h.mono fun _ h _ => h

variable (t) in
theorem eventually_valueForm : ∀ᶠ u in atTop, ∀ᶠ U in deepLevels Ω bad, ∀ l : IsLevel bad U,
    T.valueForm (fibres.stage l) t (exp u) = T.groundForm G V t u :=
  (eventually_eq_deepCentre V (h.factorsOver_form G t)).mono fun _ h => h.mono fun _ h _ => h

include fibres in
theorem reads {e : ℝ} (le : t ≤ n) (r : T.ReadsAtStages ι e t n) :
    T.Reads (G := G) bad V ι atTop e (fun u => T.groundMark G V ι t n u ∔ G.points.neg _) (T.groundForm G V t) := by
  have mark := h.eventually_fineMark fibres le
  have form := h.eventually_valueForm t fibres
  refine ⟨?_, ?_, fun {p} hp good θ pos => ?_, fun {p} hp good i => ?_⟩
  · filter_upwards [tendsto_exp_atTop.eventually r.vector, mark] with u a b
    obtain ⟨U, l, a, b⟩ := h.exists_stage fibres a b
    rw [← b l]; exact a
  · filter_upwards [tendsto_exp_atTop.eventually r.form, form] with u a b
    obtain ⟨U, l, a, b⟩ := h.exists_stage fibres a b
    rw [← b l]; exact a
  · have low : 0 < min θ 1 := by positivity
    filter_upwards [tendsto_exp_atTop.eventually (r.vectorPole_le hp good _ low inf_le_right),
      tendsto_exp_atTop.eventually (r.formPole_le hp good _ low inf_le_right), mark, form] with u a a' b b'
    obtain ⟨U, l, ⟨a, a'⟩, b, b'⟩ := h.exists_stage fibres (a.and a') (b.and b')
    have key {A : Type} [Finite A] [Nonempty A] (y x : Point G A) := (pairingAt_anti (V.primes.nonneg p)
      (mul_pos low (exp_pos u)) (mul_le_mul_of_nonneg_right inf_le_left (exp_pos u).le) y x).trans_eq
      (pairingAt_prime hp good l (mul_pos low (exp_pos u)) y x)
    rw [← b l, ← b' l]
    exact ⟨(key _ _).trans a, (key _ _).trans a'⟩
  have factors := (h.factorsOver_trace p i).comp (h.isLevel_kernel t) (fun φ a => (T.rep t (φ ^ i), a))
    fun k hk φ a => Prod.ext (T.rep_eq_of_act_eq (by simp [T.act_eq_one hk])) rfl
  filter_upwards [factors.eventually_sum_spot G V
    ((T.Reg n × B.Digits t) × (T.Reg t × B.Digits t) × B.Digits t × B.Digits t) hp good] with U₀ sum
  filter_upwards [tendsto_exp_atTop.eventually (r.agrees hp good i), form,
    (tendsto_atTop_add_const_right _ (i * log p) tendsto_id).eventually mark] with u a b' b
  obtain ⟨U, l, a, b, b', sum⟩ := h.exists_stage fibres a (b.and (b'.and sum))
  have eq : p ^ i * exp u = exp (id u + i * log p) := by rw [exp_add, exp_nat_mul, exp_log (mod_cast hp.pos), mul_comm, id]
  rw [markGraph, eq, b l, b' l] at a
  exact (sum _ (exp_pos u) _ (fun c => G.points.subgroupPointNoise (triangle _ ((B.shift t n).comp c.1.toAddMonoidHom)).range)
    fun c => G.points.sum (T.groundMark G V ι t n (u + i * log p) ∔ G.points.neg _) (G.points.sum (T.groundForm G V t u)
      (G.points.noise fun z => z.2 - seedMul B ι t (B.emb c.2 ι / (√p : ℝ) ^ (i * T.w)) z.1))).trans_le
    (mul_le_mul_of_nonneg_right a (log_natCast_nonneg p))

end IsLatticeOf

end Member

end FontaineMazurTheory.Fine
