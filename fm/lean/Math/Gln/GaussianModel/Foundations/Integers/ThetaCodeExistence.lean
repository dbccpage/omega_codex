import Gln.GaussianModel.Foundations.Integers.Algebraic
import Gln.GaussianModel.Foundations.Integers.PrimitiveElement
import Gln.GaussianModel.Foundations.Orbits.Congruence
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Theta.Main
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Main
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {Z : Flow} {π : Primes Z}

private theorem shift {d : PrimeDivisors L π.P} {B : Z → L.Sub Unit} (l : Orbits.Lipschitz d B) (z : Z) : Orbits.Lipschitz d fun u => B (z * u) := by
  obtain ⟨b, ⟨C, h⟩, C', k⟩ := l
  refine ⟨fun _ => b _, ⟨C * Z.exp z, fun u => by simpa [mul_assoc] using h (z * u)⟩, C' / Z.exp z, fun h p =>
    (k _ (div_pos p (Z.exp_pos z))).mono fun p k u j l => ?_⟩
  have := (Z.exp_pos z).ne'
  convert k (z * u) j l using 1
  · simp only [Z.exp_mul, mul_assoc z]; congr 2; field_simp
  · ring

theorem exists_invariant [Finite Z.ker] (c : Code L π) (lip : c.Lipschitz) : ∃ B : ℝ → L.Sub Unit, UniformContinuous B ∧
    Orbits.Lipschitz c.toPrimeDivisors (fun z => B (Z.pos z)) ∧ B 1 ≠ B 0 := by
  obtain ⟨ρ, act⟩ := exists_acts c.uniformContinuous.continuous (.id _) fun u => mem_symmetries fun _ g z _ n => c.rk_translate g z n u
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X (x : fieldOf c.A X) (h : Orbits.Lipschitz c.toPrimeDivisors (ρ · X)) :
      Orbits.Lipschitz c.toPrimeDivisors (ρ · (X.comap f)) := by
    simpa [x] using h.comap f fun z => (ρ z).map_comap f x ▸ (ρ z).rk_eq (Class.comap _ x)
  let P := (fieldOf c.A).sep (fun X => Orbits.Lipschitz c.toPrimeDivisors (ρ · X)) (by intros; simpa using Orbits.Lipschitz.const Neutral.top)
    (fun X Y x y h k => by
      rw [show X ⊓ Y = (X.prod Y).comap (.pair 1 1) by ext; simp]; exact comap _ _ (Class.prod _ x y) (by simpa [x, y] using h.prod k))
    (fun f X x h => by simpa [x] using h.map f fun z => (ρ z).map_map f x ▸ (ρ z).rk_eq (Class.map _ x)) comap
  have dense : (fieldOf c.A).toClass ≤ P.closure := (fieldOf_toClass _).trans_le (Class.closure_mono (Class.adjoin_le.2
    ⟨fun _ _ X n => ⟨ρ.constants_le n, by simpa [n] using Orbits.Lipschitz.const n⟩,
      fun ⟨g, z⟩ => ⟨by simp, by simpa [PartialFieldEmb.map_perm, act] using (shift lip.family z).perm g⟩⟩))
  have := Fintype.ofFinite Z.ker
  by_contra! h
  have unit (X : L.Sub Unit) (m : ρ.fixed X) : ρ (Z.real 1) X = X := by
    obtain ⟨Y, y, lim⟩ := Class.closure_iff_seq.1 (dense (ρ.fixed_le m))
    let B n := Finset.univ.sup fun g : Z.ker => ρ g (Y n)
    have b n : P (B n) := P.finsetSup fun g _ => ⟨ρ.mem _ (y n).1, by simpa [(y n).1] using shift (y n).2 g⟩
    have fixed n : ρ.fixed (B n) := ρ.fixed_apply.2 ⟨(b n).1, fun k p => eq_of_le_of_rk_le (by
      rw [PHom.map_finsetSup _ fun _ _ => ρ.mem _ (y n).1]
      exact Finset.sup_le fun g _ => Finset.le_sup_of_le (Finset.mem_univ (g * ⟨k, p⟩)) (by simp [(y n).1])) ((ρ k).rk_eq (b n).1).ge⟩
    have : Tendsto B atTop (𝓝 (Finset.univ.sup fun _ : Z.ker => X)) := .finset_sup_nhds_apply fun g _ => by
      simpa only [(ρ.fixed_apply.1 m).2 g g.2] using ((ρ g).tendsto_iff (.of_forall fun n => (y n).1) (ρ.fixed_le m)).2 lim
    rw [Finset.sup_const Finset.univ_nonempty] at this
    refine ((agree (ρ (Z.real 1)) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)).closed.of_tendsto this (.of_forall fun n => ⟨⟨(b n).1, trivial⟩, ?_⟩)).2
    simpa [(b n).1] using h (fun t => ρ (Z.real t) (B n)) ((ρ.uniformContinuous (b n).1).comp Z.isometry_real.uniformContinuous)
      (funext (ρ.apply_of_fixed · (fixed n)) ▸ (b n).2)
  obtain ⟨g, k⟩ := ρ.action.conjugate (SubField.incl _).toPoint (ρ (Z.real 1)).toSitedFieldEmbedding.toPoint fun _ _ _ m => by
    obtain ⟨m, fix⟩ := ρ.fixed_apply.1 (ρ.fixed_action.le m)
    obtain ⟨Y, y, e⟩ := ρ.exists_unit m
    exact (e _).1 (unit Y (ρ.fixed_apply.2 ⟨y, fun g p => (e g).2 (fix g p)⟩))
  have := k (SubField.toLin _ (c.A 1))
  simp [Acts.incl_action, act] at this
  simpa [Z.mem_ker.1 g.2] using c.pos_eq this

variable [ChargedBitModelsWithSwapsExist]

instance : PrimeNumbers where
  out f c s := by
    obtain ⟨L, _, 𝓜, C, H, -⟩ := ChargedBitModelsWithSwapsExist.out ℚ
    obtain ⟨-, -, -, -, Z, q, -⟩ := GaussianFoundations.Theta.exists_code_rat 𝓜 H
    convert ((GaussianFoundations.Theta.primes q GaussianFoundations.Theta.ratPrimes).equidistributed (f ∘ Z.pos) (c.comp Z.continuous_pos)
      (.of_support_subset_isCompact (Z.isCompact_preimage_pos s) fun _ m => subset_tsupport f m)).comp Probe.tendsto_real using 2
    · simp only [Function.comp, Flow.exp, Z.pos_mul, GaussianFoundations.Theta.pos_ratPrimes]; simp [Real.exp_log (prime_pos _), sub_eq_add_neg]
    · rw [← Z.measurePreserving_pos.map_eq]; exact MeasureTheory.integral_map Z.measurable_pos.aemeasurable c.aestronglyMeasurable

theorem exists_level {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Large L) (Θ : Theta L) (Z : Flow) (q : Ideles.Onto ℚ Z)
    (c : Code L (GaussianFoundations.Theta.primes q GaussianFoundations.Theta.ratPrimes)), c.toPrimeDivisors = Θ.primes ∧ Z.Lie ∧ c.Lipschitz ∧ c.Faithful ∧
      ∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N := by
  obtain ⟨L₀, _, 𝓜, C, H, swaps⟩ := ChargedBitModelsWithSwapsExist.out ℚ
  obtain ⟨_, L, _, Λ, Z, q, c, lie, lip, faithful, -, ker⟩ := GaussianFoundations.Theta.exists_code 𝓜 H n GaussianFoundations.Theta.ratPrimes
  have := GaussianFoundations.Theta.finite_ker q lie
  obtain ⟨L', _, φ, -, large⟩ := GaussianFoundations.Large.exists_large (P := Nat.Primes) c.toPrimeDivisors (Λ.hasSwaps_neutral fun _ => swaps _ fun _ => id)
  obtain ⟨B, u, h, ne⟩ := exists_invariant c lip
  refine ⟨L', _, large, Theta.map ⟨c.toPrimeDivisors, B, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
      h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩ φ.weak, Z, q,
    ⟨φ.weak.primes c.toPrimeDivisors, fun z => φ.weak (c.A z), fun z => φ.bdl_iff.2 (c.bdl z), φ.isometry.uniformContinuous.comp c.uniformContinuous,
      c.ht_le.imp fun _ h z => (φ.ht_eq (c.bdl z)).trans_le (h z), by simpa only [WeakExt.primes_div, ← map_smul, WeakExt.distAt_eq] using c.congruent,
      by simpa using c.exists_ne⟩, rfl, lie, by simpa only [Code.Lipschitz, WeakExt.primes_div, ← map_smul, WeakExt.distAt_eq] using lip,
    fun g p e => faithful g p fun z => φ.eq_iff.1 (e z), ker⟩
  have e := GaussianFoundations.Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end GaussianFoundations.Integers
