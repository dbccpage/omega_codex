import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.EquivariantVectors

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  {ι : Type} {v : Option (Place k)} {E : Submodule ℂ (G k n → ℂ)}

def pairings (v : Option (Place k)) (E : Submodule ℂ (G k n → ℂ)) (l : (G k n → ℂ) → ℂ) (W : ι → G k n → ℂ) :
    Set ((ι → ℂ) × ℂ) := (fun e => (fun i => ∫ g, W i g * conj (e g) ∂innerMeasure v, conj (l e))) '' E

structure IsHilbert (v : Option (Place k)) (E : Submodule ℂ (G k n → ℂ)) : Prop where
  memLp : ∀ W ∈ E, MemLp W 2 (innerMeasure v)
  definite : ∀ W ∈ E, ∫ g, W g * conj (W g) ∂innerMeasure v = 0 → W = 0

theorem IsHilbert.inf (h : IsHilbert v E) (E') : IsHilbert v (E ⊓ E') :=
  ⟨fun W hW => h.memLp W hW.1, fun W hW => h.definite W hW.1⟩

theorem IsHilbert.exists_pairing [Finite ι] (h : IsHilbert v E) {ν : Measure (G k n)} (int : ∀ W ∈ E, Integrable W ν)
    (l : (G k n → ℂ) → ℂ) (W : ι → G k n → ℂ) (hW : ∀ i, W i ∈ E) : ∃ (m : ℕ) (e : Fin m → G k n → ℂ), (∀ j, e j ∈ E) ∧
    ∀ (ι' : Type) (f : ι' → ι), (fun i => ∫ g, W (f i) g ∂ν, ∑ j, (∫ g, e j g ∂ν) * conj (l (e j))) ∈
      Submodule.span ℂ (pairings v E l fun i => W (f i)) := by
  obtain ⟨m, e, he, sum⟩ := exists_expansion _ E h.memLp h.definite W hW
  refine ⟨m, e, he, fun ι' f => ?_⟩
  convert Submodule.sum_mem (t := .univ) _ fun j _ => Submodule.smul_mem _ (∫ g, e j g ∂ν)
    (Submodule.subset_span (R := ℂ) (s := pairings v E l fun i => W (f i)) ⟨e j, he j, rfl⟩) using 1
  refine Prod.ext (funext fun i => ?_) (by simp [Prod.snd_sum])
  dsimp only
  conv_lhs => rw [sum (f i)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.smul_fst]
  rw [integral_finsetSum _ fun j _ => (int _ (he j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, mul_comm]

namespace Setting
variable [IsImaginaryQuadratic k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {σ : F.Form}
  {T : Finset (Option (Place k))} {𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)} {f f' : G k n → ℂ}
  (S : Setting p₀ q ψ F V σ T 𝒲)
include S
open Classical
open scoped ComplexOrder

omit [IsImaginaryQuadratic k] in
theorem fibre_none : {w ∈ T | under w = under (none : Option (Place k))} = {none} := by
  ext (_ | w)
  · simp [S.outside.infinite]
  · rw [Finset.mem_filter]
    simp [under, (prime_below w).ne_zero]

theorem fibre_some {v : Place k} (hv : some v ∈ T) : {w ∈ T | under w = under (some v)} = {some v, some (bar v)} := by
  ext (_ | w)
  · rw [Finset.mem_filter]
    simp [under, (prime_below v).ne_zero.symm]
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Option.some_inj]
  refine ⟨fun h => eq_or_eq_bar h.2, fun h => ?_⟩
  have : below w = below v := by rcases h with rfl | rfl <;> simp
  exact ⟨S.outside.full _ hv _ this, this⟩

omit [IsImaginaryQuadratic k] in
theorem integrable_single (hv : v ∈ T) (one : {w ∈ T | under w = under v} = {v}) (hf : f ∈ 𝒲 v) :
    Integrable f (periodMeasure (under v)) := by
  simpa [one] using S.model.integrable (fun w => if w = v then f else 0) (fun w _ => by dsimp only; split_ifs <;> simp [*])
    _ (Finset.mem_image_of_mem _ hv)

theorem integrable_pair {v : Place k} (hv : some v ∈ T) (hb : bar v ≠ v) (hf : f ∈ 𝒲 (some v)) (hf' : f' ∈ 𝒲 (some (bar v))) :
    Integrable (fun g => f g * f' g) (periodMeasure (below v)) := by
  have := S.model.integrable (fun w => if w = some v then f else if w = some (bar v) then f' else 0)
    (fun w _ => by dsimp only; split_ifs <;> simp [*]) _ (Finset.mem_image_of_mem _ hv)
  rw [S.fibre_some hv] at this
  simpa [hb, hb.symm, under] using this

theorem conj_mem_eqv {v : Place k} (hb : bar v ≠ v) (hf : f ∈ eqv ψ p₀ q {some v}) (loc : IsLocal (some v) f)
    (loc' : IsLocal (some (bar v)) f') (e : ∀ g ∈ real k n, f' g = conj (f g)) : f' ∈ eqv ψ p₀ q {some (bar v)} := by
  intro a ha hA g
  have hb' : bar (bar v) ≠ bar v := by simpa using hb.symm
  obtain ⟨g', hg, ag⟩ := exists_realAt hb' g
  obtain ⟨b, rb, ab⟩ := exists_realAt hb' a
  have ib : b ∈ iwahori k n p₀ q := mem_iwahori_of_realAt hb' rb (((mem_iwahori_iff.1 ha).2 _).of_agree ab)
  have split : b = part {some v} b * a := ext_agree fun w => by
    by_cases h : w = some v
    · simpa using ((agree_part (S := {some v}) h b).mul (hA w (by simpa [h] using hb.symm))).symm
    refine Agree.trans ?_ ((agree_part_one (S := {some v}) h b).mul .rfl).symm
    rw [one_mul]
    by_cases h' : w = some (bar v)
    · exact h' ▸ ab
    refine (rb.2 w fun u => ?_).trans (hA w h').symm
    cases w with
    | none => exact (prime_below _).ne_zero u.symm
    | some w => rcases eq_or_eq_bar (w := w) (Eq.trans u (below_bar v)) with rfl | rfl <;> simp at h h'
  have one := affine_of_real S.char rb.1
  rw [split, affine_mul S.char S.three_le (part_mem_iwahori _ ib) ha] at one
  have unit : affine ψ p₀ (part {some v} b) * conj (affine ψ p₀ (part {some v} b)) = 1 := by
    rw [Complex.mul_conj']
    simp [affine]
  rw [← loc' _ _ (ag.mul ab), ← loc' _ _ ag, e _ hg.1, e _ (mul_mem hg.1 rb.1),
    ← loc _ _ ((Agree.rfl (g := g')).mul (agree_part (S := {some v}) rfl b)), hf _ (part_mem_iwahori _ ib) (part_mem_At _ _), map_mul]
  linear_combination conj (f g') * (affine ψ p₀ a * unit - conj (affine ψ p₀ (part {some v} b)) * one)

theorem exists_split [Finite ι] {v : Place k} (hv : some v ∈ T) (hb : bar v ≠ v) (h : IsHilbert (some v) (𝒲 (some v)))
    (W W' : ι → G k n → ℂ) (hW : ∀ i, W i ∈ 𝒲 (some v) ⊓ eqv ψ p₀ q {some v}) (hW' : ∀ i, W' i ∈ 𝒲 (some (bar v))) :
    ∃ z : ℂ, 0 ≤ z ∧ (fun i => ∫ g, W i g * W' i g ∂periodMeasure (below v), z) ∈
      Submodule.span ℂ (pairings (some v) (𝒲 (some v) ⊓ eqv ψ p₀ q {some v}) (· 1) W) *
      Submodule.span ℂ (pairings (some (bar v)) (𝒲 (some (bar v)) ⊓ eqv ψ p₀ q {some (bar v)}) (· 1) W') := by
  have hv' : some (bar v) ∈ T := S.outside.full _ hv _ (below_bar v)
  obtain ⟨m, e, he, sum⟩ := exists_expansion _ _ (h.inf _).memLp (h.inf _).definite W hW
  choose e' he' real using fun j => S.model.split v hv hb (e j) (he j).1
  obtain ⟨c, hc, per⟩ := exists_period_eq_inner (n := n) (v := bar v) (by simpa using hb.symm)
  have key (i j) : ∫ g, e j g * W' i g ∂periodMeasure (below v) = c * ∫ g, W' i g * conj (e' j g) ∂innerMeasure (some (bar v)) := by
    obtain ⟨s₁, l₁, -, u₁⟩ := S.model.mem _ hv' _ (hW' i)
    obtain ⟨s₂, l₂, -, u₂⟩ := S.model.mem _ hv' _ (he' j)
    rw [← per (fun g => W' i g * conj (e' j g)) ((s₁.continuous []).mul (s₂.continuous []).star), below_bar]
    · refine integral_congr_ae ((isQuot_kirillov_real n _).ae_mem.mono fun g hg => ?_)
      simp [real j g hg.2.1, mul_comm]
    · exact fun g g' a => by simp only [l₁ g g' a, l₂ g g' a]
    · intro u hu g
      have : generic ψ u * conj (generic ψ u) = 1 := by simp [Complex.mul_conj']
      simp only [u₁ u hu, u₂ u hu, map_mul]
      linear_combination W' i g * conj (e' j g) * this
  refine ⟨∑ j, c * (conj (e j 1) * e j 1), Finset.sum_nonneg fun j _ =>
    mul_nonneg (Complex.zero_le_real.2 hc) (star_mul_self_nonneg _), ?_⟩
  rw [Submodule.span_mul_span]
  have mem (j) := Set.mul_mem_mul (s := pairings (some v) (𝒲 (some v) ⊓ eqv ψ p₀ q {some v}) (· 1) W)
    (t := pairings (some (bar v)) (𝒲 (some (bar v)) ⊓ eqv ψ p₀ q {some (bar v)}) (· 1) W') ⟨e j, he j, rfl⟩
    ⟨e' j, ⟨he' j, S.conj_mem_eqv hb (he j).2 (S.loc _ hv _ (he j).1) (S.loc _ hv' _ (he' j)) (real j)⟩, rfl⟩
  convert Submodule.sum_mem (t := .univ) _ fun j _ => Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span (R := ℂ) (mem j)) using 1
  refine Prod.ext (funext fun i => ?_) (by simp [Prod.snd_sum, real _ 1 (one_mem _)])
  dsimp only
  conv_lhs => rw [sum i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.smul_fst, Finset.sum_mul, mul_assoc,
    Prod.fst_mul, Pi.mul_apply]
  rw [integral_finsetSum _ fun j _ => (S.integrable_pair hv hb (he j).1 (hW' i)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, key, mul_left_comm]

end Setting

end AutomorphicGLn.Family.Spectral.Phase
