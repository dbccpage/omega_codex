import Gln.GaussianModel.Foundations.Statement.GaloisSystems
import Gln.GaussianModel.RankTwo.Lattices.ArchimedeanRing

namespace RankTwoForms
open NumberField IsDedekindDomain Filter Topology

structure Datum where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  emb : F →+* GaussianFoundations.Motives.Qbar
  N : Ideal (𝓞 F)
  N_ne_bot : N ≠ ⊥
  principal : (N * differentIdeal ℤ (𝓞 F)).IsPrincipal
  d : ℕ
  log : (ℝ × (Fin d → ℝ)) ≃L[ℝ] ArchOf F
  log_real (t : ℝ) (v) : log (t, 0) v = (t / Module.finrank ℚ F : ℝ)
  trace (x) : ∑ v : InfinitePlace F, v.mult * (log x v).re = x.1
  unit (k : Fin d → ℤ) : ∃ u : (𝓞 F)ˣ, (u - 1 : 𝓞 F) ∈ N ∧ ∀ v, (log (0, fun i => k i) v).exp = v.embedding u
  k : ℕ
  aux : Option (Fin k) → HeightOneSpectrum (𝓞 F)
  aux_injective : Function.Injective aux
  aux_prime (i) : (aux i).asIdeal.absNorm.Prime
  aux_unramified (i) : ((aux i).asIdeal.absNorm : 𝓞 F) ∉ (aux i).asIdeal ^ 2
  ord : Fin k → ℕ
  ord_pos (i) : 0 < ord i
  auxGen : Fin k → 𝓞 F
  span_auxGen (i) : Ideal.span {auxGen i} = (aux (some i)).asIdeal ^ ord i
  auxGen_mem (i) : auxGen i - 1 ∈ N
  logRoot : Fin k → ArchOf F
  exp_logRoot (i v) : (ord i * logRoot i v).exp = v.embedding (auxGen i)
  mu : 𝓞 F
  span_mu : Ideal.span {mu} = ∏ i, (aux i).asIdeal
  mu_mem : mu - 1 ∈ N
  logMu : ℝ × (Fin d → ℝ)
  exp_logMu (v) : (log logMu v).exp = v.embedding mu
  primes : Set (HeightOneSpectrum (𝓞 F))
  cofinite : {p : HeightOneSpectrum (𝓞 F) | p.asIdeal.absNorm.Prime ∧ p ∉ primes}.Finite
  gen : primes → 𝓞 F
  turn : primes → Fin d → ℝ
  cls : primes → Fin k → ℕ
  prime (p : primes) : p.1.asIdeal.absNorm.Prime
  unramified (p : primes) : (p.1.asIdeal.absNorm : 𝓞 F) ∉ p.1.asIdeal ^ 2
  mu_notMem (p : primes) : mu ∉ p.1.asIdeal
  span_gen (p) : Ideal.span {gen p} = p.1.asIdeal * ∏ i, (aux (some i)).asIdeal ^ cls p i
  dvd_gen (p) : gen p - 1 ∈ N
  turn_mem (p i) : turn p i ∈ Set.Ico (-2⁻¹) 2⁻¹
  cls_lt (p i) : cls p i < ord i
  exp_turn (p : primes) (v) : (log (Real.log p.1.asIdeal.absNorm, turn p) v + ∑ i, cls p i * logRoot i v).exp = v.embedding (gen p)
  equidistributed (c : Fin k → ℕ) (f : ℝ × (Fin d → UnitAddCircle) → ℝ) : (∀ i, c i < ord i) → Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p : primes, if cls p = c then Real.log p.1.asIdeal.absNorm / p.1.asIdeal.absNorm *
      f (Real.log p.1.asIdeal.absNorm - t, fun i => turn p i) else 0) atTop (𝓝 ((∫ z, f z) / ∏ i, (ord i : ℝ)))

attribute [instance] Datum.field Datum.numberField

abbrev Datum.datumEmbedding (D : Datum) := D.emb

end RankTwoForms
