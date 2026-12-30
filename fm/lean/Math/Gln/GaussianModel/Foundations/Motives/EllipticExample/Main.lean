import Gln.GaussianModel.Foundations.Motives.EllipticExample.CyclotomicCharacter
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Hasse
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Charpoly
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Primes

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial WeierstrassCurve Affine Matrix Filter Topology

variable {ℓ p : ℕ} [hℓ : Fact ℓ.Prime] {W : Affine ℤ}

namespace Example

theorem degrees [hp : Fact p.Prime] (k : Type) [Field k] [DecidableEq k] [IsAlgClosed k] [Algebra (ZMod p) k] (h2 : p ≠ 2) (hΔ : ¬(p : ℤ) ∣ W.Δ) :
    (W⁄k).IsElliptic ∧ HasDeg (frob k W (ZMod p)) p ∧ HasDeg (frob k W (ZMod p) - 1) (p - frobeniusTrace W p + 1) := by
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  have : (W⁄k).IsElliptic := isElliptic ((CharP.intCast_eq_zero_iff k p _).not.2 hΔ)
  exact ⟨this, (hasDeg_frob W (ZMod p)).congr rfl (by simp),
    (hasDeg_frob_sub W (ZMod p) (by simpa using hp.out.odd_of_ne_two h2)).congr rfl (by rw [frobeniusTrace]; ring)⟩

theorem sq_ne (hp : p.Prime) (a : ℤ) : a ^ 2 ≠ 4 * p := fun e =>
  hp.not_isSquare (Rat.isSquare_natCast_iff.1 ⟨a / 2, by linarith [show (a : ℚ) ^ 2 = 4 * p from mod_cast e]⟩)

theorem norm_root {a b : ℝ} (h : a ^ 2 ≤ 4 * b) {z : ℂ} (e : z ^ 2 - a * z + b = 0) : ‖z‖ = b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, Complex.norm_def, Complex.normSq_apply]
  simp [Complex.ext_iff, sq] at e
  obtain rfl : a = 2 * z.re := by
    rcases mul_eq_zero.1 (show (2 * z.re - a) * z.im = 0 by linarith) with h | h
    · linarith
    · rw [h] at e; nlinarith [sq_nonneg (2 * z.re - a)]
  congr 1
  linarith

end Example
open Example

theorem hasse (hp : p.Prime) (h2 : p ≠ 2) (hΔ : ¬(p : ℤ) ∣ W.Δ) : frobeniusTrace W p ^ 2 ≤ 4 * p := by
  classical
  have := Fact.mk hp
  suffices ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra (ZMod p) k], frobeniusTrace W p ^ 2 ≤ 4 * p from this (AlgebraicClosure (ZMod p))
  intro k _ _ _
  obtain ⟨_, h, h'⟩ := degrees k h2 hΔ
  exact h.sq_le h'

variable (ℓ W) in
theorem exists_isTate (hΔ : W.Δ ≠ 0) : ∃ S : System ℓ 2, S.IsTate W := by
  classical
  have : (W⁄Qbar).IsElliptic := isElliptic (mod_cast hΔ)
  obtain ⟨div, card⟩ := torsion (W⁄Qbar) hℓ.out.pos
  obtain ⟨F⟩ := exists_frame div card
  obtain ⟨ρ, hρ⟩ := F.exists_rep (fun σ : GalQ => Point.map σ.toAlgHom) (by rintro (_ | _) <;> rfl) (by rintro _ _ (_ | _) <;> rfl) <| by
    rintro (_ | ⟨x, y, h⟩) σ
    · exact .of_forall fun _ => rfl
    filter_upwards [(GalQ.isOpen_apply x (σ x)).mem_nhds rfl, (GalQ.isOpen_apply y (σ y)).mem_nhds rfl] with τ hx hy
    simp [Point.map_some, hx, hy]
  refine ⟨⟨⟨PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ.1, ρ.2.matrix_map continuous_subtype_val⟩, 1 / 2,
    fun p => X ^ 2 - C (frobeniusTrace W p) * X + C (p : ℤ), ?_⟩, rfl, fun _ => rfl, F.equiv, fun σ => ⟨ρ σ, rfl, fun v n => hρ σ n v⟩⟩
  filter_upwards [eventually_reduction hΔ (Nat.finite_of_card_ne_zero (card.trans_ne (NeZero.ne _))), eventually_not_dvd hΔ,
    eventually_ne_atTop 2] with p H hΔ h2 hp
  have := Fact.mk hp
  have key (σ : GalQ) (𝔭 : Ideal (𝓞 Qbar)) (h𝔭 : 𝔭.IsPrime) (m : (p : 𝓞 Qbar) ∈ 𝔭) : ((∀ x, σ • x - x ∈ 𝔭) → ρ σ = 1) ∧
      ((∀ x, σ • x - x ^ p ∈ 𝔭) → (ρ σ).trace = frobeniusTrace W p ∧ (ρ σ).det = (p : ℤ)) := by
    obtain ⟨k, _, _, _, _, r, inj, equi⟩ := H hp 𝔭 h𝔭 m
    let q (n : ℕ) := r.comp (F.pt n)
    have hq : Embeds q := .of_one (by simp [q, F.zero]) (fun n v => (map_nsmul r ..).symm.trans (congrArg r (F.succ n v))) fun v e => by
      simpa only [pow_one] using (F.embeds 1 v).1 (inj _ ((F.succ 0 v).trans (F.zero v)) e)
    replace equi (e : ℕ) (τ : Module.End ℤ (W⁄k).Point) (h : ∀ x, σ • x - x ^ e ∈ 𝔭)
        (h' : ∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ e) (y ^ e) h') (n v) : q n (ρ σ *ᵥ v) = τ (q n v) :=
      (congrArg r (hρ σ n v)).symm.trans (equi σ e τ h h' _ fun e => (F.embeds n v).2 ((hq n v).1 e))
    refine ⟨fun h => mulVec_injective (funext fun v => hq.ext fun n => ?_), fun h => ?_⟩
    · rw [one_mulVec]
      exact equi 1 1 (by simpa) (fun x y h => by simpa) n v
    let _ := ZMod.algebra k p
    obtain ⟨_, d, d'⟩ := degrees k h2 hΔ
    exact d.charpoly d' (sq_ne hp _) (Ring.two_ne_zero (ringChar.eq k p ▸ h2)) hq fun n v =>
      (equi _ _ (by simpa) (fun _ _ => frob_some W (ZMod p)) n v).symm
  refine ⟨hp, fun {σ} ⟨𝔭, h𝔭, m, h⟩ => ?_, fun {σ} ⟨𝔭, h𝔭, m, h⟩ => ?_, fun z h => ?_⟩
  · exact (congrArg PadicInt.Coe.ringHom.mapMatrix ((key σ 𝔭 h𝔭 m).1 h)).trans (map_one _)
  · obtain ⟨t, d⟩ := (key σ 𝔭 h𝔭 m).2 h
    exact ((ρ σ).charpoly_map PadicInt.Coe.ringHom).trans (by simp [charpoly_fin_two, t, d])
  · exact Example.norm_root (a := frobeniusTrace W p) (mod_cast hasse hp h2 hΔ) (by simpa using (mem_aroots.1 h).2)

theorem System.IsTate.infinite {S : System ℓ 2} (h : S.IsTate W) : {z | ∃ p, S.Good p ∧ z ∈ S.angles p}.Infinite := by
  have inf : {p | S.Good p ∧ frobeniusTrace W p ≠ 0}.Infinite := Nat.frequently_atTop_iff_infinite.1 <|
    ((frequently_frobenius ((map_continuous S.ρ).matrix_trace.continuousAt.eventually_ne (y := 0) (by simp))).and_eventually S.pure).mono
      fun p ⟨⟨hp, σ, ne, hσ⟩, g⟩ => ⟨g hp, fun e => ne (by simp [trace_eq_neg_charpoly_coeff, (g hp).charpoly hσ, h.χ, e])⟩
  refine .of_image (fun z : ℂ => (z + z⁻¹) ^ 2) (Set.infinite_of_injOn_mapsTo (f := fun p : ℕ => (frobeniusTrace W p : ℂ) ^ 2 / p) ?_ ?_ inf)
  · rintro p ⟨⟨hp, -⟩, a⟩ q ⟨⟨hq, -⟩, b⟩ e
    have e : frobeniusTrace W p ^ 2 * q = frobeniusTrace W q ^ 2 * p :=
      mod_cast (div_eq_div_iff (Nat.cast_ne_zero.2 hp.ne_zero) (Nat.cast_ne_zero.2 hq.ne_zero)).1 e
    by_contra ne
    have := congrArg (·.natAbs.factorization p) e
    simp [Int.natAbs_mul, Nat.factorization_mul, a, b, hp.ne_zero, hq.ne_zero, hp.factorization, hq.factorization, ne] at this
    omega
  rintro p ⟨g, -⟩
  have d : (S.χ p).degree = 2 := by rw [h.χ]; compute_degree!
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ _ (d.trans_ne (by decide))
  refine ⟨_, ⟨p, g, Multiset.mem_map_of_mem _ (mem_aroots.2 ⟨fun e => by simp [e] at d, hz⟩)⟩, ?_⟩
  have p0 : (p : ℂ) ≠ 0 := mod_cast g.prime.ne_zero
  have : (((p : ℝ) ^ S.β : ℝ) : ℂ) ^ 2 = p := by rw [h.β, ← Real.sqrt_eq_rpow]; exact mod_cast Real.sq_sqrt p.cast_nonneg
  simp [h.χ] at hz
  dsimp only
  generalize (((p : ℝ) ^ S.β : ℝ) : ℂ) = s at this
  rw [← this] at hz p0 ⊢
  rw [← div_pow]
  congr 1
  clear * - hz p0
  grind

theorem exists_integral_model (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ (W : Affine ℤ) (c : VariableChange ℚ), W.Δ ≠ 0 ∧ W⁄ℚ = c • E := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  choose a ha using hd
  simp only [eq_intCast, zsmul_eq_mul] at ha
  let W : Affine ℤ := ⟨a 0, d * a 1, d ^ 2 * a 2, d ^ 3 * a 3, d ^ 5 * a 4⟩
  let c : VariableChange ℚ := ⟨(Units.mk0 (d.1 : ℚ) (by simp))⁻¹, 0, 0, 0⟩
  have e : W⁄ℚ = c • E := by ext <;> simp [W, c, WeierstrassCurve.baseChange, variableChange_def, ha] <;> ring
  exact ⟨W, c, fun h => (c • E).isUnit_Δ.ne_zero (by simp [← e, WeierstrassCurve.baseChange, h]), e⟩

end GaussianFoundations.Motives
