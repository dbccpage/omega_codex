import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.LocalLinearAlgebra
import Gln.GaussianModel.SteinbergForms.Legs.Models.Defs
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.Main
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.ElementaryDivisors
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CompatiblePrimes
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations Maass Theta Heights Filter Topology Matrix NumberField Module
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (weight abs_map_le eventually_factors)
open Abelian (QPlace)
open scoped Kronecker

structure Prime.Has (P : Prime) (Q : QPlace) : Prop where
  p_eq : Q.p = P.p
  mem_iff (x) : x ∈ P.ideal ↔ Q.v x < 1

theorem Prime.exists_has (P : Prime) : ∃ Q, P.Has Q :=
  have := Fact.mk P.p.2
  let ⟨e, h⟩ := SteinbergRankThree.Decomposition.exists_emb_of_prime P.ideal P.mem
  ⟨.ofEmb e P.p (by simpa using (h _).1 P.mem) ∅, rfl, h⟩

@[simps] def turnPlace (γ : GalQ) (Q : QPlace) : QPlace := { Q with v := Q.v.comap (γ.symm : Qbar →+* Qbar), v_lt := by simpa using Q.v_lt }

theorem Prime.Has.smul {P : Prime} {Q} (h : P.Has Q) (γ : GalQ) : (γ • P).Has (turnPlace γ Q) := ⟨h.p_eq, fun x => P.mem_smul.trans (h.mem_iff (γ⁻¹ • x))⟩

variable {F : Type} [Field F] [NumberField F]

theorem Prime.Has.under_eq {P : Prime} {Q} (h : P.Has Q) (j : F →+* Qbar) : P.under j = Ordinary.under Q j :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun _ => h.mem_iff _)

namespace Ordinary

theorem abs_le (Q : QPlace) (j : F →+* Qbar) {x : F} {k : ℕ} (h : Q.v (j x) ≤ Q.v Q.p ^ k) :
    Spot.abs (some (under Q j)) x ≤ .exp (k * -(weight (some (under Q j)) * Real.log Q.p)) := by
  have z : (Q.p : F) ^ k ≠ 0 := by simp [Q.prime.ne_zero]
  obtain ⟨a, b, n, e⟩ := exists_fraction Q j (x := x / Q.p ^ k) (by simpa using div_le_one_of_le₀ h zero_le)
  have m : (Q.p : 𝓞 F) ∈ (under Q j).asIdeal := by simpa [mem_under] using Q.v_lt
  generalize under Q j = v at n m
  have one : HeightOneSpectrum.adicAbv F v (x / Q.p ^ k) ≤ 1 := by
    have := FinitePlace.norm_le_one F v a
    rwa [← RingOfIntegers.coe_eq_algebraMap, ← e, map_mul, norm_mul, (FinitePlace.norm_eq_one_iff_notMem F v b).2 n, mul_one, FinitePlace.norm_embedding] at this
  have two : HeightOneSpectrum.adicAbv F v Q.p ≤ .exp (-(weight (some v) * Real.log Q.p)) := by
    refine (le_of_eq_of_le (by simp [Spot.abs]) (abs_map_le (Rat.castHom F) (some v) (x := Q.p) (c := -Real.log Q.p) ?_)).trans_eq ?_
    swap; · simp [show weight (some (Motives.Fields.NumberFieldEmbedding.under (Rat.castHom F) v)) = 1 from
      le_antisymm (by simpa using Motives.Fields.NumberFieldEmbedding.weight_le (K := ℚ) _) (Motives.Fields.NumberFieldEmbedding.weight_pos _)]
    have m : (Q.p : 𝓞 ℚ) ∈ (Motives.Fields.NumberFieldEmbedding.under (Rat.castHom F) v).asIdeal := Ideal.mem_comap.2 (by rwa [map_natCast])
    rw [Option.map_some]; generalize Motives.Fields.NumberFieldEmbedding.under (Rat.castHom F) v = u at m
    have l : u.valuation ℚ Q.p ≤ .exp (-(1 : ℕ)) := by
      rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), u.valuation_of_algebraMap, u.intValuation_le_pow_iff_mem]; simpa
    have le : Q.p ≤ u.asIdeal.absNorm := by
      have := u.asIdeal.finiteQuotientOfFreeOfNeBot u.ne_bot
      rw [← addOrderOf_eq_prime (x := (1 : 𝓞 ℚ ⧸ u.asIdeal)) (p := Q.p) (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m) one_ne_zero]
      exact addOrderOf_le_card
    have p : (0 : ℝ) < Q.p := mod_cast Q.prime.pos
    rw [Spot.abs, HeightOneSpectrum.adicAbv_def, Real.exp_neg, Real.exp_log p]
    grw [(WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal u)).monotone l, le]
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]; change (((u.asIdeal.absNorm : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) ≤ _; simp
  grw [Spot.abs, ← div_mul_cancel₀ x z, map_mul, one, one_mul, map_pow, two, Real.exp_nat_mul]

variable {τ : Scale} {ι κ μ : τ → Type} {K K' : Finset Qbar} {c c' : ℝ}

def Whole (K : Finset Qbar) (c : ℝ) (a : ∀ i, Matrix (κ i) (ι i) Qbar) : Prop :=
  ∀ᶠ i in τ.𝒰, ∀ u v, a i u v ∈ fieldIntegers K ∧ ∀ e : Qbar →+* ℂ, ‖e (a i u v)‖ ≤ Real.exp (c * τ.N i)

open Classical in
theorem map_mem_fld (σ : Qbar →+* Qbar) {x} (h : x ∈ fld K) : σ x ∈ fld (K.image σ) := by rw [fld, Finset.coe_image, ← RingHom.map_field_closure]; exact ⟨x, h, rfl⟩

namespace Whole
variable {a : ∀ i, Matrix (κ i) (ι i) Qbar} (h : Whole K c a)
include h

theorem adm : Adm a := .of_integral one_pos (Eventually.mono h fun _ h u v => ⟨(h u v).1.1, by simpa using (mem_fieldIntegers.1 (h u v).1).2, (h u v).2⟩)

theorem mono (k : K ⊆ K') (l : c ≤ c') : Whole K' c' a := Eventually.mono h fun _ h u v => ⟨integers_mono₅ k (h u v).1, fun e => by grw [(h u v).2, l]⟩

open Classical in
theorem map (σ : Qbar →+* Qbar) : Whole (K.image σ) c fun i => (a i).map σ := Eventually.mono h fun _ h u v =>
  ⟨⟨map_mem_fld σ (h u v).1.1, (mem_fieldIntegers.1 (h u v).1).2.map_of_comp_eq (.id _) σ (RingHom.ext_int ..)⟩, fun e => (h u v).2 (e.comp σ)⟩

theorem copies [∀ i, DecidableEq (μ i)] : Whole K c fun i => a i ⊗ₖ (1 : Matrix (μ i) (μ i) Qbar) :=
  Eventually.mono h fun _ h ⟨u, s⟩ ⟨v, t⟩ => by by_cases e : s = t <;> simp [e, h, Real.exp_nonneg]

end Whole

variable {L : Lin} [World L] {W : AllFields τ L} {R : Chart ι} {a b : ∀ i, Matrix (ι i) (ι i) Qbar} {f g : L.Map Unit Unit}

variable (W R a f) in
def Acts : Prop := ∀ᶠ n in atTop, ∃ b : ∀ i, Matrix (ι i) (ι i) (layer n), Adic.Admissible b ∧ (∀ᶠ i in τ.𝒰, a i = (b i).map (algebraMap _ Qbar)) ∧
  (W.wide (algebraMap (layer n) Qbar)).act (R.kernel b) = f

theorem acts (j : F →+* Qbar) {b : ∀ i, Matrix (ι i) (ι i) F} (h : Adic.Admissible b) (e : ∀ᶠ i in τ.𝒰, a i = (b i).map j) :
    Acts W R a ((W.wide j).act (R.kernel b)) := by
  filter_upwards [eventually_factors j]
  rintro n ⟨f, rfl⟩
  exact ⟨_, h.map f, e, W.extends_wide _ f R h⟩

theorem Acts.on (h : Acts W R a f) : On R.sites f.graph := by obtain ⟨_, _, m, -, rfl⟩ := h.exists; exact Matrices.on_act _ R m

theorem Whole.below (h : Whole K c a) (p : 0 ≤ c) {j : F →+* Qbar} {b : ∀ i, Matrix (ι i) (ι i) F} (e : ∀ᶠ i in τ.𝒰, a i = (b i).map j) :
    Adic.Below b (.single none (finrank ℚ F * c)) := by
  refine .of_isIntegral ?_
  let _ := j.toAlgebra
  have : Algebra.IsAlgebraic F Qbar := .tower_top (K := ℚ) F
  filter_upwards [h, e] with i h e u v
  obtain ⟨m, l⟩ := e ▸ h u v
  refine ⟨(isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by convert! (mem_fieldIntegers.1 m).2), (canonicalEmbedding.norm_le_iff ..).2 fun σ => ?_⟩
  exact congr(‖$(ComplexEmbedding.lift_comp_algebraMap Qbar σ) (b i u v)‖).ge.trans (l (ComplexEmbedding.lift Qbar σ))

theorem Acts.ht_le (h : Acts W R a f) (w : Whole K c a) (p : 0 ≤ c) : Bdl f.graph ∧ ht f.graph ≤ c := by
  obtain ⟨n, b, m, e, rfl⟩ := h.exists
  have : 0 < finrank ℚ (layer n) := finrank_pos
  refine ⟨Wide.bdl_graph _ R m, (Wide.ht_graph_le _ R m (w.below p e).sizeLe (Finsupp.single_nonneg.2 (by positivity))).trans_eq ?_⟩
  rw [Finsupp.sum_single_index rfl, W.unit_wide]; field

theorem Acts.congruent {P : Prime} {Q} (has : P.Has Q) (h : Acts W R a f) (k : Acts W R b g) (x : Whole K c a) (y : Whole K' c' b) {Δ : ℝ} (pos : 0 < Δ)
    (near : ∀ᶠ i in τ.𝒰, ∀ u v, Q.v (a i u v - b i u v) ≤ Q.v Q.p ^ ⌊Δ * τ.N i⌋₊) : Congruent W P (Δ * Real.log P.p) f.graph g.graph := by
  classical
  obtain ⟨n, ⟨a, ma, ea, rfl⟩, b, mb, eb, rfl⟩ := (Eventually.and h k).exists
  refine ⟨Wide.bdl_graph _ R ma, Wide.bdl_graph _ R mb, n, ?_⟩
  obtain ⟨C, C0, l, l'⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop c).and (eventually_ge_atTop c'))).exists
  have x := ((x.mono le_rfl l).below C0 ea).sizeLe
  have y := ((y.mono le_rfl l').below C0 eb).sizeLe
  rw [AllFields.splitting_part, AllFields.part, has.under_eq, ← has.p_eq, smul_smul]
  generalize algebraMap (layer n) Qbar = j at ea eb
  have log : 0 < Real.log Q.p := Real.log_pos (mod_cast Q.prime.one_lt)
  have w := Adic.weight_cast_pos (some (under Q j))
  set t := Δ * Real.log Q.p * weight (some (under Q j))
  have z : Adic.SizeLe (fun i => a i - b i) (.single none (finrank ℚ (layer n) * C) - .single (some (under Q j)) t) := fun v r l => by
    obtain rfl | e := eq_or_ne v (some (under Q j))
    swap; · exact x.sub y v r (by simpa [e.symm, -Finsupp.single_mul] using l)
    have l : 0 < r + t := by simpa [neg_lt_iff_pos_add, -Finsupp.single_mul] using l
    filter_upwards [near, ea, eb, ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop l).eventually_ge_atTop
      (weight (some (under Q j)) * Real.log Q.p)] with i h ea eb large u u'
    refine (abs_le Q j (k := ⌊Δ * τ.N i⌋₊) (by simpa [ea, eb] using h u u')).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Δ * τ.N i)).le (mul_pos w log).le
    simp only [Function.comp, t] at large; linarith
  generalize W.wide j = 𝓦
  have mor {a D} (m : Adic.Admissible a) (s : Adic.SizeLe a D) : (𝓦.act (R.kernel a)).Mor 0 fun _ => 𝓦.divisor D :=
    Lin.Map.mor_iff.2 ⟨𝓦.bdl_graph R m, by simpa [Degrees.ht_top, Pi.zero_def] using (𝓦.deg_graph R m s).ge⟩
  have t0 : 0 < t := by positivity
  have u0 : (0 : Spot (layer n) →₀ ℝ) ≤ .single none (finrank ℚ (layer n) * C) := Finsupp.single_nonneg.2 (by positivity)
  rw [← Finsupp.linearCombination_single ℝ (v := 𝓦.div)]
  have p : PosDiv (𝓦.divisor (.single (some (under Q j)) t)) := ⟨𝓦.divisor_nonneg (by simpa using t0.le), by rw [Wide.divisorDegree_divisor_eq_sum_mul_unit]; simpa [𝓦.unit_pos]⟩
  have d : 𝓦.divisor (.single none (finrank ℚ (layer n) * C)) ⊓ 𝓦.divisor (.single (some (under Q j)) t) = 0 := by
    rw [← Wide.divisor_inf, ← 𝓦.divisor.map_zero]; congr 1; ext (_ | v) <;> simp [Finsupp.single_apply, -Finsupp.single_mul] <;> positivity
  have neg (_ : Unit) := neg_nonpos.2 (𝓦.divisor_nonneg u0)
  have r := (mor mb y).reduces d neg fun _ => le_rfl
  have s := r.add ((mor (ma.sub mb) z).reduces_zero d neg (fun _ => (map_sub ..).le) p)
  rw [distAt_eq p, dist_le_zero]
  have s := s.rel_iff (R := (𝓦.act (R.kernel a)).graph) fun _ _ => by simp [Matrices.act_sub _ R ma mb]
  simp [le_antisymm_iff, Lin.Sub.rel_le_iff, s, r.rel_iff fun _ _ => Lin.Map.rel_graph, -Finsupp.linearCombination_single]

theorem Acts.copies [∀ i, DecidableEq (κ i)] (h : Acts W R a f) {R' : Chart κ} (full : IsFull W R') (d) : Acts W (R.tens R' d) (fun i => a i ⊗ₖ 1) f := by
  filter_upwards [h]
  rintro n ⟨b, m, e, rfl⟩
  refine ⟨fun i => b i ⊗ₖ 1, m.kronecker .one, e.mono fun i e => ?_, ?_⟩
  · ext ⟨u, s⟩ ⟨v, t⟩; by_cases h : s = t <;> simp [e, h]
  have := W.extends_rat (algebraMap (layer n) Qbar) (Rat.castHom _) R' .one
  simp only [Matrix.map_one _ (Rat.castHom (layer n)).map_zero (map_one _)] at this
  rw [Matrices.act_tens _ R R' d m .one, this, full, mul_one]

variable [∀ i, DecidableEq (ι i)]

theorem isFull_tens [∀ i, DecidableEq (κ i)] {R' : Chart κ} (h : IsFull W R) (k : IsFull W R') (d) : IsFull W (R.tens R' d) := by
  simpa [IsFull, show _ = _ from h, show _ = _ from k] using W.rat.act_tens R R' d .one .one

theorem exists_acts [HasAdic W] [∀ i, Fintype (ι i)] (full : IsFull W R) (γ : Qbar →+* Qbar) (h : Adm a) :
    ∃ f, Acts W R (fun i => (a i).map γ) f ∧ f.graph.comap .inl = admissibleCommonKer W γ R fun i => LinearMap.ker (a i).mulVecLin := by
  obtain ⟨F, _, _, j, b, m, e⟩ := h
  refine ⟨_, acts (γ.comp j) m (e.mono fun _ e => by rw [e]; rfl), ?_⟩
  rw [full.admissibleCommonKer_eq j m (e.mono fun _ e => by rw [e])]; ext; simp [Lin.Map.mem_graph]; rfl

end SteinbergForms.Legs.Ordinary
