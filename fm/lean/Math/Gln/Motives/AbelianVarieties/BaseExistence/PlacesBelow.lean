import Gln.Motives.AbelianVarieties.BaseExistence.SelectedPrimes
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.SubfieldMatrices

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open ShtukaTheory (AlgebraicPrime)
variable {n m : ℕ} {u u' : AlgebraicPrime} {𝔭 : Ideles.Place (layer n)}

abbrev LayerPlace₂ (n : ℕ) := InfinitePlace (layer n) ⊕ Ideles.Place (layer n)

def Above (u : AlgebraicPrime) : LayerPlace₂ n → Prop
  | .inl w => u.p = 0 ∧ ∀ x : layer n, u.abs (algebraMap (layer n) Qbar x) = w x
  | .inr 𝔭 => Lies u 𝔭

def LayerPlace₂.degree : LayerPlace₂ n → ℕ
  | .inl w => w.mult
  | .inr 𝔭 => NumberFieldEmbedding.weight (some 𝔭)

theorem exists_lies (n) (h : u.p.Prime) : ∃ 𝔭 : Ideles.Place (layer n), Lies u 𝔭 :=
  ⟨Weights.Field.placeOf (RingOfIntegers.mapRingHom (algebraMap (layer n) Qbar)) (u.ideal h) h (AlgebraicPrime.p_mem_ideal h), h,
    fun _ => Iff.rfl⟩

theorem Lies.unique {𝔮 : Ideles.Place (layer n)} (h : Lies u 𝔭) (h' : Lies u 𝔮) : 𝔭 = 𝔮 :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h.2 x).trans (h'.2 x).symm)

theorem existsUnique_above (n) (u : AlgebraicPrime) : ∃! s : LayerPlace₂ n, Above u s := by
  rcases u.zero_or_prime with h | h
  · obtain ⟨σ, e⟩ := AlgebraicPrime.exists_complex h
    refine ⟨.inl (.mk (σ.comp (algebraMap (layer n) Qbar))), ⟨h, fun x => e _⟩, ?_⟩
    rintro (w | 𝔮) a
    · exact congrArg Sum.inl (InfinitePlace.ext _ _ fun x => (a.2 x).symm.trans (e _))
    · exact absurd h a.1.ne_zero
  · obtain ⟨𝔭, l⟩ := exists_lies n h
    refine ⟨.inr 𝔭, l, ?_⟩
    rintro (w | 𝔮) a
    · exact absurd a.1 h.ne_zero
    · exact congrArg Sum.inr (Lies.unique a l)

def below (n) (u : AlgebraicPrime) : LayerPlace₂ n := (existsUnique_above n u).exists.choose

theorem below_eq_iff {s} : below n u = s ↔ Above u s :=
  ⟨fun e => e ▸ (existsUnique_above n u).exists.choose_spec, (existsUnique_above n u).unique (existsUnique_above n u).exists.choose_spec⟩

theorem above_below (n) (u : AlgebraicPrime) : Above u (below n u) := below_eq_iff.1 rfl

theorem below_congr (e : u.p = u'.p)
    (a : ∀ y : layer n, u.abs (algebraMap (layer n) Qbar y) = u'.abs (algebraMap (layer n) Qbar y)) : below n u = below n u' := by
  have h := above_below n u'
  rw [below_eq_iff]
  generalize below n u' = s at h
  rcases s with w | 𝔮
  · exact ⟨e.trans h.1, fun x => (a x).trans (h.2 x)⟩
  · exact ⟨e ▸ h.1, fun x => (h.2 x).trans (by rw [a])⟩

theorem Lies.mem_iff (h : Lies u 𝔭) (p : Nat.Primes) : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal ↔ u.p = p := by
  have e : algebraMap (layer n) Qbar ((p.1 : 𝓞 (layer n)) : layer n) = ((p.1 : ℤ) : Qbar) := by simp
  rw [h.2, e, AlgebraicPrime.abs_intCast_lt_iff h.1, Int.natCast_dvd_natCast]
  exact Nat.prime_dvd_prime_iff_eq h.1 p.2

section Abv
variable {K : Type} [Field K] [NumberField K] (𝔮 : Ideles.Place K)

theorem abv_lt_one {a b : AbsoluteValue K ℝ} (le : ∀ x : 𝓞 K, a x ≤ 1) (ha : ∀ x : 𝓞 K, x ∈ 𝔮.asIdeal ↔ a x < 1)
    (hb : ∀ x : 𝓞 K, x ∈ 𝔮.asIdeal ↔ b x < 1) {y : K} (h : a y < 1) : b y < 1 := by
  have key (x : 𝓞 K) : a (y * algebraMap (𝓞 K) K x) < 1 :=
    (a.map_mul _ _).trans_lt ((mul_le_of_le_one_right (a.nonneg _) (le x)).trans_lt h)
  obtain ⟨k, d, e | e⟩ := 𝔮.exists_primeCompl_mul_eq_or_mul_eq y
  · have lt : b (algebraMap (𝓞 K) K k) < 1 := (hb k).1 ((ha k).2 (by have := key d; rwa [e] at this))
    rw [← e, map_mul] at lt
    exact (le_mul_of_one_le_right (b.nonneg _) (not_lt.1 fun c => d.2 ((hb d).2 c))).trans_lt lt
  · exact absurd ((ha d).2 (by have := key k; rwa [e] at this)) d.2

theorem adicAbv_prime {p : ℕ} (hp : p.Prime) (m : (p : 𝓞 K) ∈ 𝔮.asIdeal) :
    NumberField.HeightOneSpectrum.adicAbv K 𝔮 p = (p : ℝ)⁻¹ ^ NumberFieldEmbedding.weight (some 𝔮) := by
  have ne : (p : ℤ) ≠ 0 := mod_cast hp.ne_zero
  have pr : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime ne).2 (Nat.prime_iff_prime_int.1 hp)
  have nb : Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  let v : IsDedekindDomain.HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, pr, nb⟩
  have lo : 𝔮.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(pr.isMaximal nb).eq_of_le (Ideal.comap_ne_top _ 𝔮.isPrime.ne_top)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 (by simpa using m)))⟩
  have : 𝔮.asIdeal.LiesOver v.asIdeal := lo
  have e : (p : K) = algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) (p : ℤ)) := by simp
  have one : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero 𝔮) (WithZero.exp (-1 : ℤ))
      = (Ideal.absNorm 𝔮.asIdeal : NNReal)⁻¹ := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, ← zpow_neg_one]
    rfl
  rw [NumberField.HeightOneSpectrum.adicAbv_def, e, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    ← IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver v 𝔮, v.intValuation_singleton ne rfl, map_pow, one,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal 𝔮.asIdeal v.ne_bot, ← Ideal.pow_inertiaDeg p 𝔮.asIdeal, NumberFieldEmbedding.weight,
    mul_comm, pow_mul]
  simp

end Abv

theorem Lies.abs_eq (h : Lies u 𝔭) (y : layer n) : Spot.abs (some 𝔭) y = u.abs (algebraMap (layer n) Qbar y) ^ NumberFieldEmbedding.weight (some 𝔭) := by
  let a : AbsoluteValue (layer n) ℝ := u.abs.comp (algebraMap (layer n) Qbar).injective
  let b := NumberField.HeightOneSpectrum.adicAbv (layer n) 𝔭
  have N := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭
  have la (x : 𝓞 (layer n)) : a x ≤ 1 := AlgebraicPrime.abs_le_one h.1 (map_isIntegral_int (algebraMap (layer n) Qbar) x.2)
  have lb (x : 𝓞 (layer n)) : b x ≤ 1 := 𝔭.adicAbv_coe_le_one N x
  have ha (x : 𝓞 (layer n)) : x ∈ 𝔭.asIdeal ↔ a x < 1 := h.2 x
  have hb (x : 𝓞 (layer n)) : x ∈ 𝔭.asIdeal ↔ b x < 1 := (𝔭.adicAbv_coe_lt_one_iff N x).symm
  obtain ⟨c, -, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 <| AbsoluteValue.isEquiv_iff_lt_one_iff.2
    fun x => ⟨abv_lt_one 𝔭 la ha hb (y := x), abv_lt_one 𝔭 lb hb ha⟩
  have ap : a u.p = (u.p : ℝ)⁻¹ := (congrArg u.abs (map_natCast (algebraMap (layer n) Qbar) _)).trans (AlgebraicPrime.abs_p h.1)
  have bp : b u.p = (u.p : ℝ)⁻¹ ^ NumberFieldEmbedding.weight (some 𝔭) := adicAbv_prime 𝔭 h.1 ((h.mem_iff ⟨u.p, h.1⟩).2 rfl)
  have ep : a u.p ^ c = b u.p := congrFun e u.p
  rw [ap, bp, ← Real.rpow_natCast] at ep
  obtain rfl := (Real.rpow_right_inj (inv_pos.2 (Nat.cast_pos.2 h.1.pos)) (by simpa using h.1.ne_one)).1 ep
  exact (congrFun e y).symm.trans (Real.rpow_natCast _ _)

theorem below_surjective (n) : Function.Surjective (below n) := by
  rintro (w | 𝔮)
  · have : Algebra.IsAlgebraic (layer n) Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) (layer n)
    let σ : Qbar →+* ℂ := ComplexEmbedding.lift Qbar w.embedding
    exact ⟨⟨0, (NormedField.toAbsoluteValue _).comp σ.injective, .inl ⟨rfl, σ, fun _ => rfl⟩⟩, below_eq_iff.2 ⟨rfl, fun x =>
      (congrArg norm (ComplexEmbedding.lift_algebraMap_apply Qbar w.embedding x)).trans (w.norm_embedding_eq x)⟩⟩
  · obtain ⟨P, e⟩ := NumberFieldEmbedding.under_surjective (algebraMap (layer n) Qbar) 𝔮
    have mem (x : 𝓞 (layer n)) : x ∈ 𝔮.asIdeal ↔ RingOfIntegers.mapRingHom (algebraMap (layer n) Qbar) x ∈ P.asIdeal := by
      rw [← e]; rfl
    have hp := Weights.Field.below_prime 𝔮
    have := P.isPrime
    obtain ⟨v, ev, H⟩ := AlgebraicPrime.exists_of_ideal hp P.asIdeal (by simpa using (mem _).1 (Weights.Field.below_mem 𝔮))
    exact ⟨v, below_eq_iff.2 ⟨ev ▸ hp, fun x => (mem x).trans (H _)⟩⟩

def up (n) : LayerPlace₂ n → AlgebraicPrime := Function.surjInv (below_surjective n)

@[simp] theorem below_up (s : LayerPlace₂ n) : below n (up n s) = s := Function.surjInv_eq _ s

theorem locConst_below (n) : AlgebraicPrime.LocConst (below n) :=
  ⟨⟨(layer n).fixingSubgroup, (layer n).fixingSubgroup_isOpen⟩, fun g hg v =>
    below_congr rfl fun y => congrArg v.abs (g.symm_apply_eq.2 (Eq.symm (hg y)))⟩

theorem p_eq_of_below (e : below n u = below n u') : u.p = u'.p := by
  have h := below_eq_iff.1 e
  have h' := above_below n u'
  generalize below n u' = s at h h'
  rcases s with w | 𝔮
  · exact h.1.trans h'.1.symm
  · exact (Lies.mem_iff h ⟨u'.p, h'.1⟩).1 ((Lies.mem_iff h' ⟨u'.p, h'.1⟩).2 rfl)

theorem abs_eq_of_below (e : below n u = below n u') (y : layer n) : u.abs (algebraMap (layer n) Qbar y) = u'.abs (algebraMap (layer n) Qbar y) := by
  have h := below_eq_iff.1 e
  have h' := above_below n u'
  generalize below n u' = s at h h'
  rcases s with w | 𝔮
  · exact (h.2 y).trans (h'.2 y).symm
  · exact (pow_left_inj₀ (u.abs.nonneg _) (u'.abs.nonneg _) (NumberFieldEmbedding.weight_pos _).ne').1
      ((Lies.abs_eq h y).symm.trans (Lies.abs_eq h' y))

theorem below_eq_of_le (l : n ≤ m) (e : below m u = below m u') : below n u = below n u' :=
  below_congr (p_eq_of_below e) fun y => abs_eq_of_below e (IntermediateField.inclusion (layer_mono l) y)

theorem Lies.iff_divides (l : n ≤ m) {𝔓 : Ideles.Place (layer m)} (h : Lies u 𝔓) : Lies u 𝔭 ↔ Divides l 𝔓 𝔭 := by
  have key (x : 𝓞 (layer n)) : x ∈ 𝔓.asIdeal.comap (RingOfIntegers.mapRingHom (IntermediateField.inclusion (layer_mono l)).toRingHom) ↔
      u.abs (algebraMap (layer n) Qbar x) < 1 := h.2 _
  exact ⟨fun a => Ideal.ext fun x => (key x).trans (a.2 x).symm, fun a => ⟨h.1, fun x => (Ideal.ext_iff.1 a x).symm.trans (key x)⟩⟩

theorem finite_up (n) (S : Finset ℕ) : {s : LayerPlace₂ n | (up n s).p ∈ S}.Finite :=
  ((locConst_below n).finite_image S).subset fun s m => ⟨up n s, m, below_up s⟩

theorem simple_overIdeal (𝔭 : Ideles.Place (layer n)) : AlgebraicPrime.Simple (overIdeal 𝔭) := by
  have iff (v : AlgebraicPrime) : below n v = .inr 𝔭 ↔ Lies v 𝔭 := below_eq_iff
  refine ⟨(locConst_below n).imp fun H h g hg v => ?_, {(up n (.inr 𝔭)).p}, fun v hv => Set.indicator_of_notMem (fun m => hv ?_) _⟩
  · classical
    simp only [overIdeal, Set.indicator_apply, Set.mem_ofPred_eq, ← iff, h g hg v, Pi.one_apply]
  · exact Finset.mem_singleton.2 (p_eq_of_below (((iff v).2 m).trans (below_up _).symm))

end AbelianMotives.BaseExistence₄
