import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open IsLocalRing Polynomial

namespace NormFunctor.FiniteDomainLocality

theorem pow_idem {A : Type} [Monoid A] [Finite A] (a : A) : ∃ n, n ≠ 0 ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨p, q, hpq, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hpq.symm)
  obtain ⟨c, rfl⟩ : ∃ c, q = p + (c + 1) := ⟨q - p - 1, by omega⟩
  have h1 : ∀ i, a ^ (p + i) = a ^ (p + i + (c + 1)) := fun i => by
    have e' : a ^ p = a ^ (p + (c + 1)) := e
    rw [pow_add, e', ← pow_add]
    congr 1
    omega
  have h2 : ∀ t i, a ^ (p + i) = a ^ (p + i + t * (c + 1)) := fun t i => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [ih, show p + i + (t + 1) * (c + 1) = p + (i + t * (c + 1)) + (c + 1) by ring, ← h1, ← add_assoc]
  refine ⟨(p + 1) * (c + 1), by positivity, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, (p + 1) * (c + 1) = p + i := ⟨(p + 1) * (c + 1) - p, by nlinarith [Nat.sub_add_cancel (show p ≤ (p + 1) * (c + 1) by nlinarith)]⟩
  change _ * _ = _
  rw [← pow_add]
  conv_rhs => rw [hi, h2 (p + 1) i, ← hi]

variable {S Q : Type} [CommRing S] [CommRing Q]

theorem map_gen (φ : S →+* Q) {r : ℕ} (g : Fin r → Q) (hg : ∀ q, ∃ b : Fin r → S, q = ∑ i, φ (b i) * g i)
    (J : Ideal S) {x : Q} (hx : x ∈ J.map φ) : ∃ a : Fin r → S, (∀ i, a i ∈ J) ∧ x = ∑ i, φ (a i) * g i := by
  let _ := φ.toAlgebra
  have ht : Submodule.span S (Set.range g) = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨b, rfl⟩ := hg q
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (b i) (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : x ∈ J • (⊤ : Submodule S Q) := by
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [← ht, Submodule.mem_ideal_smul_span_iff_exists_sum] at h1
  obtain ⟨a, ha, rfl⟩ := h1
  refine ⟨a, ha, ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem prec_fin {I : Ideal S} [IsPrecomplete I S] (φ : S →+* Q) {r : ℕ} (g : Fin r → Q)
    (hg : ∀ q, ∃ b : Fin r → S, q = ∑ i, φ (b i) * g i) : IsPrecomplete (I.map φ) Q := LocalLiftingRing.prec_of fun f hf => by
  have h1 : ∀ n, ∃ a : Fin r → S, (∀ i, a i ∈ I ^ n) ∧ f n - f (n + 1) = ∑ i, φ (a i) * g i := fun n =>
    map_gen φ g hg _ (by
      rw [Ideal.map_pow]
      exact hf n (n + 1) n.le_succ)
  choose a ha ha' using h1
  let G : ℕ → Fin r → S := fun n i => ∑ k ∈ Finset.range n, a k i
  have hG : ∀ n, f n = f 0 - ∑ i, φ (G n i) * g i := fun n => by
    induction n with
    | zero => simp [G]
    | succ n ih =>
      have e := ha' n
      simp only [G, Finset.sum_range_succ, map_add, add_mul, Finset.sum_add_distrib] at ih ⊢
      rw [← e, ← sub_sub, ← ih]
      ring
  have h2 : ∀ i, ∃ L, ∀ n, G n i - L ∈ I ^ n := fun i =>
    LocalLiftingRing.prec_ex (I := I) (fun n => G n i) (LocalLiftingRing.cauchy_of fun n => by
      simpa [G, Finset.sum_range_succ] using ha n i)
  choose L hL using h2
  refine ⟨f 0 - ∑ i, φ (L i) * g i, fun N => ⟨N, le_rfl, ?_⟩⟩
  have e : f N - (f 0 - ∑ i, φ (L i) * g i) = -∑ i, φ (G N i - L i) * g i := by
    conv_lhs => rw [hG N]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e, ← Ideal.map_pow]
  exact neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hL i N)))

theorem unit_or [IsDomain Q] (I : Ideal Q) [IsAdicComplete I Q] [Finite (Q ⧸ I)] (f : Q) :
    IsUnit f ∨ ∃ n, f ^ n ∈ I := by
  obtain ⟨n, hn, hi⟩ := pow_idem (Ideal.Quotient.mk I f)
  have hi' : Ideal.Quotient.mk I (f ^ n) * Ideal.Quotient.mk I (f ^ n) = Ideal.Quotient.mk I (f ^ n) := by
    rw [map_pow]
    exact hi
  have hm : (X ^ 2 - X : Q[X]).Monic := by
    have := monic_X_pow_add (R := Q) (n := 2) (p := -X) (by simp [degree_neg, degree_X])
    simpa [sub_eq_add_neg] using this
  have h0 : (X ^ 2 - X : Q[X]).eval (f ^ n) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [eval_sub, eval_pow, eval_X, map_sub, map_pow (Ideal.Quotient.mk I) (f ^ n) 2]
    rw [sq, hi', sub_self]
  have hu : IsUnit (Ideal.Quotient.mk I ((X ^ 2 - X : Q[X]).derivative.eval (f ^ n))) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (2 * f ^ n - 1)) ?_
    have e : (X ^ 2 - X : Q[X]).derivative.eval (f ^ n) = 2 * f ^ n - 1 := by
      simp
      exact Or.inl one_add_one_eq_two
    rw [e, ← map_mul, show (2 * f ^ n - 1) * (2 * f ^ n - 1) = 4 * (f ^ n * f ^ n - f ^ n) + 1 by ring,
      map_add, map_mul, map_sub, map_mul, hi', sub_self, mul_zero, zero_add, map_one]
  obtain ⟨e, he, hd⟩ := HenselianRing.is_henselian (I := I) _ hm _ h0 hu
  have he' : e * (e - 1) = 0 := by
    have : (X ^ 2 - X : Q[X]).eval e = 0 := he
    simp only [eval_sub, eval_pow, eval_X] at this
    linear_combination this
  rcases mul_eq_zero.1 he' with rfl | h1
  · right
    exact ⟨n, by simpa using neg_mem hd⟩
  · left
    have e1 : e = 1 := sub_eq_zero.1 h1
    have hj := HenselianRing.jac (R := Q) (I := I)
    have h2 : f ^ n - 1 ∈ Ideal.jacobson ⊥ := hj (by
      rw [e1] at hd
      simpa using neg_mem hd)
    have h3 := (Ideal.mem_jacobson_bot.1 h2) 1
    simp only [mul_one, sub_add_cancel] at h3
    exact (isUnit_pow_iff hn).1 h3

theorem fin_loc [IsLocalRing S] [IsNoetherianRing S] [IsDomain Q] [IsPrecomplete (maximalIdeal S) S]
    [Finite (S ⧸ maximalIdeal S)] (φ : S →+* Q) (hφ : φ.Finite) (M : Ideal Q) [M.IsPrime]
    (hM : (maximalIdeal S).map φ ≤ M) :
    IsNoetherianRing Q ∧ ∃ _ : IsLocalRing Q, maximalIdeal Q = M ∧ IsAdicComplete (maximalIdeal Q) Q := by
  let _ := φ.toAlgebra
  have : Module.Finite S Q := hφ
  have hno : IsNoetherianRing Q := IsNoetherianRing.of_finite S Q
  obtain ⟨r, g, hs⟩ := Module.Finite.exists_fin (R := S) (M := Q)
  have hg : ∀ q, ∃ b : Fin r → S, q = ∑ i, φ (b i) * g i := fun q => by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hs ▸ Submodule.mem_top (x := q))
    exact ⟨b, hb.symm⟩
  set I := (maximalIdeal S).map φ with hI
  have hne : I ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hM
  have : IsPrecomplete I Q := prec_fin φ g hg
  have : IsHausdorff I Q := .of_isDomain _ hne
  have : IsAdicComplete I Q := {}
  have hle : maximalIdeal S ≤ I.comap φ := Ideal.map_le_iff_le_comap.1 le_rfl
  have : Finite (Q ⧸ I) := by
    refine Finite.of_surjective (fun c : Fin r → S ⧸ maximalIdeal S =>
      ∑ i, Ideal.quotientMap I φ hle (c i) * Ideal.Quotient.mk I (g i)) fun q => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := hg q
    refine ⟨fun i => Ideal.Quotient.mk _ (b i), ?_⟩
    simp [map_sum]
  have hnu : ∀ f, f ∉ M → IsUnit f := fun f hf => (unit_or I f).resolve_right fun ⟨n, hn⟩ =>
    hf (Ideal.IsPrime.mem_of_pow_mem ‹_› n (hM hn))
  have hmu : ∀ f, f ∈ nonunits Q ↔ f ∈ M := fun f =>
    ⟨fun h => by_contra fun h1 => h (hnu f h1),
      fun h hu => Ideal.IsPrime.ne_top ‹_› (M.eq_top_of_isUnit_mem h hu)⟩
  have hl : IsLocalRing Q := .of_nonunits_add fun a b ha hb =>
    (hmu _).2 (add_mem ((hmu a).1 ha) ((hmu b).1 hb))
  have hmax : maximalIdeal Q = M := Ideal.ext hmu
  refine ⟨hno, hl, hmax, ?_⟩
  rw [hmax]
  have hr : M ≤ I.radical := fun f hf => by
    rcases unit_or I f with h | h
    · exact absurd h ((hmu f).2 hf)
    · exact h
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (isNoetherian_def.1 hno M)
  have : IsPrecomplete M Q := LocalLiftingRing.prec_cof (J := I) k ((Ideal.pow_le_pow_right k.le_succ).trans hk) hM
  have : IsHausdorff M Q := .of_isDomain _ (Ideal.IsPrime.ne_top ‹_›)
  exact {}

end NormFunctor.FiniteDomainLocality
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation
open DerivedPatching (cc)

namespace NormFunctor.CompleteLocalFiniteDomain

theorem fin_fibre {O S Q : Type} [CommRing O] [CommRing S] [CommRing Q] [Algebra O Q] (φ : S →+* Q) (c : S →+* O)
    (K : Ideal Q) {r : ℕ} (g : Fin r → Q) (hg : ∀ q, ∃ b : Fin r → S, q = ∑ i, φ (b i) * g i)
    (hK : ∀ b, φ b - algebraMap O Q (c b) ∈ K) : Module.Finite O (Q ⧸ K) := by
  refine ⟨?_⟩
  have e : Submodule.span O (Set.range fun i => (Ideal.Quotient.mk K (g i) : Q ⧸ K)) = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := hg q
    have h1 : Ideal.Quotient.mk K (∑ i, φ (b i) * g i) = ∑ i, c (b i) • Ideal.Quotient.mk K (g i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      congr 1
      exact Ideal.Quotient.eq.2 (hK (b i))
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← e]
  exact Submodule.fg_span (Set.finite_range _)

variable {l : ℕ} [Fact l.Prime]

theorem fin_res (E : Cf l) (h : ℕ) (fd : FiniteDimensional ℚ_[l] E) :
    Finite (PS E h ⧸ maximalIdeal (PS E h)) := by
  have := (LocalLiftingRing.oEx l E fd).1
  choose o ho using fun t : (rs E).range => t.2
  refine Finite.of_surjective (fun t => Ideal.Quotient.mk (maximalIdeal (PS E h)) (MvPowerSeries.C (o t))) fun q => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨⟨rs E (MvPowerSeries.constantCoeff a), ⟨_, rfl⟩⟩, Ideal.Quotient.eq.2 ?_⟩
  refine LocalLiftingRing.A.mem_max.2 (LocalLiftingRing.mem_lam.2 (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 ?_))
  have e := ho ⟨rs E (MvPowerSeries.constantCoeff a), ⟨_, rfl⟩⟩
  rw [map_sub, map_sub, MvPowerSeries.constantCoeff_C, e]
  exact sub_self _

theorem complete_noetherian_local_of_finite_domain_aux : NormFunctor.C.FiniteDomainCompleteLocal := by
  intro l _ E h P _ σ x y fd hx hf hle hy
  have hnS : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have hcS : IsAdicComplete (maximalIdeal (PS E h)) (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
  have := NormFunctor.CompleteLocalFiniteDomain.fin_res E h fd
  have : IsDomain (P ⧸ x) := Ideal.Quotient.isDomain x
  let y' : P ⧸ x →+* OE E := Ideal.Quotient.lift x y fun a ha => hle ha
  let φ : PS E h →+* P ⧸ x := (Ideal.Quotient.mk x).comp σ
  have hy' : ∀ a, y' (φ a) = cc E h a := fun a => (Ideal.Quotient.lift_mk _ _ _).trans (hy a)
  let M : Ideal (P ⧸ x) := (maximalIdeal (OE E)).comap y'
  have hM : (maximalIdeal (PS E h)).map φ ≤ M := Ideal.map_le_iff_le_comap.2 fun a ha => by
    change y' (φ a) ∈ maximalIdeal (OE E)
    rw [hy']
    exact LocalLiftingRing.A.mem_max.1 ha
  obtain ⟨hno, hl, hmax, hcomp⟩ := NormFunctor.FiniteDomainLocality.fin_loc φ hf M hM
  let alg : Algebra (OE E) (P ⧸ x) := (φ.comp MvPowerSeries.C).toAlgebra
  have hc : ∀ o : OE E, cc E h (MvPowerSeries.C o) = o := fun o => by simp [cc]
  have hal : ∀ o : OE E, y' (algebraMap (OE E) (P ⧸ x) o) = o := fun o => (hy' _).trans (hc o)
  let B : CompleteNoetherianLocalAlgebra E :=
    { R := P ⧸ x
      complete := hcomp
      lam := fun o ho => by
        rw [hmax]
        change y' (algebraMap (OE E) (P ⧸ x) o) ∈ maximalIdeal (OE E)
        rw [hal]
        exact LocalLiftingRing.mem_lam.2 ho
      res := fun r => ⟨y' r, by
        rw [hmax]
        change y' (r - algebraMap (OE E) (P ⧸ x) (y' r)) ∈ maximalIdeal (OE E)
        rw [map_sub, hal, sub_self]
        exact zero_mem _⟩ }
  let ya : B.R →ₐ[OE E] OE E := { y' with commutes' := hal }
  let _ := φ.toAlgebra
  have : Module.Finite (PS E h) (P ⧸ x) := hf
  obtain ⟨r, g, hs⟩ := Module.Finite.exists_fin (R := PS E h) (M := P ⧸ x)
  have hg : ∀ q, ∃ b : Fin r → PS E h, q = ∑ i, φ (b i) * g i := fun q => by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (PS E h)).1 (hs ▸ Submodule.mem_top (x := q))
    exact ⟨b, hb.symm⟩
  refine ⟨B, Ideal.Quotient.mk x, ya, Ideal.Quotient.mk_surjective, Ideal.mk_ker, fun _ => rfl,
    fun f => Ideal.Quotient.lift_mk _ _ _, ?_⟩
  refine NormFunctor.CompleteLocalFiniteDomain.fin_fibre (Q := P ⧸ x) φ (cc E h) _ g hg fun b => ?_
  have h1 : b - MvPowerSeries.C (cc E h b) ∈ Ideal.ofList (List.ofFn
      (MvPowerSeries.X : Fin h → MvPowerSeries (Fin h) (OE E))) := by
    rw [DerivedPatching.GradedMatrixComplexes.span_X_eq_ker_constantCoeff₂]
    simp [RingHom.mem_ker, cc]
  have h2 : Ideal.ofList (List.ofFn (MvPowerSeries.X : Fin h → MvPowerSeries (Fin h) (OE E))) ≤
      (Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))).comap φ := Ideal.span_le.2 fun t ht => by
    obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 ht
    exact Ideal.subset_span ⟨c, rfl⟩
  have h3 := h2 h1
  rw [Ideal.mem_comap, map_sub] at h3
  exact h3

end NormFunctor.CompleteLocalFiniteDomain
end
