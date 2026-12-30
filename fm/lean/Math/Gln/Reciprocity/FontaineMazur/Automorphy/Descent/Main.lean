import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Rational
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Hypothesis
import Gln.Reciprocity.FontaineMazur.Automorphy.Hypotheses
import Gln.Reciprocity.FontaineMazur.Automorphy.Descent.Transfer
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.UnramifiedPrime

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]

namespace Descent

variable {σ : PadicAlgCl ℓ →+* ℂ} {w n r : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {a : ℕ → Fin n → ℂ} {E : CharactersWithLocalConditions.Fld} [NumberField E]
  {π : RamanujanSelberg.Form ℚ} {v : Place ℚ}

theorem satake_eq_nsmul (h : IsRational σ w τ (ofFn a)) {B : Fin r → RamanujanSelberg.Form E} (hB : IsBaseChange π B)
    (same : ∀ i, satake (B i) =ᶠ[cofinite] baseChange E (ofFn a)) (sat : RamanujanSelberg.Sat v π.φ (satake π v))
    (regular : IsRegular (sums (ofFn a)) v.residueChar) (split : ∀ u : Place E, u.residueChar = v.residueChar → residueDegree u = 1) :
    satake π v = r • ofFn a v.residueChar := by
  have hp := v.residueChar_prime
  have above (u : Place E) (e : u.residueChar = v.residueChar) := hB.sat u (satake π v) (by rwa [under_eq_iff.2 e])
  refine Linear.eq_of_powerSums fun j => ?_
  rw [Multiset.map_nsmul, Multiset.sum_nsmul]
  rcases j with _ | j
  · have rank (i) : (B i).n = n := by
      obtain ⟨u, k, e⟩ := exists_place ((eventually_sat (hB.tempered i)).and (same i))
      simpa [e, baseChange, ofFn] using k.1.1.symm
    simp only [pow_zero, Multiset.map_const', sat.1, ← hB.rank, rank]
    simp [ofFn]
  have plain (Z : System E) : fieldSums Z v.residueChar (j + 1) = ∑ u ∈ primesAbove E {v.residueChar}, ((Z u).map (· ^ (j + 1))).sum :=
    Finset.sum_congr rfl fun u hu => by simp [powerSum, split u (mem_primesAbove_singleton.1 hu)]
  have one (i) : ∑ u ∈ primesAbove E {v.residueChar}, ((satake (B i) u).map (· ^ (j + 1))).sum =
      (primesAbove E {v.residueChar}).card • sums (ofFn a) v.residueChar (j + 1) := by
    obtain ⟨complete, zeta, eq⟩ := h.terms_baseChange E (same i) .rfl
    obtain ⟨R, Z, m, bounded, e, continues⟩ := h.obeysRiemann E
    rw [← plain, ← terms_eq_of_sat (B i) ((eventually_sat (hB.tempered i)).mono fun _ k => k.1) (fun u e => (above u e).1 i)
      ⟨R, Z, m, bounded, e.trans (same i).symm, continues⟩ complete hp, eq _ hp regular, terms_zeta zeta hp, plain]
    simp [mul_comm]
  have all : ∀ u ∈ primesAbove E {v.residueChar}, ∑ i, ((satake (B i) u).map (· ^ (j + 1))).sum = ((satake π v).map (· ^ (j + 1))).sum := by
    intro u hu
    rw [mem_primesAbove_singleton] at hu
    refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ (j + 1)))) (fun i => satake (B i) u) _).symm.trans ?_
    simp [(above u hu).2, split u hu]
  obtain ⟨u, hu⟩ := exists_residueChar_eq E v.residueChar
  refine nsmul_right_injective (Finset.card_ne_zero_of_mem (mem_primesAbove_singleton.2 hu)) ((Finset.sum_eq_card_nsmul all).symm.trans ?_)
  rw [Finset.sum_comm, Finset.sum_eq_card_nsmul fun i _ => one i, Finset.card_fin, smul_comm]
  rfl

theorem exists_constituents [Borrowed] [IsCMField E] [IsAbelianGalois ℚ E] (h : IsRational σ w τ (ofFn a)) (hn : 0 < n)
    (unit : ∀ p i, ‖a p i‖ = 1) (cusp : IsCuspidal fun (u : Place E) i => a u.residueChar i ^ residueDegree u) :
    ∃ (r : ℕ) (f : Fin r → RamanujanSelberg.Form ℚ), (∀ i, (f i).IsTemperedAtAlmostAllPlaces) ∧
      (∀ᶠ v in cofinite, ∑ i, trace (f i) v = fieldSums (baseChange E (ofFn a)) v.residueChar 1) ∧
      ∀ (π : RamanujanSelberg.Form ℚ) i, π.IsTemperedAtAlmostAllPlaces → satake π =ᶠ[cofinite] satake (f i) →
        ∃ (m : ℕ) (B : Fin m → RamanujanSelberg.Form E), IsBaseChange π B ∧ ∀ k, satake (B k) =ᶠ[cofinite] baseChange E (ofFn a) := by
  obtain ⟨induction, change⟩ := Borrowed.abelian E
  obtain ⟨g, sat⟩ : ∃ g : RamanujanSelberg.Form E, ∀ᶠ u in cofinite, RamanujanSelberg.Sat u g.φ (baseChange E (ofFn a) u) :=
    let ⟨φ, hφ, sat⟩ := cusp
    ⟨⟨n, hn, φ, hφ⟩, sat.mono fun u k => by rwa [baseChange, ofFn, Multiset.map_map]⟩
  have unit' : ∀ u, ∀ z ∈ baseChange E (ofFn a) u, ‖z‖ = 1 := by simp [baseChange, ofFn, unit]
  obtain ⟨r, f, tempered, sum⟩ := exists_induction induction g sat unit'
  refine ⟨r, f, tempered, sum, fun π i hπ same => ?_⟩
  obtain ⟨m, B, hB⟩ := exists_isBaseChange change hπ
  refine ⟨m, B, hB, fun k => ?_⟩
  obtain ⟨c, -, inner, eq⟩ := exists_hasInner (g := g) (hB.tempered k) (sat.mono fun u k => ⟨_, k, unit' u⟩)
  refine (eq ?_).trans (sat.mono fun _ => satake_eq)
  rintro rfl
  choose _ _ bc using fun i => exists_isBaseChange change (tempered i)
  choose c nonneg innerDegreeSum _ using fun i => (bc i).exists_hasInner (tempered i) (hB.tempered k)
  obtain ⟨c', -, inner', pos⟩ := hB.exists_hasInner hπ (hB.tempered k)
  obtain ⟨d, hd⟩ := exists_fieldSums_eq (E := E) Ω (ofFn a)
  have h1 : HasInner (trace (B k)) (fun u => trace (f i) (u.under (𝓞 ℚ))) c' :=
    inner'.congr ((tendsto_under.eventually same).mono fun _ e _ => congrArg Multiset.sum e)
  have h2 : HasInner (trace (B k)) (fun u => d * trace g u) (∑ i, c i) := (HasInner.sum innerDegreeSum).congr <| by
    filter_upwards [tendsto_under.eventually sum, hd, sat] with u e₁ e₂ e₃ one
    rw [e₁, u.residueChar_under, e₂ one, trace, satake_eq e₃]
  linarith [pos k rfl, PrimeMean.unique h1 (innerDegreeSum i), PrimeMean.unique h2 (inner.const_mul d),
    Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ i)]

theorem isCuspidal_of_nsmul (h : IsRational σ w τ (ofFn a)) (hn : 0 < n) (hπ : π.IsTemperedAtAlmostAllPlaces)
    (multiple : ∀ᶠ v in cofinite, ∃ m : ℕ, satake π v = m • ofFn a v.residueChar) : IsCuspidal fun v : Place ℚ => a v.residueChar := by
  obtain ⟨m, sat⟩ : ∃ m : ℕ, ∀ᶠ v : Place ℚ in cofinite, RamanujanSelberg.Sat v π.φ (m • ofFn a v.residueChar) := by
    refine ⟨π.n / n, ((eventually_sat hπ).and multiple).mono fun v ⟨⟨sat, _⟩, m, e⟩ => ?_⟩
    rw [e] at sat
    rwa [Nat.div_eq_of_eq_mul_left (n := n) (k := m) hn (by simpa [ofFn] using sat.1.symm)]
  obtain ⟨k, mean⟩ := h.exists_mean_sq
  have one := (mean.const_mul (m ^ 2)).unique ((hasInner_self hπ).primeMean (sat.mono fun v e => by
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, trace, satake_eq e, Multiset.sum_nsmul]; simp [mul_pow]))
  obtain rfl : m = 1 := by simpa using Nat.eq_one_of_mul_eq_one_right (mod_cast one : m ^ 2 * k = 1)
  simp only [one_smul] at sat
  obtain ⟨v, hv⟩ := exists_place sat
  obtain rfl : n = π.n := by simpa [ofFn] using hv.1
  exact ⟨π.φ, π.cusp, sat⟩

end Descent

open Descent in
theorem isCuspidal_rat [Borrowed] {σ : PadicAlgCl ℓ →+* ℂ} {w n : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {a : ℕ → Fin n → ℂ}
    (h : IsRational σ w τ (ofFn a)) (irr : IsIrreducibleTrace ⊤ τ) (hn : 0 < n) (unit : ∀ p i, ‖a p i‖ = 1)
    (fields : ∀ N > 0, ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E), IsCMField E ∧ IsAbelianGalois ℚ E ∧
      (∀ v : Place E, v.residueChar ∣ N → residueDegree v = 1) ∧ IsCuspidal fun (v : Place E) i => a v.residueChar i ^ residueDegree v) :
    IsCuspidal fun v : Place ℚ => a v.residueChar := by
  obtain ⟨E₁, _, _, _, -, cusp₁⟩ := fields 1 one_pos
  obtain ⟨r, π, tempered, sum, -⟩ := exists_constituents h hn unit cusp₁
  by_contra no
  have bad (i) := ((not_eventually.1 (mt (isCuspidal_of_nsmul h hn (tempered i)) no)).and_eventually
    ((eventually_sat (tempered i)).and (tendsto_residueChar.eventually h.eventually_isRegular))).exists
  choose v bad sat regular using bad
  obtain ⟨E, _, _, _, split, cusp⟩ := fields (∏ i, (v i).residueChar) (Finset.prod_pos fun i _ => (v i).residueChar_prime.pos)
  obtain ⟨r', f, tempered', sum', multiple⟩ := exists_constituents h hn unit cusp
  have orthogonal (i j) : HasInner (Descent.trace (π i)) (Descent.trace (f j)) 0 := by
    obtain ⟨c, -, inner, same⟩ := exists_hasInner (tempered i) (tempered' j)
    rcases eq_or_ne c 0 with rfl | ne
    · exact inner
    obtain ⟨m, B, hB, eq⟩ := multiple (π i) j (tempered i) (same ne)
    exact (bad i ⟨m, satake_eq_nsmul h hB eq (sat i).1 (regular i (v i).residueChar_prime) fun u e =>
      split u (e ▸ Finset.dvd_prod_of_mem (fun i => (v i).residueChar) (Finset.mem_univ i))⟩).elim
  obtain ⟨m, pos, mean⟩ := h.exists_mean_pos E₁ E irr.one_ne_zero
  have zero := mean.unique ((HasInner.sum fun i => (HasInner.sum (orthogonal i)).symm).symm.primeMean
    ((sum.and sum').mono fun v e => by rw [e.1, e.2]; rfl))
  simp [pos.ne'] at zero

end FontaineMazurTheory.Automorphy.Completion
