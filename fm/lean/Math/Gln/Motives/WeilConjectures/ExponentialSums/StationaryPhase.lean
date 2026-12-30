import Gln.Motives.WeilConjectures.ExponentialSums.Fourier
import Gln.ForMathlib.Compatibility.MemLp

open Function MvPolynomial Sum

universe u
namespace Weil
open Point Classical
variable {k : Type u} [CommRing k] {σ ρ ι G : Type} [Fintype ι] {A : Type*} [CommRing A]
  [Algebra k A]

attribute [local simp] Pi.single_apply apply_ite aeval_rename

noncomputable abbrev Point.size (x : Point k σ) (y : ι → x.E) :=
  Finset.univ.sup fun i ↦ x.O.valuation (y i)

theorem Point.le_size (x : Point k σ) (y : ι → x.E) (i) : x.O.valuation (y i) ≤ x.size y :=
  Finset.le_sup_of_le (Finset.mem_univ i) le_rfl

variable [Fintype σ]

theorem Point.taylor (x : Point k σ) (p : MvPolynomial σ k) (B)
    (bound : p.support.sup (∏ i, max 1 (x.O.valuation (x.val i)) ^ · i) ≤ B) (ε)
    (hε : x.size ε ≤ 1) :
    let v := x.O.valuation
    let η := x.size ε
    v (aeval (x.val + ε) p) ≤ B ∧ v (aeval (x.val + ε) p - aeval x.val p) ≤ η * B ∧
    v (aeval (x.val + ε) p - aeval x.val p - ∑ i, ε i * aeval x.val (pderiv i p)) ≤ η ^ 2 * B := by
  intro v η
  simp only [Finset.sup_le_iff, CompatibilityTheory.MvPolynomial.mem_support_iff] at bound
  induction p using induction_on'' generalizing B with
  | C c =>
    by_cases c = 0 <;> simp_all [(bound 0 _).trans', v, x.algebraMap_mem]
  | monomial_add m c p hm _ hp hq =>
    replace hm : p.coeff m = 0 := CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm
    simp only [CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_monomial] at bound hq
    specialize hp B (by grind)
    specialize hq B (by grind)
    simp [add_sub_add_comm, mul_add, Finset.sum_add_distrib, v.map_add_le, -pderiv_monomial, hp, hq]
  | mul_X p i hp =>
    obtain ⟨B, rfl⟩ := mul_right_surjective₀ (by simp : max 1 (v (x.val i)) ≠ 0) B
    obtain ⟨p₀, p₁, p₂⟩ := hp B fun m ↦ by
      simpa [pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, v, -apply_ite, -mul_ite] using
        bound (m + .single i 1)
    have step {a b c B} (ha : v a ≤ B) (hb : η * v b ≤ B) (eq : c = a * x.val i + ε i * b) :
        v c ≤ B * max 1 (v (x.val i)) := eq ▸ v.map_add_le (by grw [map_mul, ha, ← le_max_right])
      (by grw [map_mul, x.le_size ε, hb, ← le_max_left, mul_one])
    simp only [← mul_assoc]
    refine ⟨step p₀ (mul_le_of_le_one_of_le hε p₀) ?_, step p₁ (by gcongr) ?_,
      step p₂ (by grw [p₁, sq, mul_assoc]) ?_⟩ <;>
      simp [mul_add, Finset.sum_add_distrib, mul_left_comm (ε _), ← Finset.mul_sum] <;> ring

theorem Point.le_size_gradient (P : Algebra.SubmersivePresentation k A σ ι) {z : Point k (σ ⊕ ι)}
    (hz : z.proj inl ∈ disc ∩ tube P.relation) (i : ι) :
    z.O.valuation (z.val (inr i)) ≤ z.size (aeval z.val <| pderiv · (lagrange 0 P.relation)) := by
  set x := z.proj inl
  have le (f : MvPolynomial σ k) : x.O.valuation (aeval x.val f) ≤ 1 := by
    simpa using 𝔻.aeval_mem hz.1 f
  let J := (aeval x.val).mapMatrix P.jacobiMatrix
  have unit : 1 ≤ x.O.valuation J.det := by
    have small := x.O.valuation.map_dotProduct_lt one_pos (le <| P.jacobianRelations ·) hz.2
    simp_rw [dotProduct, ← map_mul, ← map_sum, P.jacobianRelations_spec] at small
    grw [← x.O.valuation.map_one_add_of_lt small]
    simpa [J, AlgHom.map_det] using mul_le_of_le_one_right' (le _)
  calc _ ≤ x.O.valuation (J.adjugate.mulVec (J.mulVec (z.val ∘ inr)) i) := by
        simpa [Matrix.adjugate_mul, Matrix.smul_mulVec] using le_mul_of_one_le_left' unit
    _ ≤ _ := by
        rw [← AlgHom.map_adjugate]
        refine x.O.valuation.map_sum_le fun v _ ↦ .trans ?_ (z.le_size _ (inl (P.map v)))
        simpa [J, Matrix.mulVec_eq_sum, P.jacobiMatrix_apply, lagrange, pderiv_rename inl_injective]
          using mul_le_of_le_one_left' (le _)

namespace Rules
variable [CommGroup G] {δ 𝕃 : G} (𝓗 : Rules k δ 𝕃)
  {f : MvPolynomial σ k} {S : Set (Point k σ)} [System S]

section
variable (n : ℕ) (steep : ∀ x ∈ S, 1 < x.size x.val →
  (∀ ε, x.size ε ≤ (x.size x.val ^ n)⁻¹ → { x with val := x.val + ε } ∈ S ∧
    x.O.valuation (aeval (x.val + ε) f - aeval x.val f - ∑ i, ε i * aeval x.val (pderiv i f)) < 1) ∧
  x.size x.val ^ n ≤ x.size (aeval x.val <| pderiv · f))
include steep

theorem compactSupportCohomology₃_eq_zero_of_steep (large : ∀ x ∈ S, 1 < x.size x.val) : 𝓗.Hc f S = 0 := by
  let M (v : σ × σ) : σ ⊕ σ × σ → MvPolynomial σ k :=
    Sum.elim (Pi.single v.2 (X v.1 ^ n)) (Pi.single v (-1))
  let ball := times S disc ∩ zeros fun v ↦ lagrange 0 (M v)
  let e : σ → MvPolynomial (σ ⊕ σ ⊕ σ × σ) k := X ∘ inr ∘ inl
  let b := Sum.elim (X ∘ inl + e) <|
    Sum.elim (-e) fun v : σ × σ ↦ -e v.2 * (X (inl v.1) + e v.1) ^ n
  calc _ = 𝓗.Hc (f.rename inl) ball := (𝓗.homotopy f S M).symm
    _ = 𝓗.Hc (lagrange f (Sum.elim (pderiv · f) 0)) ball := by
        suffices _ ∧ _ from (𝓗.isomorphism _ b b this.1 this.1).trans (𝓗.small this.2)
        apply forall₂_and.1
        rintro z ⟨⟨hS, in_disc⟩, eq⟩
        let x := z.proj inl
        let ε j : x.E := z.val (inr (inl j))
        replace eq : ∀ v j, ε j * x.val v ^ n = z.val (inr (inr (v, j))) := by
          simpa [M, add_neg_eq_zero] using! eq
        replace large := large x hS
        have radius : x.size ε ≤ (x.size x.val ^ n)⁻¹ := Finset.sup_le fun j _ ↦ by
          obtain ⟨o, -, top⟩ := (Finset.le_sup_iff large.pos).1 le_rfl
          grw [← one_div, le_div_iff₀ (pow_pos large.pos n), top, ← map_pow, ← map_mul, eq]
          simpa using! in_disc _
        obtain ⟨mem, error⟩ := (steep x hS large).1 ε radius
        refine ⟨⟨?_, fun v ↦ ?_⟩, ?_⟩
        ·
          have integral v j : ε j * (x.val v + ε v) ^ n ∈ x.O := by
            grw [← x.O.valuation_le_one_iff, map_mul, map_pow, x.le_size ε, radius,
              Valuation.map_add_le _ (x.le_size _ v)
                (large.le.trans' (by simpa using in_disc _)), inv_mul_le_one]
          simpa [ball, b, e, M, proj, comp_def] using!
            And.intro mem (And.intro (in_disc <| inl ·) integral)
        ·
          rcases v with _ | _ | _ <;> simp [b, e, ← eq, x, ε]
        ·
          simpa [b, e, comp_def, sub_sub, aeval_bind₁] using! error
    _ = 0 := by
        rw [𝓗.fourier, 𝓗.Hc_empty, smul_zero]
        rintro z ⟨⟨hS, -⟩, null⟩
        let x := z.proj inl
        replace large := large x hS
        have pos := pow_pos large.pos n
        refine (steep x hS large).2.not_gt ((Finset.sup_lt_iff pos).2 fun j _ ↦ ?_)
        have small := x.O.valuation.map_dotProduct_lt (z := (x.val · ^ n)) pos
          (by simp [pow_le_pow_left', x.le_size]) fun v ↦ null (inr (v, j))
        simpa [M, dotProduct, Fintype.sum_prod_type, mul_comm, x] using x.O.valuation.map_add_lt
          (.trans_le (null (inl j)) (one_le_pow₀ large.le)) small

theorem stationary_phase : 𝓗.Hc f (S ∩ disc) = 𝓗.Hc f S := by
  let T (I : Finset σ) := S ∩ proj ((↑) : I → σ) ⁻¹' disc
  suffices ∀ I, 𝓗.Hc f (T I) = 𝓗.Hc f S by simpa [T, Line.space] using this .univ
  refine Finset.induction (by simp [T, Line.space]) fun i I _ ih ↦ ?_
  have outer : 𝓗.Hc f (T I ∩ {x | x.val i ∉ x.O}) = 0 := by
    refine 𝓗.compactSupportCohomology₃_eq_zero_of_steep n (fun x hx large ↦ ?_) fun x hx ↦
      .trans_le (by simpa [← not_le] using hx.2) (x.le_size _ i)
    refine (steep x hx.1.1 large).imp_left fun ball ε hε ↦ (ball ε hε).imp_left fun mem ↦ ?_
    have keep v : x.val v + ε v ∈ x.O ↔ x.val v ∈ x.O := add_mem_cancel_right <| by
      grw [← x.O.valuation_le_one_iff, x.le_size ε, hε,
        inv_le_one_of_one_le₀ (one_le_pow₀ large.le)]
    simpa [T, keep, mem] using And.intro hx.1.2 hx.2
  rw [← ih, (𝓗.localisation_disc f (T I) i).eq_right outer]
  congr 1
  simp +contextual [T, Set.ext_iff, iff_def]

end

theorem gysin [Finite ρ] (a : Line) (P : Algebra.SubmersivePresentation k A σ ι)
    (w : ρ → MvPolynomial σ k) : 𝓗.Hc 0 (a.space ∩ zeros P.relation ∩ a.null w) =
      (a.pick 1 𝕃 ^ Fintype.card ι)⁻¹ • 𝓗.Hc 0 (a.space ∩ a.null (Sum.elim P.relation w)) := by
  cases a
  ·
    simp [Line.null, Set.inter_def]
  set h := P.relation
  set T := disc ∩ tube (Sum.elim h w)
  have null : T ∩ tube h = T := Set.inter_eq_left.2 fun _ hx _ ↦ hx.2 (inl _)
  let S := times (τ := ι) T 𝔸.space
  rw [eq_inv_smul_iff, eq_comm]
  calc _ = 𝓗.Hc (lagrange 0 h) (times T disc) := by simp [𝓗.Hc_lagrange, null]
    _ = 𝓗.Hc (lagrange 0 h) (S ∩ disc) := by
        congr 1
        simp +contextual [S, T, Set.ext_iff]
    _ = 𝓗.Hc (lagrange 0 h) S := 𝓗.stationary_phase 1 ?_
    _ = _ := by
        rw [𝓗.Hc_lagrange]
        congr 2
        simp +contextual [T, Set.ext_iff, iff_def]
  rintro x ⟨⟨integral : ∀ v, x.val (inl v) ∈ x.O, lt⟩, -⟩ large
  rw [pow_one]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  ·
    have short : x.size ε < 1 := hε.trans_lt (inv_lt_one_of_one_lt₀ large)
    refine ⟨⟨⟨fun v ↦ ?_, fun i ↦ ?_⟩, by simp⟩, ?_⟩
    ·
      exact add_mem (integral v) (by grw [← x.O.valuation_le_one_iff, x.le_size ε, short])
    ·
      obtain ⟨-, change, -⟩ := x.taylor ((Sum.elim h w i).rename inl) 1
        (by simp [support_rename_of_injective inl_injective, Finsupp.mapDomain_of_notMem_range,
          integral]) ε short.le
      simpa using! x.O.valuation.map_add_lt (lt i) (change.trans_lt (by simpa))
    grw [(x.taylor _ (x.size x.val) ?_ ε short.le).2.2, hε, sq, inv_mul_cancel_right₀ large.ne_bot,
      inv_lt_one_of_one_lt₀ large]
    grw [lagrange, map_zero, zero_add, support_sum]
    simp [support_rename_of_injective inl_injective, Finsupp.mapDomain_of_notMem_range,
      Finsupp.single_apply, integral, x.le_size, large.le]
  obtain ⟨j | j, -, top⟩ := (Finset.le_sup_iff large.pos).1 le_rfl
  · cases (large.trans_le top).not_ge (by simp [integral])
  exact top.trans (le_size_gradient P ⟨integral, (lt <| inl ·)⟩ j)

end Rules
end Weil
