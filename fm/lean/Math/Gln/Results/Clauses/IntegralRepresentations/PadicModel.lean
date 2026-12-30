import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
open scoped Classical

namespace PadicModel

section
variable {G k : Type} [Group G] [Field k]

def IsCharacter (f : G → k) : Prop := ∃ (n : ℕ) (B : G →* Mat n k), ∀ g, f g = (B g).trace

theorem isCharacter_trace {I : Type} [Fintype I] [DecidableEq I] (B : G →* Matrix I I k) : IsCharacter fun g => (B g).trace := by
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, ⟨⟨fun g => (B g).submatrix e.symm e.symm, by simp⟩, by simp⟩, fun g => ?_⟩
  exact (e.symm.sum_comp fun i => B g i i).symm

theorem IsCharacter.add {f f' : G → k} (h : IsCharacter f) (h' : IsCharacter f') : IsCharacter fun g => f g + f' g := by
  obtain ⟨n, A, hA⟩ := h
  obtain ⟨m, B, hB⟩ := h'
  have := isCharacter_trace (G := G) ⟨⟨fun g => fromBlocks (A g) 0 0 (B g), by simp⟩, by simp [fromBlocks_multiply]⟩
  simpa [hA, hB, Matrix.trace] using this

theorem IsCharacter.add_mul {f f' : G → k} (h : IsCharacter f) (h' : IsCharacter f') (m : ℕ) :
    IsCharacter fun g => f g + m * f' g := by
  induction m with
  | zero => simpa using h
  | succ m ih => simpa [_root_.add_mul, add_assoc] using ih.add h'

theorem trace_map {k' : Type} [Field k'] (φ : k →+* k') {n : ℕ} (A : Mat n k) : (A.map φ).trace = φ A.trace := by
  simp [Matrix.trace]

theorem IsCharacter.map {k' : Type} [Field k'] {f : G → k} (h : IsCharacter f) (φ : k →+* k') : IsCharacter fun g => φ (f g) := by
  obtain ⟨n, A, hA⟩ := h
  exact ⟨n, φ.mapMatrix.toMonoidHom.comp A, fun g => (congrArg φ (hA g)).trans (trace_map φ (A g)).symm⟩

theorem exists_split (hser : St_series) (hflag : St_flag_charpoly) {n : ℕ} (B : G →* Mat n k) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (U : ∀ i, G →* Mat (d i) k), (∀ i, Irred (U i)) ∧ ∀ g, (B g).trace = ∑ i, (U i g).trace := by
  obtain ⟨r, V, d, U, P, Q, h0, h1, h⟩ := hser G k n B
  refine ⟨r, d, U, fun i => (h i).1, fun g => ?_⟩
  refine (hflag k n r (B g) V d (fun i => U i g) (fun i => (P i).mulVecLin) h0 h1 fun i => ?_).2
  obtain ⟨-, -, a, b, c, d⟩ := h i
  exact ⟨a g, b, c g, d⟩

theorem exists_iso (hser : St_series) (hflag : St_flag_charpoly) (huniq : St_split_unique) [IsAlgClosed k] [CharZero k]
    {J : Type} [Fintype J] {d' : J → ℕ} (T' : ∀ j, G →* Mat (d' j) k) (hT' : ∀ j, Irred (T' j)) {d n : ℕ} (T : G →* Mat d k)
    (hT : Irred T) (B : G →* Mat n k) (h : ∀ g, (T g).trace + (B g).trace = ∑ j, (T' j g).trace) : ∃ j, Iso T (T' j) := by
  obtain ⟨r, m, U, hU, hB⟩ := exists_split hser hflag B
  let A : Option (Fin r) → Σ a, G →* Mat a k := fun i => i.elim ⟨d, T⟩ fun i => ⟨m i, U i⟩
  obtain ⟨e, he⟩ := huniq G k (Option (Fin r)) J (fun i => (A i).1) d' (fun i => (A i).2) T'
    (by rintro (_ | i); exacts [hT, hU i]) hT' (fun g => by rw [← h, hB, Fintype.sum_option]; rfl)
  exact ⟨e none, he none⟩

end

variable {K : Type} [Field K] [NumberField K] {ℓ n d : ℕ} [Fact ℓ.Prime]

theorem hom_apply (ρ : Rep K ℓ n) (σ : Gal K) : ρ.hom σ = ρ.mat σ := rfl

theorem complex_apply (ρ : Rep K ℓ n) (ι : PadicAlgCl ℓ →+* ℂ) (σ : Gal K) : ρ.complex ι σ = (ρ.mat σ).map ι := rfl

theorem irred_complex (hmap : St_irred_map) {U : Rep K ℓ d} (h : U.IsIrreducible) (ι : PadicAlgCl ℓ →+* ℂ) : Irred (U.complex ι) :=
  hmap (Gal K) _ _ ι d U.hom.toMonoidHom h

theorem norm_of_isWeilInteger {q w : ℕ} {z : PadicAlgCl ℓ} (h : IsWeilInteger q w z) (ι : PadicAlgCl ℓ →+* ℂ) :
    ‖ι z‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  refine h.2 _ (mem_aroots.2 ⟨minpoly.ne_zero h.1.tower_top, ?_⟩)
  exact minpoly.aeval_algHom ℚ ι.toRatAlgHom z

theorem exists_frobenius (hfrob : St_frobenius) (v : Place K) : ∃ σ, IsFrobenius v σ := by
  obtain ⟨⟨𝔓, h⟩, h', -⟩ := hfrob K v
  obtain ⟨σ, hσ⟩ := h' 𝔓 h
  exact ⟨σ, 𝔓, h, hσ⟩

theorem weight_eq (hpl : St_places) (hfrob : St_frobenius) (hcyc : St_cyclotomic) (ι : PadicAlgCl ℓ →+* ℂ) {ρ : Rep K ℓ n}
    {U : Rep K ℓ d} {w : ℕ} (hd : 0 < d) (hw : ρ.HasWeight U w) (j : ℤ) (hj : ∀ σ, U.mat σ = cyclotomic ℓ σ ^ j • 1) :
    (w : ℤ) = 2 * j := by
  have := (hpl K).infinite
  obtain ⟨v, hv⟩ := (eventually_cofinite.2 ((hpl K).good ℓ ρ)).exists
  obtain ⟨σ, hσ⟩ := exists_frobenius hfrob v
  have hℓ : ¬ LiesOver v ℓ := fun h => by
    obtain ⟨p, hp, hvp, hne, -⟩ := hv
    exact hne (((hpl K).prime v).unique ⟨hp, hvp⟩ ⟨Fact.out, h⟩)
  have hroot : (norm v : PadicAlgCl ℓ) ^ j ∈ (U.mat σ).charpoly.roots := by
    rw [mem_roots (charpoly_monic _).ne_zero, hj, (hcyc K ℓ).1 v σ hℓ hσ, smul_one_eq_diagonal, charpoly_diagonal]
    simp [hd.ne']
  have h := norm_of_isWeilInteger (hw v σ hv hσ _ hroot) ι
  have hq : (1 : ℝ) < norm v := by exact_mod_cast (hpl K).two_le v
  rw [map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast, Real.rpow_right_inj (by linarith) hq.ne'] at h
  exact_mod_cast (by linarith : (w : ℝ) = 2 * j)

theorem unramified_of_constituent {ρ : Rep K ℓ n} {U : Rep K ℓ d} (hU : U.IsConstituent ρ) {v : Place K}
    (hv : ρ.IsGood v) : IsUnramifiedAt U.toHom v := by
  obtain ⟨p, -, hvp, -, -, h⟩ := hv
  obtain ⟨-, V, π, hπ⟩ := hU
  intro 𝔓 h𝔓 σ hσ
  have h1 : ρ.mat σ = 1 := congrArg Units.val (h v hvp 𝔓 h𝔓 σ hσ)
  refine Units.ext (Matrix.ext_iff_mulVec.2 fun y => ?_)
  obtain ⟨x, hx, rfl⟩ : y ∈ V.map π := hπ.onto ▸ Submodule.mem_top
  refine (hπ.comm σ x hx).symm.trans ?_
  simp [h1]

theorem factorOf_unitary {α : Multiset ℂ} {q w : ℕ} (hq : 0 < q) (h : ∀ z ∈ α, ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)) (s : ℂ) :
    factorOf (α.map fun z : ℂ => z / (‖z‖ : ℂ)) q (s - w / 2) = factorOf α q s := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hne : (q : ℂ) ^ ((w : ℂ) / 2) ≠ 0 := by simp [hq.ne']
  unfold factorOf
  rw [Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun z hz => ?_
  rw [Function.comp_apply, h z hz, Complex.ofReal_cpow q.cast_nonneg, show -(s - w / 2) = w / 2 + -s by ring, Complex.cpow_add _ _ hq']
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ hne]

theorem complex_eq_iff (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (σ : Gal K) (j : ℤ) :
    U.complex ι σ = (ι.comp (algebraMap _ _)) ((ofField K).cyc ℓ σ) ^ j • 1 ↔ U.mat σ = cyclotomic ℓ σ ^ j • 1 := by
  change (U.mat σ).map ι = ι (cyclotomic ℓ σ) ^ j • 1 ↔ _
  rw [← (Matrix.map_injective ι.injective).eq_iff (a := U.mat σ)]
  simp [smul_one_eq_diagonal]

end PadicModel

open PadicModel

theorem model (hnumberFieldArith : NumberFieldArithmeticProperties) (hent : St_entries) (hres : St_restriction) (hsf : St_series_facts) (hpl : St_places)
    (hmap : St_irred_map) (huniq : St_split_unique) (hflag : St_flag_charpoly) (hser : St_series) (hcp : St_charpoly_of_traces) :
    St_model := by
  intro K _ _ ℓ n _ ρ ⟨θ₀, hθ₀⟩
  obtain ⟨M, hM, hMρ⟩ := hent (Gal K) ℓ n ρ.hom
  obtain ⟨r, e, R, he, hone, hint⟩ := hres (Gal K) ℓ n ρ.hom M hM hMρ
  have hunr : ∀ v, IsUnramifiedAt ρ.toHom v → ∀ σ, (ofField K).Inert v σ → R σ = 1 :=
    fun v hv σ ⟨𝔓, h𝔓, hσ⟩ => hone σ (congrArg Units.val (hv 𝔓 h𝔓 σ hσ))
  have hsmall : ∀ θ, ρ.HasExponent θ → (ofField K).Small R θ := by
    rintro θ ⟨C, hC⟩
    refine ⟨e * C, (hpl K).mono (fun v hv σ hσ => ?_) hC⟩
    obtain ⟨a, ha, hle⟩ := hv σ hσ
    refine ⟨e * a, by simpa using hint σ a ha, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle e.cast_nonneg
  have htr : ∀ σ, algebraMap _ (PadicAlgCl ℓ) (R σ).trace = e * (ρ.mat σ).trace := by
    obtain ⟨C, hC⟩ := hθ₀
    refine congrFun (Continuous.ext_on ((hnumberFieldArith K).chebotarev _ hC) ?_ ?_ ?_)
    · exact (continuous_algebraMap _ _).comp R.continuous.matrix_trace
    · exact continuous_const.mul ρ.hom.continuous.matrix_trace
    · rintro σ ⟨v, hv, -, hσ⟩
      obtain ⟨a, ha, -⟩ := hv σ hσ
      simp only [hint σ a ha, ha, map_mul, map_natCast, map_intCast]
  refine ⟨r, R, e, he, ⟨ρ.unramified.mono hunr, θ₀, hsmall θ₀ hθ₀⟩, ?_, htr, fun σ => ?_, hsmall, ?_, ?_⟩
  · rintro v ⟨p, hp, hvp, hne, hdisc, h⟩
    exact ⟨p, hp, hvp, hne, hdisc, fun v' hv' => hunr v' (h v' hv')⟩
  · have := hcp (PadicAlgCl ℓ) Unit (Fin e) (fun _ => r) (fun _ => n) (fun _ => (R σ).map (algebraMap _ _)) (fun _ => ρ.mat σ) fun m => by
      rw [← Matrix.map_pow, ← map_pow R, PadicModel.trace_map, htr, ← hom_apply, map_pow, hom_apply]
      simp
    simpa [charpoly_map] using this
  · intro ι d U hU
    obtain ⟨hirr, m, B, hB⟩ := ((hsf K ℓ).constituent_iff ρ U).1 hU
    obtain ⟨m', B', hB'⟩ := ((isCharacter_trace B).add_mul (isCharacter_trace ρ.hom.toMonoidHom) (e - 1)).map ι
    refine ⟨irred_complex hmap hirr ι, m', B', fun σ => ?_⟩
    rw [← hB', RingHom.comp_apply, htr, complex_apply, PadicModel.trace_map, ← map_add, Nat.cast_pred he]
    congr 1
    change _ = _ + (_ + _ * (ρ.mat σ).trace)
    linear_combination hB σ
  · rintro ι c d T ⟨hT, m, B, hB⟩
    obtain ⟨j, hj⟩ := exists_iso hser hflag huniq (fun j : Fin e × Fin c.r => (c.factor j.2).complex ι)
      (fun j => irred_complex hmap (c.irreducible j.2) ι) T hT B fun σ => by
        rw [← hB, RingHom.comp_apply, htr, ((hsf K ℓ).charpoly ρ c σ).2.1, Fintype.sum_prod_type]
        simp [complex_apply, PadicModel.trace_map]
    exact ⟨j.2, hj⟩

theorem one_constituent (exists_model_of_holomorphic_constituent : St_model) (hnumberFieldArith : NumberFieldArithmeticProperties) (hpl : St_places) (hfrob : St_frobenius) (hloc : St_local)
    (hcyc : St_cyclotomic) (hshift : St_shift) : St_one_constituent := by
  intro K _ _ ℓ n d w _ ρ U ι S hρ hU hw hS hgood
  have hwt := weight_eq hpl hfrob hcyc ι hU.1.1 hw
  refine ⟨fun j hj => by exact_mod_cast hwt j (by simpa using hj), ?_⟩
  obtain ⟨r, R, e, hR⟩ := exists_model_of_holomorphic_constituent K ℓ n ρ hρ
  obtain ⟨α, F, hα, hF⟩ := (hnumberFieldArith K).riemannUnitary ℓ r d R _ _ S hR.admissible (hR.occurs ι U hU) hS fun v hv => hR.good v (hgood v hv)
  have hiff : (∃ j : ℤ, ∀ σ, U.complex ι σ = (ι.comp (algebraMap _ _)) ((ofField K).cyc ℓ σ) ^ j • 1) ↔
      Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 := by
    refine (exists_congr fun j => forall_congr' fun σ => complex_eq_iff U ι σ j).trans ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
    · have h2 := hwt j hj
      obtain rfl : j = (w / 2 : ℕ) := by omega
      exact ⟨⟨w / 2, by omega⟩, by simpa only [zpow_natCast] using hj⟩
    · exact ⟨(w / 2 : ℕ), by simpa only [zpow_natCast] using h.2⟩
  rw [if_congr hiff rfl rfl] at hF
  have hL := hshift _ _ S w _ F (fun ho => ite_eq_right fun h => Nat.not_even_iff_odd.2 ho h.1) hF
  refine ⟨_, fun s hs => (hL.hasProd s hs).congr_fun ?_, hL.holomorphic, hL.riemann, hL.count⟩
  rintro ⟨v, hv⟩
  obtain ⟨σ, hσ⟩ := exists_frobenius hfrob v
  change factorOf ((U.localPolynomial v).map ι).roots (norm v) s = factorOf (α v) (norm v) (s - w / 2)
  rw [hα v hv σ hσ, (hloc K ℓ d U v).2 σ (unramified_of_constituent hU (hgood v hv)) hσ, complex_apply, charpoly_map]
  refine (factorOf_unitary (two_pos.trans_le ((hpl K).two_le v)) (fun z hz => ?_) s).symm
  rw [(IsAlgClosed.splits _).roots_map] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  exact norm_of_isWeilInteger (hw v σ (hgood v hv) hσ y hy) ι

end MainClauses.IntegralRep
