import Gln.GaussianModel.SteinbergForms.Legs.Points.ResidueAvoidingHyperplanes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.SecondMoment

noncomputable section
namespace SteinbergForms.Legs.Hecke
open NumberField GaussianFoundations GaussianFoundations.Motives CM Filter Topology Matrix Howe
open GaussianFoundations.Ideles (pnorm)
open GaussianFoundations.Motives.Fields (layer)
open Abelian (embeddingQbar)
open scoped MatrixGroups

variable [Datum] {p : ℕ} [Fact p.Prime]

theorem exists_first_row (r : Fin n → ℚ_[p]) : ∃ (k : SL(n, ℤ_[p])) (c : ℚ_[p]), c • (ofInt k).1 0 = r := by
  obtain ⟨i, l⟩ := Finite.exists_max (‖r ·‖)
  obtain ⟨w, e⟩ : ∃ w : SL(n, ℤ_[p]), w.1 0 = Pi.single i 1 := by
    refine ⟨shear 0 1 * (shear i 1)⁻¹, ?_⟩
    show (shear 0 1).1 0 ᵥ* _ = _
    rw [shear_row (r := 1) rfl]
    exact (congrArg (· ᵥ* _) (shear_row (i := i) (r := 1) rfl).symm).trans (congr($(mul_inv_cancel (shear i (1 : Fin n → ℤ_[p]))).1 i).trans
      (funext fun _ => one_eq_pi_single))
  obtain ⟨u, h⟩ : ∃ u : Fin n → ℤ_[p], ∀ j, u j = r j / r i := ⟨fun j => ⟨r j / r i, norm_div (r j) _ ▸ div_le_one_of_le₀ (l j) (norm_nonneg _)⟩, fun _ => rfl⟩
  refine ⟨w * shear i u, r i, funext fun j => ?_⟩
  show r i * ((w.1 0 ᵥ* _) j : ℤ_[p]) = _
  rw [e, single_one_vecMul, row_apply, shear_apply]
  obtain rfl | z := eq_or_ne i j
  · simp
  · simpa [z, h] using mul_div_cancel_of_imp' fun z => by simpa [z] using l j

theorem exists_vecMul_eq {r : Fin n → ℚ_[p]} (z : r ≠ 0) (r') : ∃ (k : SL(n, ℤ_[p])) (c : ℚ_[p]), c • r ᵥ* (ofInt k).1 = r' := by
  obtain ⟨k, c, rfl⟩ := exists_first_row r
  obtain ⟨k', c', rfl⟩ := exists_first_row r'
  refine ⟨k⁻¹ * k', c' / c, ?_⟩
  rw [smul_vecMul, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul z)]
  show c' • (ofInt k * ofInt (k⁻¹ * k')).1 0 = _
  rw [← map_mul, mul_inv_cancel_left]

theorem exists_compositum {ι : Type} [Finite ι] (x : ι → Qbar) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (i : K →+* Qbar) (f : M →+* K) (y : ι → K),
    i.comp f = embeddingQbar place ∧ (∀ a, i (y a) = x a) ∧ ∀ᶠ P in Prime.large, ∀ σ, P.IsFrob σ → (∀ a, σ (embeddingQbar place a) = embeddingQbar place a) →
      (∀ a, ∃ σ, P.IsFrob σ ∧ σ (x a) = x a) → pnorm (P.under i) = P.p := by
  obtain ⟨L, _, _, i, f, y, e, h⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* Qbar) (f : M →+* L) (y : ι → L), i.comp f = embeddingQbar place ∧ ∀ a, i (y a) = x a := by
    obtain ⟨N, ⟨f, e⟩, m⟩ := ((Fields.NumberFieldEmbedding.eventually_factors (embeddingQbar place)).and <| eventually_all.2 fun a =>
      show ∀ᶠ N in atTop, x a ∈ layer N from eventually_atTop.2 ((Fields.exists_mem_layer (x a)).imp fun _ m _ l => Fields.layer_mono l m)).exists
    exact ⟨layer N, _, inferInstance, _, f, fun a => ⟨_, m a⟩, e, fun _ => rfl⟩
  let K := Subfield.closure (Set.range f ∪ Set.range y)
  refine ⟨K, _, inferInstance, i.comp K.subtype, f.codRestrict K fun a => Subfield.subset_closure (.inl ⟨a, rfl⟩),
    fun a => ⟨_, Subfield.subset_closure (.inr ⟨a, rfl⟩)⟩, e, h, ?_⟩
  filter_upwards [Prime.eventually_eq L] with P same σ frob m all
  refine frob.pnorm_eq _ fun a => RingHom.eqOn_field_closure (f := turn σ i) (g := i) ?_ a.2
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact (e ▸ m a : σ (i.comp f a) = i.comp f a)
  obtain ⟨τ, t, k⟩ := all a
  rw [same (turn σ i) (turn τ i) fun z => by simpa only [map_turn, sub_sub_sub_cancel_right] using sub_mem (frob (RingOfIntegers.mapRingHom i z)) (t (RingOfIntegers.mapRingHom i z))]
  rwa [← h] at k

theorem eventually_padic {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) : ∀ᶠ P in Prime.large, pnorm (P.under i) = P.p → ∀ [Fact P.p.1.Prime],
    ∃ j : K →+* ℚ_[P.p.1], SteinbergRankThree.padicPlace j = P.under i ∧ ∀ a, ‖j a‖ = ‖algebraMap K ((P.under i).adicCompletion K) a‖ := by
  filter_upwards [(Prime.tendsto_under i).eventually (SteinbergRankThree.Places.eventually_unramified K)] with P u deg _
  obtain ⟨φ, h⟩ := SteinbergRankThree.Places.exists_padicEquiv deg (deg ▸ u (deg ▸ P.p.2))
  have (x : _) : ‖φ.symm x‖ = ‖x‖ := by rw [← h, φ.apply_symm_apply]
  exact ⟨φ.symm.toRingHom.comp (algebraMap K _), (SteinbergRankThree.padicPlace_eq_iff _).2 fun a => by rw [← Ideles.norm_int_lt_iff, ← this]; rfl, fun _ => this _⟩

theorem exists_sl_mem_level : ∃ c : Fin (n ^ 2) → D, ∀ (p : ℕ) [Fact p.Prime] (s : Split D FullAdeleRing ℚ_[p]) v, s.IsAt v → (∀ a i j, ‖s.mat (Alg.of FullAdeleRing (c a)) i j‖ ≤ 1) →
    ∀ k, s.sl (ofInt k) ∈ NormOneGroup.level D ∅ 1 := by
  choose c h using Alg.exists_repr_eq (B := D)
  refine ⟨c, fun p _ s v at_ l => ?_⟩
  suffices ∀ k, (s.sl (ofInt k)).1.1 - 1 ∈ Adelic.lattice D ∅ 1 from fun k => ⟨this k, by have := this k⁻¹; rwa [map_inv, map_inv] at this⟩
  intro k
  rw [s.val_sl, s.val_gl, add_sub_cancel_left]
  refine ⟨at_.single_mem_finite _, Addr.mem_multiples_iff_fin.2 fun w o => ?_⟩
  obtain z | rfl := ne_or_eq w v
  · rw [at_.fin_single o z, map_zero, norm_zero]; exact norm_nonneg _
  refine Alg.norm_coords_le.2 fun a => ?_
  rw [Addr.coords_fin, Away.fin_apply, ← at_ _, Alg.coords_apply, h, ← s.trace_mat, map_mul, s.mat_single, Nat.cast_one, norm_one,
    show (ofInt k).toGL.1 - 1 = PadicInt.Coe.ringHom.mapMatrix (k.1 - 1) by rw [map_sub, map_one]; rfl]
  simp only [trace, diag_apply, mul_apply]
  exact (PadicInt.subring p).sum_mem fun i _ => Subring.sum_mem _ fun j _ => Subring.mul_mem _ ((k.1 - 1) i j).2 (l a j i)

theorem eventually_congruent (B B' : GL (Fin n) Qbar) : ∀ᶠ P in Prime.large, ∀ σ σ', P.IsFrob σ → P.IsFrob σ' → (∀ a, σ (embeddingQbar place a) = embeddingQbar place a) →
    (∀ j, σ (B.1 0 j) = B.1 0 j) → (∀ j, σ' (B'.1 0 j) = B'.1 0 j) → ∀ (g : (Full D)ˣ) (δ : Dˣ), ∃ a ∈ NormOneGroup.level D ∅ 1,
    ∀ᶠ x in 𝓝 (Addr.fin (P.under baseFieldEmbedding₂) (Finset.notMem_empty _) (g * a.1 * g⁻¹).1), ∀ γ, Alg.of _ γ = x →
      ∃ c, ∀ j, P.Integral ((c * (B'.1 * algebraicMatrixRep (γ * δ.1)) 0 j - B.1 0 j) / P.p) := by
  obtain ⟨K, _, _, i, f, y, e, row, deg⟩ := exists_compositum (Sum.elim (B.1 0) (B'.1 0))
  obtain ⟨c, level⟩ := exists_sl_mem_level
  filter_upwards [deg, eventually_padic i, (Prime.tendsto_under i).eventually <| eventually_all.2 fun a : _ × _ × _ =>
    Ideles.eventually_norm_le (algebraMap K _ (f (matM (c a.1) a.2.1 a.2.2)))] with P deg padic dual σ σ' fr fr' m b b' g δ
  have := Fact.mk P.p.2
  obtain ⟨j, place, norm⟩ := padic (deg σ fr m fun | .inl a => ⟨σ, fr, b a⟩ | .inr a => ⟨σ', fr', b' a⟩)
  obtain ⟨s, at_, mat⟩ : ∃ s : Split D FullAdeleRing ℚ_[P.p.1], s.IsAt (P.under baseFieldEmbedding₂) ∧ ∀ d a b, s.mat (Alg.of FullAdeleRing d) a b = j (f (matM d a b)) := by
    let Q : SplitPrime D P.p.1 := ⟨SteinbergRankThree.padicPlace (j.comp (f.comp (algebraMap F M))), j.comp (f.comp (algebraMap F M)),
      fun a => by rw [← SteinbergRankThree.norm_padicEquiv, SteinbergRankThree.padicEquiv_algebraMap], (j.comp f).mapMatrix.comp (matM (B := D)).toRingHom,
      fun _ => by ext a b; by_cases h : a = b <;> simp [algebraMap_matrix_apply, h]⟩
    have : Q.place = P.under baseFieldEmbedding₂ := (SteinbergRankThree.primeUnder_padicPlace ..).symm.trans (by rw [place, baseFieldEmbedding₂, ← e]; rfl)
    exact ⟨Q.full, this ▸ Q.isAt_split _, fun d a b => congr($(Q.split_of _ d) a b)⟩
  obtain ⟨k, t, q⟩ := exists_vecMul_eq (r := (fun a => j (y (.inr a))) ᵥ* (s.glAt g).1) (fun z =>
    (linearIndependent_rows_iff_isUnit.2 B'.isUnit).ne_zero 0 <| funext fun a => (row (.inr a)).symm.trans <| by
      simpa using congrFun (vecMul_injective_of_isUnit (s.glAt g).isUnit (z.trans (zero_vecMul _).symm)) a)
    ((fun a => j (y (.inl a))) ᵥ* (s.glAt (Alg.unitOf FullAdeleRing δ⁻¹ * g)).1)
  refine ⟨_, level _ s _ at_ (fun a b c => by rw [mat, norm]; exact dual (a, b, c)) k, ?_⟩
  have back (x) : s.mat (Addr.single _ (Finset.notMem_empty (P.under baseFieldEmbedding₂)) (Addr.fin _ (Finset.notMem_empty _) x)) = s.mat x := at_.mat_eq_iff.2 (Addr.fin_single ..)
  replace q : t • (fun a => j (y (.inr a))) ᵥ* (s.glAt (g * (s.sl (ofInt k)).1 * g⁻¹) * s.glAt (Alg.unitOf FullAdeleRing δ)).1 = fun a => j (y (.inl a)) := by
    have := congrArg (· ᵥ* (s.glAt (g⁻¹ * Alg.unitOf FullAdeleRing δ)).1) q
    simp only [smul_vecMul, vecMul_vecMul, show (ofInt k).1 = (s.glAt (s.sl (ofInt k)).1).1 by simp, ← Units.val_mul, ← map_mul, map_inv (Alg.unitOf FullAdeleRing)] at this
    simpa only [← map_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, map_one, Units.val_one, vecMul_one] using this
  have cont := s.continuous_mat
  obtain ⟨r, near⟩ := (Padic.denseRange_ratCast P.p.1).mem_nhds <| Eventually.curry_nhds <| eventually_all.2 fun a => ContinuousAt.eventually_lt
    (f := fun z : ℚ_[P.p.1] × _ => ‖(z.1 * ((fun a => j (y (.inr a))) ᵥ* (s.mat (Addr.single _ (Finset.notMem_empty (P.under baseFieldEmbedding₂)) z.2) * s.mat (Alg.of FullAdeleRing δ.1))) a - j (y (.inl a))) / P.p‖)
    (g := fun _ => 1) (x₀ := (t, Addr.fin _ (Finset.notMem_empty _) (g * (s.sl (ofInt k)).1 * g⁻¹).1)) (by fun_prop) (by fun_prop) (by
      simp only [back]
      exact (norm_eq_zero.2 (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (congrFun q a))))).trans_lt one_pos)
  refine Eventually.mono near fun x h γ z => ⟨r, fun a => ?_⟩
  have l := (h a).le
  simp only [← z, ← Addr.fin_addr (Finset.notMem_empty _) γ, back, ← map_mul] at l
  convert integral_of_norm (P := P) (i := i) (a := (r * ∑ b, y (.inr b) * f (matM (γ * δ.1) b a) - y (.inl a)) / P.p) (by
    rw [← norm]; simpa [-_root_.map_mul, j.map_mul, vecMul, dotProduct, mat] using l)
  generalize γ * δ.1 = d
  simp [row, mul_apply, algebraicMatrixRep, ← e]

end SteinbergForms.Legs.Hecke
