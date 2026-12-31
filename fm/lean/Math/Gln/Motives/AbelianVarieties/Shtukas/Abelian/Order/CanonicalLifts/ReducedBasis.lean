import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.HilbertSchmidtNorm
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Module Submodule Filter
open scoped RealInnerProductSpace

theorem exists_reduced (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (U : Submodule ℝ V) (C : Submodule ℤ V), finrank ℝ U ≤ n → (∀ c ∈ C, c ∈ U) →
      (∃ ε > 0, ∀ c ∈ C, c ≠ 0 → ε ≤ ‖c‖) → ∃ b : Fin n → V, (∀ k, b k ∈ C) ∧
      ∀ x ∈ C, ∃ a : Fin n → ℤ, ∑ k, a k • b k = x ∧ ∀ k, ‖a k • b k‖ ≤ K * ‖x‖ := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun U C hU hC _ => ⟨0, fun k => k.elim0, fun c hc => ?_⟩⟩
    have : U = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hU)
    simp [show c = 0 by simpa [this] using hC c hc]
  | succ n ih =>
    obtain ⟨K, K0, ih⟩ := ih
    refine ⟨1 + (n + 1) * (8 * K), by positivity, ?_⟩
    rintro U C hU hC ⟨ε, hε, disc⟩
    by_cases triv : ∀ c ∈ C, c = 0
    · exact ⟨0, fun k => C.zero_mem, fun c hc => by simp [triv c hc]⟩
    push Not at triv
    obtain ⟨v, vC, v0, least⟩ : ∃ v ∈ C, v ≠ 0 ∧ ∀ c ∈ C, c ≠ 0 → 2 / 3 * ‖v‖ ≤ ‖c‖ := by
      let S := (‖·‖) '' {c | c ∈ C ∧ c ≠ 0}
      have ne : S.Nonempty := Set.Nonempty.image _ triv
      have lo : ∀ x ∈ S, ε ≤ x := by rintro _ ⟨c, h, rfl⟩; exact disc c h.1 h.2
      have := le_csInf ne lo
      obtain ⟨_, ⟨v, hv, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < 3 / 2 * sInf S by linarith)
      refine ⟨v, hv.1, hv.2, fun c a b => ?_⟩
      have : sInf S ≤ ‖c‖ := csInf_le ⟨ε, lo⟩ ⟨c, ⟨a, b⟩, rfl⟩
      linarith
    have vp : 0 < ‖v‖ := norm_pos_iff.2 v0
    let t (c : V) := ⟪v, c⟫ / ‖v‖ ^ 2
    let π : V →ₗ[ℤ] V := (AddMonoidHom.mk' (fun c => c - t c • v) fun a b => by
      simp only [t, inner_add_right, add_div, add_smul]; abel).toIntLinearMap
    have hπ (c) : π c = c - t c • v := rfl
    have πv : π v = 0 := by simp [hπ, t, v0]
    have lift (c) : ∃ k : ℤ, ‖c - k • v‖ ≤ ‖π c‖ + ‖v‖ / 2 := by
      refine ⟨round (t c), ?_⟩
      rw [show c - round (t c) • v = π c + (t c - round (t c)) • v by
        rw [hπ, sub_smul, Int.cast_smul_eq_zsmul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_sub_round (t c)]
    have alt (c) (hc : c ∈ C) : (∃ k : ℤ, c = k • v) ∨ ‖v‖ / 6 ≤ ‖π c‖ := by
      obtain ⟨k, le⟩ := lift c
      by_cases e : c - k • v = 0
      · exact .inl ⟨k, sub_eq_zero.1 e⟩
      · have := least _ (C.sub_mem hc (C.smul_mem k vC)) e
        exact .inr (by linarith)
    have ker (c) (hc : c ∈ C) (e : π c = 0) : ∃ k : ℤ, c = k • v :=
      (alt c hc).resolve_right (by rw [e, norm_zero]; linarith)
    have big (c) (hc : c ∈ C) (e : π c ≠ 0) : ‖v‖ / 6 ≤ ‖π c‖ :=
      (alt c hc).resolve_left (by rintro ⟨k, rfl⟩; simp [πv] at e)
    obtain ⟨b, hb, sp⟩ := ih (U ⊓ (ℝ ∙ v)ᗮ) (C.map π)
      (Nat.le_of_lt_succ <| (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun le =>
        v0 (inner_self_eq_zero.1 (mem_orthogonal_singleton_iff_inner_right.1 (le (hC v vC)))))).trans_le hU)
      (by
        rintro _ ⟨c, hc, rfl⟩
        refine ⟨U.sub_mem (hC c hc) (U.smul_mem _ (hC v vC)), mem_orthogonal_singleton_iff_inner_right.2 ?_⟩
        simp [hπ, t, inner_sub_right, inner_smul_right, v0])
      ⟨‖v‖ / 6, by positivity, by rintro _ ⟨c, hc, rfl⟩; exact big c hc⟩
    have pre (k) : ∃ c ∈ C, π c = b k ∧ ‖c‖ ≤ 4 * ‖b k‖ := by
      by_cases z : b k = 0
      · exact ⟨0, C.zero_mem, by simp [z]⟩
      obtain ⟨c, hc, e⟩ := hb k
      obtain ⟨j, le⟩ := lift c
      have := big c hc (e ▸ z)
      exact ⟨_, C.sub_mem hc (C.smul_mem j vC), by simp [πv, e], by rw [← e]; linarith⟩
    choose c cC πc le using pre
    refine ⟨Fin.cons v c, Fin.cases vC cC, fun x hx => ?_⟩
    obtain ⟨a, e, small⟩ := sp _ ⟨x, hx, rfl⟩
    have πx : ‖π x‖ ≤ 2 * ‖x‖ := by
      grw [hπ, norm_sub_le, norm_smul, norm_div, norm_inner_le_norm, norm_pow, norm_norm]
      exact le_of_eq (by field_simp; ring)
    have each (k : Fin n) : ‖a k • c k‖ ≤ 8 * K * ‖x‖ := by
      have := (small k).trans (mul_le_mul_of_nonneg_left πx K0)
      rw [norm_zsmul ℝ] at this ⊢
      grw [le]; linarith
    obtain ⟨j, e⟩ := ker (x - ∑ k, a k • c k) (C.sub_mem hx (C.sum_mem fun k _ => C.smul_mem _ (cC k))) (by simp [πc, e])
    have h0 : 0 ≤ K * ‖x‖ := by positivity
    refine ⟨Fin.cons j a, by simp [Fin.sum_univ_succ, ← e], Fin.cases ?_ fun k => (each k).trans ?_⟩
    · grw [Fin.cons_zero, Fin.cons_zero, ← e, norm_sub_le, norm_sum_le_of_le _ fun k _ => each k]
      simp; linarith
    · nlinarith [norm_nonneg x, mul_nonneg n.cast_nonneg h0]

variable {g g' h : ℕ} {c₀ : ℝ}

theorem exists_reduced_homs (g g' : ℕ) : ∃ (n : ℕ) (K : ℝ), ∀ {w : Weil h c₀} (A : DeligneModule g w.p w.P w.j)
    (D : DeligneModule g' w.p w.P w.j), ∃ b : Fin n → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ, (∀ k, D.F * b k = b k * A.F) ∧
      ∀ u, D.F * u = u * A.F → ∃ a : Fin n → ℤ, ∑ k, a k • b k = u ∧
        ∀ k, (a k : ℝ) ^ 2 * max 1 |(nsq A.ψ D.ψ (b k) : ℝ)| ≤ K * |(nsq A.ψ D.ψ u : ℝ)| := by
  obtain ⟨K, K0, H⟩ := exists_reduced (EuclideanSpace ℝ (HomologyBasisIndex g' × HomologyBasisIndex g)) (finrank ℝ (EuclideanSpace ℝ (HomologyBasisIndex g' × HomologyBasisIndex g)))
  refine ⟨finrank ℝ (EuclideanSpace ℝ (HomologyBasisIndex g' × HomologyBasisIndex g)), K ^ 2, fun A D => ?_⟩
  have n {u} (lin : D.F * u = u * A.F) : |(nsq A.ψ D.ψ u : ℝ)| = ‖(pol A).intMatrixToEuclidean (pol D) u‖ ^ 2 :=
    (congrArg abs (hom lin).nsq).trans (abs_sq _)
  obtain ⟨b, hb, H⟩ := H ⊤ ((LinearMap.eqLocus (mulLeftLinearMap (HomologyBasisIndex g) ℤ D.F) (mulRightLinearMap (HomologyBasisIndex g') ℤ A.F)).map
    ((pol A).intMatrixToEuclidean (pol D))) (finrank_le _) (fun _ _ => trivial) ⟨1, one_pos, by rintro _ ⟨u, hu, rfl⟩; exact (hom hu).one_le⟩
  choose f lin e using hb
  refine ⟨f, lin, fun u hu => ?_⟩
  obtain ⟨a, sum, le⟩ := H _ ⟨u, hu, rfl⟩
  refine ⟨fun k => if b k = 0 then 0 else a k, (pol A).intVec_injective (pol D) ?_, fun k => ?_⟩
  · rw [← sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, e]; by_cases z : b k = 0 <;> simp [z]
  dsimp only
  split_ifs with z
  · simp; positivity
  rw [n hu, n (lin k), max_eq_right (one_le_pow₀ ((hom (lin k)).one_le (e k ▸ z))), e, ← sq_abs, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((norm_zsmul ℝ _ _).ge.trans (le k)) 2

theorem exists_basis {I : Index} {w : I → Weil h c₀} {F ψ : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {F' ψ' : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ}
    (ex : ∀ᶠ i in I.𝒰, ∃ A : DeligneModule g (w i).p (w i).P (w i).j, A.F = F i ∧ A.ψ = ψ i)
    (ex' : ∀ᶠ i in I.𝒰, ∃ D : DeligneModule g' (w i).p (w i).P (w i).j, D.F = F' i ∧ D.ψ = ψ' i) :
    ∃ (n : ℕ) (b : Fin n → I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (s : Fin n → ℝ), (∀ k, ∀ᶠ i in I.𝒰, F' i * b k i = b k i * F i) ∧
      (∀ k, I.SizeLE (fun i => nsq (ψ i) (ψ' i) (b k i)) (s k)) ∧ ∀ (u : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) t,
      (∀ᶠ i in I.𝒰, F' i * u i = u i * F i) → I.SizeLE (fun i => nsq (ψ i) (ψ' i) (u i)) t →
      ∃ a : Fin n → I → ℤ, (∀ k, I.SizeLE (fun i => a k i) ((t - s k) / 2)) ∧ ∀ᶠ i in I.𝒰, ∑ k, a k i • b k i = u i := by
  obtain ⟨n, K, H⟩ := exists_reduced_homs (h := h) (c₀ := c₀) g g'
  obtain ⟨b, H⟩ := I.skolem (P := fun i (b : Fin n → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) => (∀ k, F' i * b k = b k * F i) ∧
      ∀ u, F' i * u = u * F i → ∃ a : Fin n → ℤ, ∑ k, a k • b k = u ∧
        ∀ k, (a k : ℝ) ^ 2 * max 1 |(nsq (ψ i) (ψ' i) (b k) : ℝ)| ≤ K * |(nsq (ψ i) (ψ' i) u : ℝ)|) (by
    filter_upwards [ex, ex'] with i ⟨A, a, b⟩ ⟨D, c, d⟩
    simpa only [a, b, c, d] using H A D)
  have key (k : Fin n) : ∃ (f : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (s : ℝ), (∀ᶠ i in I.𝒰, F' i * f i = f i * F i) ∧
      I.SizeLE (fun i => nsq (ψ i) (ψ' i) (f i)) s ∧ ∀ (a : I → ℤ) t,
      I.SizeLE (fun i => (a i : ℝ) ^ 2 * max 1 |(nsq (ψ i) (ψ' i) (b i k) : ℝ)|) t →
      I.SizeLE (fun i => a i) ((t - s) / 2) ∧ ∀ᶠ i in I.𝒰, a i • f i = a i • b i k := by
    by_cases m : I.Moderate fun i => max 1 |(nsq (ψ i) (ψ' i) (b i k) : ℝ)|
    · obtain ⟨s, -, hs⟩ := m.exists_hasSize (.of_forall fun _ => le_max_left ..)
      refine ⟨fun i => b i k, s, H.mono fun _ H => H.1 k, hs.sizeLE.of_le (.of_forall fun _ => le_max_right ..),
        fun a t le => ⟨fun c hc => ?_, by simp⟩⟩
      filter_upwards [le.mul hs.inv.sizeLE (2 * c) (by linarith)] with i le
      rw [mul_inv_cancel_right₀ (by positivity), abs_pow, mul_assoc, two_mul, Real.exp_add, ← sq] at le
      exact le_of_sq_le_sq le (by positivity)
    refine ⟨0, 0, by simp, by simpa [nsq] using .zero 0, fun a t le => ?_⟩
    have z : ∀ᶠ i in I.𝒰, a i = 0 := (I.𝒰.em _).resolve_right fun ne => m (le.moderate.of_le (ne.mono fun i ne => by
      rw [abs_of_pos (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ne))))
    exact ⟨(Index.SizeLE.zero _).congr (z.mono fun i z => by simp [z]), z.mono fun i z => by simp [z]⟩
  choose f s lin size key using key
  refine ⟨n, f, s, lin, size, fun u t hu le => ?_⟩
  obtain ⟨a, H⟩ := I.skolem ((H.and hu).mono fun i H => H.1.2 _ H.2)
  have key (k : Fin n) := key k (fun i => a i k) t ((le.abs.const_mul K).of_le (H.mono fun i H => (abs_of_nonneg (by positivity)).trans_le (H.2 k)))
  refine ⟨_, fun k => (key k).1, ?_⟩
  filter_upwards [H, eventually_all.2 fun k => (key k).2] with i H e
  simpa only [e] using H.1

end ShtukaTheory.Abelian.Order.Lifts
