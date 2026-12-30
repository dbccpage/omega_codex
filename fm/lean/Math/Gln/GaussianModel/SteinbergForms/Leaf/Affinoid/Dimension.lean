import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicLevels
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.DiscsTaylorSeries
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.SpecialFibreDimension

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid MvPolynomial

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n : ℕ} {s : Stage} {Y : Set (Pt n)} {f : Pt n → Cl} {ι κ : Type} [Finite ι] {t : ι → Pt n → Cl} {ε : ℝ≥0}

theorem Rigid.Inside.exists_radical (h : Inside Y) (a : s.Analytic Y f) (p : 0 < ε) : ∃ g, (g ∈ radicals Y ∧ s.Analytic Y g) ∧ ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε := by
  obtain ⟨W, l, _, _, t, M, r⟩ := h.exists_model s
  let B := (radicals Y).restrictScalars s.1.int ⊓ s.ring Y
  have L : Algebra.adjoin _ (.range t) ≤ B := le_inf (Algebra.adjoin_le (Set.range_subset_iff.2 fun j => (r j).1)) (M.le_subset l)
  have P {g} (m : g ∈ s.polys n) : g ∈ near Y B := near_mono (frac_le L ⟨(radicals Y).algebraMap_mem _, const_hull (by simp)⟩) (near_subset l (M.mem.2 (.of_polys m)))
  refine ((of_near (A := B) fun ε p => ?_).2 ε p).imp fun _ => .imp_left (.imp_right Stage.mem_ring.1)
  obtain ⟨g, x, d, y, k⟩ := a ε p
  obtain ⟨e, i, b⟩ := (P y).2 _ inv_ell_pos
  have u (z m) := (k z m).1.trans (eq_left ((b z m).trans_lt (inv_ell_lt.trans_le (k z m).1))).ge
  have o (z m) := ne_of_le one_pos (u z m)
  have j := ((Stage.mem_ring.1 i.2).inv one_pos u).mem
  have j := mem_near (A := B) ⟨fun _ _ φ F a b c d => eq_inv_of_mul_eq_one_left (a := φ e⁻¹) (b := φ e)
    (by rw [← map_mul, a (e⁻¹ * e) 1 fun z m => inv_mul_cancel₀ (o z m), map_one]) ▸ inv_mem (i.1 φ F a b c d), j⟩ j.1
  refine ⟨_, mul_mem (P x) (mul_mem j (inv_near (mul_mem (P y) j) inv_ell_lt fun z m => ?_)), fun z m => by simpa [o z m, div_eq_mul_inv] using (k z m).2⟩
  grw [← div_eq_mul_inv, Pi.div_apply, one_sub_div (o z m), nnnorm_div, ← u z m, div_one, flip_le (b z m)]

variable [NeZero n]

theorem Rigid.card_lt {K R : Type} [Field K] [CommRing R] [Algebra K R] (φ : (Pt n → Cl) →+* R) (e : ∀ f g, (∀ z ∈ Y, f z = g z) → φ f = φ g)
    (c : ∀ c, ∃ k, algebraMap K R k = φ fun _ => c) {t : ι → R} (m : ∀ i, t i ∈ Algebra.adjoin K (φ '' radicals Y)) (h : AlgebraicIndependent K t) : Nat.card ι < 2 * n := by
  obtain ⟨E, _, _, ψ, o⟩ := exists_field K ((nonZeroDivisors (MvPolynomial ι K)).map (aeval t)) fun ⟨F, p, e⟩ => nonZeroDivisors.ne_zero p (h.eq_zero_of_aeval_eq_zero F e)
  let L (i j : Fin n) := ψ (φ (·.log i j))
  obtain ⟨p, H⟩ : ∃ p : Fin n × Fin n, ∀ i j, L i j = L i p.2 * L p.1 j / L p.1 p.2 := by
    by_cases! h : ∀ i j, L i j = 0; · exact ⟨0, by simp [h]⟩
    obtain ⟨a, b, h⟩ := h
    exact ⟨(a, b), fun i j => eq_div_of_mul_eq h (by simp only [L, ← map_mul]; congr 2; exact funext (·.minor ..))⟩
  let x (k) := L (cross p k).1.1 (cross p k).1.2
  let F := algebraicClosure (IntermediateField.adjoin K (.range x)) E
  have X (q) := F.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨(cross p).symm q, rfl⟩⟩
  simp only [IntermediateField.algebraMap_apply, x, Equiv.apply_symm_apply] at X
  have A : Algebra.adjoin K (φ '' radicals Y) ≤ (F.toSubalgebra.restrictScalars K).comap ψ := Algebra.adjoin_le <| Set.forall_mem_image.2 fun f m =>
    m (ψ.toRingHom.comp φ) F.toSubfield (fun f g h => congrArg ψ (e f g h)) (fun _ m p => IsIntegral.of_pow (Nat.pos_of_ne_zero p))
      (fun a => let ⟨k, e⟩ := c a; show ψ (φ _) ∈ F by rw [← e, ψ.commutes]; exact (F.restrictScalars K).algebraMap_mem k)
      fun i j => (H i j).symm.subst (motive := (· ∈ F)) (div_mem (mul_mem (X ⟨(i, _), .inr rfl⟩) (X ⟨(_, j), .inl rfl⟩)) (X ⟨p, .inl rfl⟩))
  obtain ⟨w, m, k⟩ := exchange (x := (ψ <| t ·)) (algebraicIndependent_iff.2 fun F e => by_contra fun p =>
    o _ ⟨F, mem_nonZeroDivisors_of_ne_zero p, rfl⟩ ((comp_aeval_apply ..).trans e)) fun i =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 (show ψ (t i) ∈ F from A (m i)))
  choose f e using m
  have := Nat.card_le_card_of_injective f fun i j h => k.injective (by rw [← e, h, e])
  rw [Nat.card_fin] at this; have := NeZero.pos n; omega

theorem Rigid.exists_relation (l : 2 * n ≤ Nat.card ι) (m : ∀ i, t i ∈ radicals Y) : ∃ F : MvPolynomial ι Cl, F ≠ 0 ∧ ∀ z ∈ Y, F.eval (t · z) = 0 := by_contra fun h =>
  l.not_gt <| card_lt (K := Cl) (R := Y → Cl) (.pi fun z => Pi.evalRingHom _ z.1) (fun _ _ e => funext fun z => e z z.2) (⟨·, rfl⟩)
    (fun i => Algebra.subset_adjoin ⟨_, m i, rfl⟩) <| algebraicIndependent_iff.2 fun F e => by_contra fun p =>
      h ⟨F, p, fun z m => (aeval_apply (fun i (z : Y) => t i z) F ⟨z, m⟩).symm.trans (congrFun e ⟨z, m⟩)⟩

namespace Bounded

variable (h : Bounded Y)
include h

theorem exists_algebraic (s : Stage) : ∃ B : Subalgebra s.1.field (Pt n → Cl), (∀ g ∈ B, s.Analytic Y g) ∧
    (∀ f, s.Analytic Y f → ∀ ε > (0 : ℝ≥0), ∃ g ∈ B, ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε) ∧
    ∀ (ι : Type) [Finite ι] (t : ι → Pt n → Cl), 2 * n ≤ Nat.card ι → (∀ i, t i ∈ B) → ∃ F : MvPolynomial ι Cl, F ≠ 0 ∧ ∀ z ∈ Y, F.eval (t · z) = 0 :=
  ⟨(radicals Y).restrictScalars _ ⊓ ⟨(s.ring Y).toSubsemiring, fun c => const_hull c.2⟩, fun _ m => Stage.mem_ring.1 m.2,
    fun _ a _ p => (h.inside.exists_radical a p).imp fun _ h => ⟨⟨h.1.1, h.1.2.mem⟩, h.2⟩, fun _ _ _ l m => exists_relation l fun i => (m i).1⟩

theorem exists_relations [Fintype κ] (l : 2 * n ≤ Nat.card ι) {b : κ → Pt n → Cl} (a : ∀ k, Analytic Y (b k)) (e : 0 < ε) : ∃ (g : κ → Pt n → Cl) (N : ℕ),
    (∀ k, Analytic Y (g k) ∧ ∀ z ∈ Y, ‖b k z - g k z‖₊ ≤ ε) ∧
      ∀ c : ι → κ → Cl, ∃ F : MvPolynomial ι Cl, F ≠ 0 ∧ F.totalDegree ≤ N ∧ ∀ z ∈ Y, F.eval (fun i => ∑ k, c i k * g k z) = 0 := by
  choose s a using a
  choose g m b using fun k => h.inside.exists_radical (a k) e
  refine ⟨g, exists_and_left.2 ⟨fun k => ⟨⟨_, (m k).2⟩, b k⟩, ?_⟩⟩
  by_contra! H; choose c H using H
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  let i : Germ (𝒰 : Filter ℕ) Cl →+* Germ (𝒰 : Filter ℕ) (Y → Cl) := ⟨⟨⟨Germ.map fun c _ => c, rfl⟩, by rintro ⟨⟩ ⟨⟩; rfl⟩, rfl, by rintro ⟨⟩ ⟨⟩; rfl⟩
  let := i.toAlgebra
  let π := Germ.coeRingHom (R := Y → Cl) (𝒰 : Filter ℕ)
  refine l.not_gt <| Rigid.card_lt (K := Germ (𝒰 : Filter ℕ) Cl) (π.comp (.pi fun _ => .pi fun z => Pi.evalRingHom _ z.1))
    (fun _ _ e => congrArg π (funext₂ fun _ z => e z z.2)) (fun c => ⟨(fun _ : ℕ => c), rfl⟩) (t := fun i => π (∑ k, fun N z => c N i k * g k z))
    (fun i => map_sum π .. ▸ sum_mem fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (Germ.ofFun (c · i k))) (Algebra.subset_adjoin (Set.mem_image_of_mem _ (m k).1))) <|
    algebraicIndependent_iff.2 fun F e => ?_
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective (Germ.coeRingHom _) Quot.mk_surjective F
  have e : π (F.eval₂ (.compLeft (algebraMap Cl _) ℕ) fun i => ∑ k, fun N z => c N i k * g k z) = 0 := by rw [← e, aeval_def, eval₂_map, eval₂_comp_left]; rfl
  ext d; rw [coeff_map]
  refine Germ.coe_eq.2 (((Germ.coe_eq.1 e).and (Ultrafilter.of_le _ (eventually_ge_atTop F.totalDegree))).mono fun N ⟨e, l⟩ => ?_)
  suffices F.map (Pi.evalRingHom _ N) = 0 by simpa [coeff_map] using congr(($this).coeff d)
  by_contra p
  obtain ⟨z, m, o⟩ := H N _ p ((Finset.sup_mono (support_map_subset ..)).trans l)
  exact o (by rw [eval_map]; simpa [eval₂_eq] using congrFun e ⟨z, m⟩)

theorem card_lt {l : Filter (Pt n)} [l.NeBot] (m : Y ∈ l) (a : ∀ i, Analytic Y (t i)) (k : Free l t) : Nat.card ι < 2 * n := lt_of_not_ge fun c => by
  choose s a using a
  choose g i b using fun k => h.inside.exists_radical (a k) inv_ell_pos
  obtain ⟨F, p, e⟩ := exists_relation c fun j => (i j).1
  obtain ⟨z, o, m⟩ := (((free_congr k fun i => mem_of_superset m fun z m => (b i z m).trans_lt inv_ell_lt).nnnorm_eval F).and m).exists
  exact p (by simpa [e z m, MvPolynomial.ext_iff] using o.ge)

end Bounded

end SteinbergForms.Leaf
