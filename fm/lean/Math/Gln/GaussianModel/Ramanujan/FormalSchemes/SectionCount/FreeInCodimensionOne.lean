import Mathlib

namespace RamanujanBound.Formal.Count
open Submodule MvPolynomial
variable {P S L : Type*} [CommRing P] [CommRing S] [AddCommGroup L] [Module P L]

theorem mem_map_of_flat {f : P →+* S} (h : f.Flat) {J K : Ideal P} {a : P} (c : ∀ z, a * z ∈ J → z ∈ K) {φ : S} (m : f a * φ ∈ J.map f) :
    φ ∈ K.map f := by
  algebraize [f]
  obtain ⟨n, s, g, e⟩ := mem_span_set'.1 m
  choose j hj ej using fun i => (g i).2
  obtain ⟨l, b, y, e, z⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := P) (f := Fin.cons (-a) j) (x := Fin.cons φ s)
    (by simp [Fin.sum_univ_succ, Algebra.smul_def, RingHom.algebraMap_toAlgebra, ej, ← e, mul_comm (s _)])
  rw [show φ = _ from e 0]
  refine sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (c _ ?_))
  have := z i
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_mul, neg_add_eq_zero] at this
  exact this ▸ sum_mem fun _ _ => J.mul_mem_right _ (hj _)

theorem exists_le_of_monomial_mul {σ : Type*} {s : Set (σ →₀ ℕ)} {α γ : σ →₀ ℕ} {z : MvPolynomial σ P}
    (h : monomial α 1 * z ∈ Ideal.span ((monomial · (1 : P)) '' s)) (m : γ ∈ z.support) : ∃ β ∈ s, β ≤ α + γ :=
  mem_ideal_span_monomial_image.1 h _ (by simpa [coeff_monomial_mul] using m)

theorem mem_pair_of_X_pow_mul {σ : Type*} {i j l : σ} (a : l ≠ i) (b : l ≠ j) (M : ℕ) (z : MvPolynomial σ P)
    (h : X l ^ M * z ∈ Ideal.span {X i ^ M, X j ^ M}) : z ∈ Ideal.span {X i ^ M, X j ^ M} := by
  simp only [X_pow_eq_monomial, ← Set.image_pair (monomial · (1 : P))] at h ⊢
  exact mem_ideal_span_monomial_image.2 fun γ m => by simpa [a, b] using exists_le_of_monomial_mul h m

def Captures (q : P) (B : Submodule P L) : Prop := ∀ a b c : P, (∀ z, c * z ∈ Ideal.span {a, b} → z ∈ Ideal.span {a, b}) →
  ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, c • w = a • u + b • v → ∃ y ∈ B, ∃ z ∈ B, q • w = a • y + b • z

variable [IsDomain P] [UniqueFactorizationMonoid P] [Module.IsTorsionFree P L] {B B' : Submodule P L} {π : P}

theorem exists_free (h : B.FG) (pr : Prime π) :
    ∃ s : Finset L, ↑s ⊆ (B : Set L) ∧ LinearIndepOn P id (s : Set L) ∧ ∃ q, ¬ π ∣ q ∧ ∀ b ∈ B, q • b ∈ span P (s : Set L) := by
  classical
  obtain ⟨t, rfl⟩ := h
  obtain ⟨s, l, ⟨q, n, h⟩, min⟩ := exists_minimal_le_of_wellFoundedLT
    (fun s : Finset L => ∃ q, ¬ π ∣ q ∧ ∀ b ∈ span P (t : Set L), q • b ∈ span P (s : Set L)) t ⟨1, pr.not_dvd_one, by simp⟩
  refine ⟨s, fun _ m => subset_span (l m), linearIndepOn_finset_iff.2 fun c e i m => by_contra fun z => ?_, q, n, h⟩
  have : NormalizedGCDMonoid P := Classical.arbitrary _
  obtain ⟨g, eq, one⟩ := s.extract_gcd c ⟨i, m⟩
  obtain ⟨j, mj, nj⟩ : ∃ j ∈ s, ¬ π ∣ g j := by by_contra! d; exact pr.not_dvd_one (one ▸ Finset.dvd_gcd d)
  have e : ∑ i ∈ s, g i • i = 0 := (smul_eq_zero_iff_right (left_ne_zero_of_mul (eq i m ▸ z))).1 <| by
    rw [← e, Finset.smul_sum]; exact Finset.sum_congr rfl fun i m => by rw [smul_smul, ← eq i m]; rfl
  have : span P (s : Set L) ≤ (span P (s.erase j : Set L)).comap (LinearMap.lsmul P L (g j)) := span_le.2 fun i m => by
    by_cases d : i = j
    · rw [← s.add_sum_erase _ mj, add_eq_zero_iff_eq_neg] at e
      rw [d, SetLike.mem_coe, mem_comap, LinearMap.lsmul_apply, e]
      exact neg_mem (sum_mem fun _ m => smul_mem _ _ (subset_span m))
    · exact smul_mem (span P _) _ (subset_span (Finset.mem_erase.2 ⟨d, m⟩))
  simpa using min (y := s.erase j) ⟨g j * q, pr.not_dvd_mul nj n, fun b m => mul_smul (g j) q b ▸ this (h b m)⟩ (s.erase_subset j) mj

theorem exists_captures (h : B.FG) (pr : Prime π) : ∃ q, ¬ π ∣ q ∧ Captures q B := by
  obtain ⟨s, l, ind, q, n, h⟩ := exists_free h pr
  refine ⟨q, n, fun a b c r u mu v mv w mw e => ?_⟩
  choose! f _ h using fun b m => mem_span_finset.1 (h b m)
  have := linearIndepOn_finset_iffₛ.1 ind (fun i => a * f u i + b * f v i) (fun i => c * f w i) <| by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, id, h, mu, mv, mw]
    linear_combination (norm := module) -q • e
  choose! y z e using fun i m => Ideal.mem_span_pair.1 (r (f w i) (Ideal.mem_span_pair.2 ⟨f u i, f v i, by linear_combination this i m⟩))
  have mem (y : L → P) : ∑ i ∈ s, y i • i ∈ B := sum_mem fun _ m => smul_mem _ _ (l m)
  refine ⟨_, mem y, _, mem z, ?_⟩
  rw [← h w mw, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i m => by rw [← e i m]; module

theorem fg_of_pow_smul [IsNoetherianRing P] (h : B'.FG) (pr : Prime π) {v : P} (n : ¬ π ∣ v)
    (l : ∀ b ∈ B, (∃ M : ℕ, π ^ M • b ∈ B') ∧ ∃ M : ℕ, v ^ M • b ∈ B') : B.FG := by
  obtain ⟨q, d, c⟩ := exists_captures h pr
  refine fg_of_fg_map_injective (LinearMap.lsmul P L q) (smul_right_injective L fun z => d (z ▸ dvd_zero _)) (h.of_le (map_le_iff_le_comap.2 fun b m => ?_))
  obtain ⟨⟨M, x⟩, N, y⟩ := l b m
  obtain ⟨u, m, _, _, e⟩ := c (π ^ M) 0 (v ^ N) (fun z => by
    simpa [Ideal.mem_span_singleton] using pr.pow_dvd_of_dvd_mul_left (b := z) M (mt pr.dvd_of_dvd_pow n)) _ y _ y _ x (by module)
  rw [zero_smul, add_zero, smul_comm, smul_right_inj (pow_ne_zero _ pr.ne_zero)] at e
  rwa [← e] at m

theorem exists_coprime {k σ : Type*} [Field k] [Infinite k] [Nontrivial σ] (Q : ℕ → Submodule k (MvPolynomial σ k))
    (hom : ∀ n, ∀ q ∈ Q n, q.IsHomogeneous n) (mul : ∀ m n g, g.IsHomogeneous m → ∀ q ∈ Q n, (g : MvPolynomial σ k) * q ∈ Q (m + n))
    (h : ∀ π, Prime π → ∃ n, ∃ q ∈ Q n, ¬ π ∣ q) : ∃ w > 0, ∃ u ∈ Q w, ∃ v ∈ Q w, u ≠ 0 ∧ IsRelPrime u v := by
  classical
  obtain ⟨i, j, d⟩ := exists_pair_ne σ
  have ev (π) (pr : Prime π) : ∀ᶠ n in Filter.atTop, ∃ q ∈ Q n, ¬ π ∣ q := by
    obtain ⟨n, q, m, z⟩ := h π pr
    obtain ⟨l, y⟩ : ∃ l, ¬ π ∣ X l := by
      by_contra! a
      exact d (X_dvd_X.1 ((pr.irreducible.dvd_symm X_prime.irreducible (a i)).trans (a j)))
    exact (Filter.eventually_ge_atTop n).mono fun N le =>
      ⟨_, Nat.sub_add_cancel le ▸ mul _ _ _ (isHomogeneous_X_pow l (N - n)) q m, pr.not_dvd_mul (mt pr.dvd_of_dvd_pow y) z⟩
  have pow {n q} (m : q ∈ Q n) {N} (pos : 0 < N) : q ^ N ∈ Q (n * N) := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 pos
    exact mul _ _ _ ((hom n q m).pow N) q m
  obtain ⟨a, pa, u, mu, z⟩ := ((Filter.eventually_gt_atTop 0).and (ev (X i) X_prime)).exists
  have z : u ≠ 0 := fun e => z (e ▸ dvd_zero _)
  let s := (UniqueFactorizationMonoid.factors u).toFinset
  obtain ⟨b, pb, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun π : s =>
    ev π (UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.1 π.2)))).exists
  obtain ⟨v, h⟩ := exists_forall_notMem_of_forall_ne_top (fun π : s => ((Ideal.span {π.1}).restrictScalars k).comap (Q b).subtype) fun π e =>
    let ⟨q, m, n⟩ := h π; n (Ideal.mem_span_singleton.1 (eq_top_iff'.1 e ⟨q, m⟩))
  refine ⟨a * b, by positivity, _, pow mu pb, _, mul_comm a b ▸ pow v.2 pa, pow_ne_zero _ z,
    .pow (WfDvdMonoid.isRelPrime_of_no_irreducible_factors (by simp [z]) fun π ir du dv => ?_)⟩
  obtain ⟨q, m, e⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd z ir du
  exact h ⟨q, Multiset.mem_toFinset.2 m⟩ (Ideal.mem_span_singleton.2 (e.symm.dvd.trans dv))

end RamanujanBound.Formal.Count
