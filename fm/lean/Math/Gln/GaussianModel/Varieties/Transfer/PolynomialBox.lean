import Mathlib
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial
open scoped Polynomial
variable {K L : Type} [CommRing K] {G G' : MvPolynomial L K} {l : L} {p : K[X]} {n n' : L → ℕ}

variable (K) in
def box (n : L → ℕ) : Submodule K (MvPolynomial L K) := restrictSupport K {m | ∀ l, m l < n l}

theorem mem_box : G ∈ box K n ↔ ∀ m ∈ G.support, ∀ l, m l < n l := Iff.rfl

theorem box_mono (h : ∀ l, n l ≤ n' l) : box K n ≤ box K n' := fun _ k => mem_box.2 fun m e l => (mem_box.1 k m e l).trans_le (h l)

theorem monomial_mem_box {m : L →₀ ℕ} (c : K) (h : ∀ l, m l < n l) : monomial m c ∈ box K n :=
  mem_box.2 fun _ e => Finset.mem_singleton.1 (support_monomial_subset e) ▸ h

theorem box_le {Y : Submodule K (MvPolynomial L K)} (h : ∀ m : L →₀ ℕ, (∀ l, m l < n l) → monomial m 1 ∈ Y) : box K n ≤ Y := by
  rw [box, restrictSupport_eq_span, Submodule.span_le]; rintro _ ⟨m, e, rfl⟩; exact h m e

theorem mem_box_of_degreeOf (h : ∀ l, G.degreeOf l < n l) : G ∈ box K n := mem_box.2 fun _ e l => (monomial_le_degreeOf l e).trans_lt (h l)

theorem mem_box_of_totalDegree (h : ∀ l, G.totalDegree < n l) : G ∈ box K n := mem_box_of_degreeOf fun l => (degreeOf_le_totalDegree ..).trans_lt (h l)

theorem totalDegree_le_of_mem_box [Fintype L] (h : G ∈ box K n) : G.totalDegree ≤ ∑ l, n l :=
  Finset.sup_le fun m e => by rw [Finsupp.sum_fintype _ _ (by simp)]; exact Finset.sum_le_sum fun l _ => (mem_box.1 h m e l).le

theorem totalDegree_aeval_le {L' : Type} {f : L → MvPolynomial L' K} {d} (h : ∀ l, (f l).totalDegree ≤ d) : (aeval f G).totalDegree ≤ d * G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m e => ?_
  grw [totalDegree_mul, algebraMap_eq, totalDegree_C, zero_add, totalDegree_finsetProd, ← le_totalDegree e, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by grw [totalDegree_pow, h l, mul_comm]

variable [DecidableEq L]

def along (l : L) : MvPolynomial L K →ₐ[K] (MvPolynomial L K)[X] := aeval fun k => if k = l then .X else .C (X k)

@[simp] theorem along_X (k) : along (K := K) l (X k) = if k = l then .X else .C (X k) := aeval_X ..

@[simp] theorem eval_along : (along l G).eval (X l) = G := by
  induction G using MvPolynomial.induction_on with
  | C => simp [along]
  | add => simp [*]
  | mul_X _ k => by_cases e : k = l <;> simp [*]

theorem along_aeval : along l (Polynomial.aeval (X l) p) = p.map (C : K →+* MvPolynomial L K) := by
  rw [← Polynomial.aeval_algHom_apply]; simp; rfl

variable (K) in
def free (l : L) : Subalgebra K (MvPolynomial L K) := AlgHom.equalizer (along l) Polynomial.CAlgHom

theorem mem_free : G ∈ free K l ↔ along l G = .C G := Iff.rfl

theorem X_mem_free {k} (h : k ≠ l) : X k ∈ free K l := by simp [mem_free, h]

theorem rename_mem_free {σ : Type} {ι : σ → L} (h : ∀ s, ι s ≠ l) (f : MvPolynomial σ K) : rename ι f ∈ free K l := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (free K l).algebraMap_mem a
  | add _ _ a b => simpa using add_mem a b
  | mul_X _ k a => simpa using mul_mem a (X_mem_free (h k))

theorem erase_mem_free (m : L →₀ ℕ) (c) : monomial (m.erase l) c ∈ free K l := by
  rw [monomial_eq]
  exact mul_mem ((free K l).algebraMap_mem c) (prod_mem fun k e => pow_mem (X_mem_free (by simp_all)) _)

theorem monomial_split (l : L) (m : L →₀ ℕ) (c : K) : monomial m c = monomial (m.erase l) c * X l ^ m l := by
  rw [← monomial_add_single, Finsupp.erase_add_single]

theorem degree_along_lt (h : G ∈ box K n) : (along l G).degree < n l := by
  refine Polynomial.mem_degreeLT.1 (box_le (Y := ((Polynomial.degreeLT _ (n l)).restrictScalars K).comap (along l).toLinearMap) (fun m e => ?_) h)
  refine Polynomial.mem_degreeLT.2 (show (along l _).degree < _ from ?_)
  rw [monomial_split l, map_mul, mem_free.1 (erase_mem_free ..), map_pow, along_X, ite_eq_left rfl]
  exact (Polynomial.degree_C_mul_X_pow_le ..).trans_lt (mod_cast e l)

theorem thin {s : Set (MvPolynomial L K)} {h f} (hs : s ⊆ free K l) (hh : h ∈ free K l) (hf : f ∈ free K l) (b : G ∈ box K n)
    (m : G ∈ Ideal.span s ⊔ .span {(h * X l - f) ^ n l}) : ∃ N : ℕ, h ^ N * G ∈ Ideal.span s := by
  let q := Ideal.Quotient.mk (Ideal.span s)
  let θ := (algebraMap _ (Localization.Away (q h))).comp q
  suffices θ G = 0 by
    obtain ⟨⟨_, N, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers (q h)) _ _).1 this
    exact ⟨N, Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using e)⟩
  obtain _ | _ := subsingleton_or_nontrivial (Localization.Away (q h))
  · subsingleton
  obtain ⟨v, hv⟩ : ∃ v, θ h * v = 1 := (IsLocalization.Away.algebraMap_isUnit (q h)).exists_right_inv
  have d : Ideal.span s ⊔ .span {(h * X l - f) ^ n l} ≤
      (Ideal.span {(Polynomial.X - .C (v * θ f)) ^ n l}).comap ((Polynomial.mapRingHom θ).comp (along l).toRingHom) := by
    refine sup_le (Ideal.span_le.2 fun x e => ?_) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ?_))
    · have : θ x = 0 := by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span e), map_zero]
      simp [mem_free.1 (hs e), this]
    · rw [map_pow]
      refine pow_dvd_pow_of_dvd ⟨.C (θ h), ?_⟩ _
      have := congr(Polynomial.C $hv)
      simp [mem_free.1 hh, mem_free.1 hf, -Polynomial.X_mul_C] at this ⊢
      linear_combination .C (θ f) * this
  have z : (along l G).map θ = 0 := by_contra fun z => ((Polynomial.monic_X_sub_C _).pow _).not_dvd_of_degree_lt z (by
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C _).pow _).ne_zero, (Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact Polynomial.degree_map_le.trans_lt (degree_along_lt b)) (Ideal.mem_span_singleton.1 (d m))
  simpa using congr(($z).eval (θ (X l)))

def remOn (l : L) (p : K[X]) : MvPolynomial L K →ₗ[K] MvPolynomial L K :=
  (Polynomial.leval (X l) ∘ₗ Polynomial.modByMonicHom (p.map C)).restrictScalars K ∘ₗ (along l).toLinearMap

theorem remOn_apply : remOn l p G = (along l G %ₘ p.map C).eval (X l) := by simp [remOn]

theorem remOn_mul (h : G' ∈ free K l) : remOn l p (G' * G) = G' * remOn l p G := by
  simp [remOn_apply, mem_free.1 h, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic]

theorem dvd_sub_remOn : Polynomial.aeval (X l) p ∣ G - remOn l p G := by
  have := Polynomial.eval_dvd (x := X l) (Polynomial.dvd_modByMonic_sub (along l G) (p.map C))
  rwa [Polynomial.eval_sub, ← remOn_apply, ← along_aeval (l := l), eval_along, eval_along, dvd_sub_comm] at this

theorem remOn_eq_zero (m : p.Monic) : remOn l p G = 0 ↔ Polynomial.aeval (X l) p ∣ G := by
  refine ⟨fun z => by simpa [z] using dvd_sub_remOn (l := l) (p := p) (G := G), fun d => ?_⟩
  rw [remOn_apply, (Polynomial.modByMonic_eq_zero_iff_dvd (m.map _)).2 (along_aeval (l := l) (p := p) ▸ map_dvd _ d), Polynomial.eval_zero]

theorem remOn_monomial (h : p.Monic) {m : L →₀ ℕ} {n} (e : m l < n) :
    remOn l p (monomial m 1) = ∑ q : Fin n, monomial (m.update l q) ((.X ^ m l %ₘ p).coeff q) := by
  have : remOn l p (X l ^ m l) = Polynomial.aeval (X l) (.X ^ m l %ₘ p) := by
    rw [remOn_apply, ← Polynomial.aeval_X_pow (R := K), along_aeval, ← Polynomial.map_modByMonic _ h, ← along_aeval (l := l), eval_along]
  rw [monomial_split l, remOn_mul (erase_mem_free ..), this, Polynomial.aeval_eq_sum_range' (n := n), Finset.sum_range, Finset.mul_sum]
  · simp [← monomial_add_single, Finsupp.update_eq_erase_add_single, smul_monomial]
  · exact (Polynomial.natDegree_modByMonic_le_left.trans (Polynomial.natDegree_X_pow_le _)).trans_lt e

theorem remOn_mem_box (h : p.Monic) (b : G ∈ box K n) : remOn l p G ∈ box K n := box_le (Y := (box K n).comap (remOn l p)) (fun m e => by
  rw [Submodule.mem_comap, remOn_monomial h (e l)]
  exact sum_mem fun q _ => monomial_mem_box _ fun k => by by_cases a : k = l <;> simp [*]) b

variable (K) in
def leaf (n : L → ℕ) (l : L) (p : K[X]) : Submodule K (MvPolynomial L K) := box K n ⊓ (remOn l p).ker

variable [Fintype L]

theorem mem_iSup_leaf {p : L → K[X]} (h : ∀ l, (p l).Monic) (b : G ∈ box K n) (m : G ∈ ⨆ l, Ideal.span {Polynomial.aeval (X l : MvPolynomial L K) (p l)}) :
    G ∈ ⨆ l, leaf K n l (p l) := by
  rw [← Ideal.span_range_eq_iSup] at m
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  clear m
  generalize (Finset.univ : Finset L) = s at e
  induction s using Finset.induction generalizing G c with
  | empty => simp [← e]
  | insert l s ne ih =>
    have z : remOn l (p l) G = ∑ k ∈ s, remOn l (p l) (c k) * Polynomial.aeval (X k) (p k) := by
      rw [← e, map_sum, Finset.sum_insert ne, (remOn_eq_zero (h l)).2 (dvd_mul_left ..), zero_add]
      refine Finset.sum_congr rfl fun k m => ?_
      rw [mul_comm, remOn_mul, mul_comm]
      exact Algebra.adjoin_singleton_le (X_mem_free (ne_of_mem_of_not_mem m ne)) (Polynomial.aeval_mem_adjoin_singleton K (X k : MvPolynomial L K))
    have r := remOn_mem_box (l := l) (h l) b
    rw [← sub_add_cancel G (remOn l (p l) G)]
    exact add_mem (Submodule.mem_iSup_of_mem l ⟨sub_mem b r, (remOn_eq_zero (h l)).2 dvd_sub_remOn⟩) (ih r _ z.symm)

theorem mem_of_grid {R A : Type} [CommRing R] [Fintype A] {x : L → A → R} {Z : Ideal R} {G : R} (h : ∀ a : L → A, G ∈ (⨆ l, Ideal.span {x l (a l)}) ⊔ Z)
    (c : ∀ l, Pairwise fun a b => IsCoprime (x l a) (x l b)) : G ∈ (⨆ l, Ideal.span {∏ a, x l a}) ⊔ Z := by
  classical
  set J := (⨆ l, Ideal.span {∏ a, x l a}) ⊔ Z
  have k (l) : ∏ a, x l a ∈ J := Ideal.mem_sup_left (Ideal.mem_iSup_of_mem l (Ideal.subset_span rfl))
  by_contra n
  obtain ⟨M, _, le⟩ := Ideal.exists_le_maximal (J.colon {G}) (by simpa [Ideal.eq_top_iff_one])
  choose a _ m using fun l => Ideal.IsPrime.prod_mem_iff.1 (le (Submodule.mem_colon_singleton.2 (J.mul_mem_right G (k l))))
  have : (⨆ l, Ideal.span {x l (a l)}) ⊔ Z ≤ J.colon {∏ l, ∏ b ∈ {a l}ᶜ, x l b} := by
    refine sup_le (iSup_le fun l => (Ideal.span_singleton_le_iff_mem _).2 (Submodule.mem_colon_singleton.2 (J.mem_of_dvd ?_ (k l)))) (le_sup_right.trans Ideal.le_colon)
    rw [Fintype.prod_eq_mul_prod_compl (a l)]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun l => ∏ b ∈ {a l}ᶜ, x l b) (Finset.mem_univ l))
  have : ∏ l, ∏ b ∈ {a l}ᶜ, x l b ∈ M := le (by simpa [mul_comm] using this (h a))
  simp only [Ideal.IsPrime.prod_mem_iff] at this
  obtain ⟨l, -, b, ne, e⟩ := this
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (c l (by simpa using ne)) e (m l)

end GaussianVarieties.Transfer
