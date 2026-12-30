import Gln.GaussianModel.Ramanujan.Module.Symmetric.Functionals

noncomputable section
namespace RamanujanBound.Symmetric
open MvPolynomial Axes Finset Lines

variable {r : ℕ} (k : Fin (r + 1)) {J : Ideal (Pairs r)} {M : Type} [AddCommGroup M] [Module (Poly r) M] {Φ : Pairs r →ₗ[Poly r] M}

abbrev Chart := Localization.Away (elementary r k)

instance : IsDomain (Chart k) := IsLocalization.isDomain_localization <| powers_le_nonZeroDivisors_of_noZeroDivisors fun h => by
  simpa [elementary_eq, eval_monomial, (Nat.choose_pos k.is_le).ne'] using congr(eval 1 $h)

abbrev ChartPairs := MvPolynomial (Fin r × Fin 2) (Chart k)

def toChart : Pairs r →ₐ[Poly r] ChartPairs k := mapAlgHom (Algebra.ofId _ _)

theorem toChart_C (t) : toChart k (C t) = C (algebraMap _ _ t) := map_C ..

theorem exists_quotient (J : Ideal (Pairs r)) : ∃ (K : Type) (_ : CommRing K) (π : ChartPairs k →+* K) (q : Pairs r →+* K),
    IsUnit (q (C (elementary r k))) ∧ (∀ p ∈ J, q p = 0) ∧ (∀ p, π (toChart k p) = q p) ∧ (∀ p, π p = 0 ↔ p ∈ J.map (toChart k)) ∧
      Function.Surjective π := by
  have (P : Type) [CommRing P] (I : Ideal P) : ∃ (K : Type) (_ : CommRing K) (π : P →+* K), (∀ p, π p = 0 ↔ p ∈ I) ∧ Function.Surjective π :=
    ⟨_, _, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_surjective⟩
  obtain ⟨K, _, π, h⟩ := this _ (J.map (toChart k))
  refine ⟨K, _, π, π.comp (toChart k), ?_, fun p m => (h.1 _).2 (Ideal.mem_map_of_mem (toChart k) m), fun _ => rfl, h⟩
  rw [RingHom.comp_apply, RingHom.coe_coe, toChart_C]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Chart k) (elementary r k)).map C).map π

theorem toChart_mem {p} (h : ∀ (K : Type) [CommRing K] (q : Pairs r →+* K), IsUnit (q (C (elementary r k))) → (∀ p ∈ J, q p = 0) → q p = 0) :
    toChart k p ∈ J.map (toChart k) := by
  obtain ⟨K, _, π, q, u, z, e, i, -⟩ := exists_quotient k J
  rw [← i, e, h K q u z]

theorem Kills.extend [Module (Chart k) M] [IsScalarTower (Poly r) (Chart k) M] (h : Kills J Φ) :
    ∃ F : ChartPairs k →ₗ[Chart k] M, (∀ p ∈ J.map (toChart k), F p = 0) ∧ ∀ p, F (toChart k p) = Φ p := by
  have m (e) : toChart k (monomial e 1) = basisMonomials _ _ e := by simp [toChart]
  obtain ⟨F, e⟩ : ∃ F : ChartPairs k →ₗ[Chart k] M, F.restrictScalars (Poly r) ∘ₗ (toChart k).toLinearMap = Φ :=
    ⟨(basisMonomials _ _).constr ℕ fun e => Φ (monomial e 1), (basisMonomials _ _).ext fun e =>
      (congrArg _ (m e)).trans ((basisMonomials _ (Chart k)).constr_basis ℕ _ e)⟩
  replace e (p) : F (toChart k p) = Φ p := congr($e p)
  refine ⟨F, fun p hp => ?_, e⟩
  suffices ∀ q, F (p * q) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨p, hp, rfl⟩ := hp
    have : F ∘ₗ .mulLeft _ (toChart k p) = 0 := (basisMonomials _ _).ext fun d => by
      rw [← m, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, e]; exact h _ (J.mul_mem_right _ hp)
    exact fun q => congr($this q)
  | zero => simp
  | add _ _ _ _ a b => simp [add_mul, a, b]
  | smul c _ _ a => intro q; rw [smul_eq_mul, mul_comm c, mul_assoc, a]

theorem exists_scale (w : Equiv.Perm (Fin r)) : ∃ μ : (Fin r → ℤ) → ChartPairs k, (∀ d ∈ diag r, ∀ c, μ (d + c) = μ c) ∧
    ∀ c, ∀ t ∈ linesDeg r c, toChart k (second t) - (perm w).ring t • μ c ∈ (matched univ w).map (toChart k) := by
  have key (K : Type) [CommRing K] (q : Pairs r →+* K) (u : IsUnit (q (C (elementary r k)))) (h : ∀ p ∈ matched univ w, q p = 0) :
      ∃ χ : (Fin r → ℤ) → Kˣ, (∀ d ∈ diag r, ∀ c, χ (d + c) = χ c) ∧ ∀ c, ∀ t ∈ linesDeg r c, q (second t) = q (C ((perm w).ring t)) * χ c := by
    obtain ⟨l, hl, e⟩ := exists_ratios u h
    simp only [compl_univ, prod_empty, mul_one, ← Polynomial.C_1, ← map_mul, Polynomial.C_inj, ← Units.coe_prod, Units.val_eq_one] at e
    refine ⟨fun c => ∏ i, l i ^ c i, ?_, fun c t m => ?_⟩
    · rintro _ ⟨n, rfl⟩ c; simp [zpow_add, prod_mul_distrib, prod_zpow, e]
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | add _ _ _ _ a b => simp only [map_add, add_mul, a, b]
    | monomial d n e =>
      subst e
      induction d using Finsupp.induction with
      | zero => simp
      | single_add s m d _ _ ih =>
        obtain ⟨i, b⟩ := s
        simp only [monomial_single_add, map_mul, ih, map_pow, map_X, perm_X, hl i (mem_univ i), map_add, Pi.add_apply, zpow_add, prod_mul_distrib]
        rw [Fintype.prod_eq_single i (f := fun j => l j ^ wt (.single (i, b) m) j) fun j n => by simp [Finsupp.weight_single, n]]
        simp only [Finsupp.weight_single, Pi.smul_apply, Pi.single_eq_same, nsmul_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
        ring
  obtain ⟨K, _, π, q, u, z, hq, i, s⟩ := exists_quotient k (matched univ w)
  obtain ⟨χ, h, e⟩ := key K q u z
  choose s hs using s
  refine ⟨fun c => s (χ c), fun d m c => by simp only [h d m], fun c t m => ?_⟩
  rw [← i, map_sub, Algebra.smul_def, map_mul, hs, ← (toChart k).commutes, hq, hq, e c t m, algebraMap_eq, sub_self]

theorem split_graph (w : Equiv.Perm (Fin r)) : Split (Chart k) ((matched univ w).map (toChart k)) := by
  obtain ⟨μ, h, e⟩ := exists_scale k w
  obtain ⟨F, z, hF⟩ := (kills_graph w (h 1 one_mem_diag)).extend k
  refine ⟨F, z, fun p => ?_⟩
  induction p using MvPolynomial.induction_on' with
  | add p q a b => rw [map_add, add_sub_add_comm]; exact add_mem a b
  | monomial d a =>
    rw [show monomial d a = a • toChart k (second (monomial d 1)) by simp [toChart, smul_monomial], map_smul, ← smul_sub, hF,
      graph_second _ _ (monomial_mem d)]
    exact Submodule.smul_of_tower_mem _ _ (e _ _ (monomial_mem d))

variable (r M) in
def Charted : Prop := ∃ f : ∀ k : Fin (r + 1), LocalizedModule.Away (elementary r k) M →ₗ[Poly r] M,
  ∀ m, ∑ k, f k (LocalizedModule.mkLinearMap _ M m) = m

namespace Charted
variable (c : Charted r M)
include c

theorem extend (h : Kills J Φ) : ∃ F : ∀ k, ChartPairs k →ₗ[Poly r] M,
    (∀ k, ∀ p ∈ J.map (toChart k), F k p = 0) ∧ ∀ p, Φ p = ∑ k, F k (toChart k p) := by
  obtain ⟨f, hf⟩ := c
  choose F z e using fun k : Fin (r + 1) => Kills.extend k (J := J) (Φ := LocalizedModule.mkLinearMap (.powers (elementary r k)) M ∘ₗ Φ)
    fun p m => by rw [LinearMap.comp_apply, h p m, map_zero]
  exact ⟨fun k => f k ∘ₗ (F k).restrictScalars _, fun k p m => (congrArg (f k) (z k p m)).trans (map_zero _),
    fun p => (hf _).symm.trans (sum_congr rfl fun k _ => congrArg (f k) (e k p).symm)⟩

theorem eq_zero (a : Fin r → ℤ) {m : M} (h : ∀ d, d + a ∈ diag r → ∀ t ∈ linesDeg r d, t • m = 0) : m = 0 := by
  obtain ⟨f, hf⟩ := c
  refine (hf m).symm.trans (sum_eq_zero fun k _ => (congrArg (f k) ?_).trans (map_zero _))
  obtain ⟨n, s⟩ := (lines r).strong (-a) k
  refine (IsLocalizedModule.eq_zero_iff (.powers (elementary r k)) _).2 ⟨⟨_, n, rfl⟩, ?_⟩
  exact (Ideal.span_le (I := (LinearMap.toSpanSingleton (Poly r) M m).ker)).2
    (Set.iUnion_subset fun l => h _ ⟨l, (neg_add_cancel_comm ..).symm⟩) s

theorem exists_smul {w} (h : Kills (matched univ w) Φ) (a : Fin r → ℤ) :
    ∃ m : M, ∀ d, d + a ∈ diag r → ∀ t ∈ linesDeg r d, Φ (second t) = (perm w).ring t • m := by
  obtain ⟨F, z, e⟩ := c.extend h
  choose μ p hμ using fun k => exists_scale k w
  refine ⟨∑ k, F k (μ k (-a)), fun d m t ht => ?_⟩
  rw [e, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← p k _ m, add_neg_cancel_right, ← map_smul, ← sub_eq_zero, ← map_sub]
  exact z k _ (hμ k d t ht)

end Charted

structure Step (J₁ J J₂ : Ideal (Pairs r)) (x : Pairs r) : Prop where
  stable : Stable J
  le : J ≤ J₁
  mem : x ∈ J₁
  mul_mem : ∀ p ∈ J₂, x * p ∈ J
  exact (M : (linesVar r).Mod) (Φ : Pairs r →ₗ[Poly r] M) : Charted r M → Kills J Φ → times x Φ = 0 → Kills J₁ Φ
  onto (M : (linesVar r).Mod) (Ψ : Pairs r →ₗ[Poly r] M) : Charted r M → Kills J₂ Ψ → ∃ Φ, Kills J Φ ∧ times x Φ = Ψ

inductive Peel : Ideal (Pairs r) → Prop
  | top : Peel ⊤
  | graph (w) : Peel (matched univ w)
  | step {J₁ J J₂ x c d} : HasBidegree c d x → Step J₁ J J₂ x → Peel J₁ → Peel J₂ → Peel J

def Good (J : Ideal (Pairs r)) : Prop := Peel J ∧ ∀ k, Split (Chart k) (J.map (toChart k))

variable {D S : Finset (Fin r)} {w : Equiv.Perm (Fin r)} {i j : Fin r}

theorem Good.mul (n : j ∉ S) (g : Good (matched D w ⊔ .span {cross i (w j)})) (g' : Good (matched D w ⊔ .span {∏ l ∈ S, cross i (w l)})) :
    Good (matched D w ⊔ .span {∏ l ∈ insert j S, cross i (w l)}) := by
  have st := (stable_matched D w).sup (stable_prod (insert j S) i w)
  rw [prod_insert n] at st ⊢
  have m (k) (J : Ideal (Pairs r)) (p) : (J ⊔ .span {p}).map (toChart k) = J.map (toChart k) ⊔ .span {toChart k p} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have self {J : Ideal (Pairs r)} {p} : p ∈ J ⊔ .span {p} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self p)
  have res (k) := toChart_mem k (J := matched D w ⊔ .span {∏ l ∈ S, cross i (w l)} ⊔ .span {cross i (w j)}) fun K _ q u h =>
    resultant_eq_zero u (fun p m => h p (Ideal.mem_sup_left (Ideal.mem_sup_left m))) (h _ self) (h _ (Ideal.mem_sup_left self))
  simp only [m, toChart_C] at res
  have s (k) := Split.mul (m k _ _ ▸ g.2 k) (m k _ _ ▸ g'.2 k) ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ (Chart k))).2
    (prod_ne_zero_iff.2 fun l hl => resultant_ne_zero (w.injective.ne (ne_of_mem_of_not_mem hl n).symm))) (res k)
  simp only [← map_mul, ← m] at s
  choose s ρ z e using s
  refine ⟨.step (bideg_cross i (w j)) ⟨st, sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right ..)) _, self, fun p h => ?_,
    fun M Φ _ h e => kills_sup.2 ⟨(kills_sup.1 h).1, kills_span.2 fun _ m => m ▸ e⟩, fun M Ψ c h => ?_⟩ g.1 g'.1, s⟩
  · rw [sup_comm, Ideal.mem_span_singleton_sup] at h ⊢
    obtain ⟨a, b, h, rfl⟩ := h
    exact ⟨a, _, Ideal.mul_mem_left _ (cross i (w j)) h, by ring⟩
  · obtain ⟨F, z', e'⟩ := c.extend h
    refine ⟨∑ k, F k ∘ₗ (ρ k).restrictScalars _ ∘ₗ (toChart k).toLinearMap, fun p m => ?_, LinearMap.ext fun p => ?_⟩
    · exact (LinearMap.sum_apply ..).trans (sum_eq_zero fun k _ => (congrArg (F k) (z k _ (Ideal.mem_map_of_mem _ m))).trans (map_zero _))
    · rw [times_apply, e', LinearMap.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      have := z' k _ (e k (toChart k p))
      rw [map_sub, sub_eq_zero, ← map_mul] at this
      exact this.symm

theorem Good.cancel (n : i ∉ D) (g : Good (matched D w ⊔ .span {∏ l ∈ Dᶜ, cross i (w l)})) : Good (matched D w) := by
  have e (k) : (matched D w ⊔ .span {∏ l ∈ Dᶜ, cross i (w l)}).map (toChart k) = (matched D w).map (toChart k) := by
    rw [Ideal.map_sup, sup_eq_left, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact toChart_mem k fun K _ q u h => prod_cross_eq_zero u h n
  refine ⟨.step (J₂ := ⊤) (sub_self (1 : Pairs r) ▸ bideg_one.sub bideg_one) ⟨stable_matched D w, le_sup_left, zero_mem _, by simp,
    fun M Φ c h _ p m => ?_, fun M Ψ _ h => ⟨0, fun _ _ => rfl, LinearMap.ext fun p => (h p trivial).symm⟩⟩ g.1 .top, fun k => e k ▸ g.2 k⟩
  obtain ⟨F, z, e'⟩ := c.extend h
  exact (e' p).trans (sum_eq_zero fun k _ => z k _ (e k ▸ Ideal.mem_map_of_mem _ m))

theorem good_matched (D : Finset (Fin r)) (w) : Good (matched D w) := by
  induction D using WellFoundedGT.induction generalizing w with | _ D ih
  by_cases h : ∀ i, i ∈ D
  · rw [eq_univ_of_forall h]; exact ⟨.graph w, fun k => split_graph k w⟩
  obtain ⟨i, n⟩ := not_forall.1 h
  suffices ∀ S ⊆ Dᶜ, Good (matched D w ⊔ .span {∏ l ∈ S, cross i (w l)}) from (this _ le_rfl).cancel n
  intro S s
  induction S using Finset.induction with
  | empty => rw [prod_empty, Ideal.span_singleton_one, sup_top_eq]; exact ⟨.top, fun k => ⟨0, fun _ _ => rfl, by simp [Ideal.map_top]⟩⟩
  | insert j S m g =>
    rw [insert_subset_iff, mem_compl] at s
    exact .mul m (by rw [matched_sup n s.1]; exact ih _ (ssubset_insert n) _) (g s.2)

end RamanujanBound.Symmetric
