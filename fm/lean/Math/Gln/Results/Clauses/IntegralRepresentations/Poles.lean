import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.EulerProducts
import Gln.Results.Clauses.IntegralRepresentations.RiemannHypothesis

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
open scoped Classical

namespace GPoles

theorem differentiable_prod {I : Type} (M : Multiset I) (c : I → ℂ) : Differentiable ℂ fun s => (M.map fun i => s - c i).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_id.sub_const _).mul ih

theorem order_prod (M : Multiset ℝ) {c : ℝ → ℂ} (hc : c.Injective) {F : ℂ → ℂ} {t : ℝ} (hF : AnalyticAt ℂ F (c t)) (h0 : F (c t) ≠ 0) :
    analyticOrderAt (fun s => (M.map fun τ => s - c τ).prod * F s) (c t) = M.count t := by
  induction M using Multiset.induction with
  | empty => simpa using hF.analyticOrderAt_eq_zero.2 h0
  | cons a M ih =>
    have ha : AnalyticAt ℂ (fun s => s - c a) (c t) := by fun_prop
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
    refine (analyticOrderAt_mul ha (((differentiable_prod M c).analyticAt _).fun_mul hF)).trans ?_
    rw [ih]
    rcases eq_or_ne t a with rfl | h
    · rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)]
      simp [add_comm]
    · rw [ha.analyticOrderAt_eq_zero.2 (sub_ne_zero.2 (hc.ne h)), Multiset.count_cons_of_ne h, zero_add]

theorem factorOf_roots {P : ℂ[X]} (hP : P.Monic) {q : ℕ} (hq : q ≠ 0) (s : ℂ) :
    factorOf P.roots q s = (P.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ P.natDegree)⁻¹ := by
  have h0 : (q : ℂ) ^ s ≠ 0 := by simp [hq]
  have h (z : ℂ) : 1 - z * (q : ℂ) ^ (-s) = ((q : ℂ) ^ s - z) / (q : ℂ) ^ s := by
    rw [Complex.cpow_neg]
    field_simp
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP, (IsAlgClosed.splits P).natDegree_eq_card_roots]
  simp only [factorOf, h, Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate]

theorem factorOf_expand {P : ℂ[X]} (hP : P.Monic) {p f : ℕ} (hp : p ≠ 0) (hf : 0 < f) (s : ℂ) :
    factorOf (expand ℂ f P).roots p s = factorOf P.roots (p ^ f) s := by
  have h : ((p ^ f : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ f := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [factorOf_roots (hP.expand hf) hp, factorOf_roots hP (pow_ne_zero _ hp), h, expand_eval, natDegree_expand, pow_mul']

theorem factorOf_div (α : Multiset ℂ) {p : ℕ} (hp : p ≠ 0) (x : ℝ) (s : ℂ) :
    factorOf (α.map fun z => z / (((p : ℝ) ^ x : ℝ) : ℂ)) p s = factorOf α p (s + x) := by
  unfold factorOf
  rw [Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [Function.comp_apply, Complex.ofReal_cpow p.cast_nonneg, neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp), Complex.cpow_neg _ x,
    Complex.ofReal_natCast]
  ring

theorem norm_root_expand {P : ℂ[X]} (hP : P.Monic) {p f : ℕ} (hf : 0 < f) {x : ℝ} (h : ∀ z ∈ P.roots, ‖z‖ = ((p ^ f : ℕ) : ℝ) ^ x) :
    ∀ z ∈ (expand ℂ f P).roots, ‖z‖ = (p : ℝ) ^ x := by
  intro z hz
  have := h (z ^ f) ((mem_roots hP.ne_zero).2 (by simpa using isRoot_of_mem_roots hz))
  rw [norm_pow, Nat.cast_pow, ← Real.rpow_pow_comm p.cast_nonneg] at this
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hf.ne').1 this

theorem exists_finiteProduct {β γ : Nat.Primes → Multiset ℂ} (hβ : ∀ p, ∀ z ∈ β p, ‖z‖ = 1) (hγ : ∀ p, ∀ z ∈ γ p, ‖z‖ = 1)
    (h : ∀ᶠ p in cofinite, β p = γ p) : ∃ R : FiniteProduct, (∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) ∧ ∀ s L : ℂ, 0 < s.re →
      HasProd (fun p : Nat.Primes => factorOf (γ p) p s) L → HasProd (fun p : Nat.Primes => factorOf (β p) p s) (R.eval s * L) := by
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 h).exists_finset
  refine ⟨⟨T.1.bind fun p => (γ p).map (p, ·), T.1.bind fun p => (β p).map (p, ·)⟩, ?_, fun s L hs hL => ?_⟩
  · intro e he
    simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at he
    rcases he with ⟨p, -, z, hz, rfl⟩ | ⟨p, -, z, hz, rfl⟩
    exacts [(hγ p z hz).le, (hβ p z hz).le]
  have ne (p : Nat.Primes) : factorOf (γ p) p s ≠ 0 := EulerProductModification.factorOf_ne_zero p.2.two_le fun z hz =>
    (hγ p z hz).trans_lt (Real.one_lt_rpow (Nat.one_lt_cast.2 p.2.one_lt) hs)
  have hR : HasProd (fun p : Nat.Primes => factorOf (β p) p s / factorOf (γ p) p s) (∏ p ∈ T, factorOf (β p) p s / factorOf (γ p) p s) :=
    hasProd_prod_of_ne_finset_one fun p hp => by rw [not_not.1 ((hT p).not.1 hp), div_self (ne p)]
  have := hR.mul hL
  simp only [div_mul_cancel₀ _ (ne _)] at this
  convert this using 2
  simp only [FiniteProduct.eval, factorOf, inv_div_inv, Finset.prod_div_distrib, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
  rfl

variable {K : Type} [Field K] [NumberField K] {ℓ n d w : ℕ} [Fact ℓ.Prime] {ρ : Rep K ℓ n} {U : Rep K ℓ d}

theorem unramified (hU : U.IsConstituent ρ) {v : Place K} (hv : ρ.IsGood v) : IsUnramifiedAt U.toHom v := by
  obtain ⟨p, -, hp, -, -, h⟩ := hv
  obtain ⟨-, V, π, hπ⟩ := hU
  intro 𝔓 h𝔓 σ hσ
  have h1 : ρ.mat σ = 1 := congrArg Units.val (h v hp 𝔓 h𝔓 σ hσ)
  refine Units.val_eq_one.1 (Matrix.ext_iff_mulVec.2 fun y => ?_)
  obtain ⟨x, hx, rfl⟩ : y ∈ V.map π := hπ.onto ▸ Submodule.mem_top
  refine (hπ.comm σ x hx).symm.trans ?_
  rw [h1, one_mulVec, one_mulVec]

theorem local_facts (hU : U.IsConstituent ρ) (hw : ρ.HasWeight U w) (ι : PadicAlgCl ℓ →+* ℂ) {v : Place K} (hv : ρ.IsGood v) {p : ℕ}
    (hp : p.Prime) (hvp : LiesOver v p) {P : ℂ[X]} (hP : P = expand ℂ (Nat.log p (norm v)) ((U.localPolynomial v).map ι)) :
    P ≠ 0 ∧ (∀ z ∈ P.roots, ‖z‖ = (p : ℝ) ^ ((w : ℝ) / 2)) ∧ ∀ s, factorOf P.roots p s = U.eulerFactor ι v s := by
  obtain ⟨f, hf, hN⟩ := BPlaces.norm_eq_pow v p hp hvp
  obtain ⟨σ, hσ⟩ := LRiemann.exists_frobenius frobenius v
  have hm : ((U.mat σ).charpoly.map ι).Monic := (charpoly_monic _).map ι
  rw [hP, hN, Nat.log_pow hp.one_lt, («local» K ℓ d U v).2 σ (unramified hU hv) hσ]
  refine ⟨(hm.expand hf).ne_zero, norm_root_expand hm hf fun z hz => ?_, fun s => ?_⟩
  · rw [(IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    exact hN ▸ LRiemann.norm_of_isWeilInteger (hw v σ hv hσ y hy) ι
  · rw [factorOf_expand hm hp.ne_zero hf, LRiemann.eulerFactor_eq «local» U ι (unramified hU hv) hσ, hN]

theorem hasProd_primes {S : Set (Place K)} {T : Nat.Primes → Finset (Place K)} (hT : ∀ p v, v ∈ T p ↔ LiesOver v p ∧ v ∉ S)
    {a : Place K → ℂ} {L : ℂ} (h : HasProd (fun v : (Sᶜ : Set (Place K)) => a v) L) : HasProd (fun p => ∏ v : T p, a v) L := by
  let e (x : Σ p, T p) : (Sᶜ : Set (Place K)) := ⟨x.2, ((hT _ _).1 x.2.2).2⟩
  have he : e.Bijective := by
    constructor
    · rintro ⟨p, v, hv⟩ ⟨q, v', hv'⟩ h
      obtain rfl : v = v' := congrArg Subtype.val h
      obtain rfl : p = q := Subtype.ext (BPlaces.prime_unique p.2 q.2 ((hT _ _).1 hv).1 ((hT _ _).1 hv').1)
      rfl
    · intro v
      obtain ⟨p, hp, hv⟩ := BPlaces.exists_prime v.1
      exact ⟨⟨⟨p, hp⟩, v, (hT _ _).2 ⟨hv, v.2⟩⟩, rfl⟩
  exact ((Equiv.ofBijective e he).hasProd_iff.2 h).sigma fun p => hasProd_fintype fun v : T p => a v

end GPoles

open GPoles

theorem poles : St_poles := by
  intro M Ξ Φ u r hΞ hΞ0 hΦ hΦ0 hu hu0 h
  let c (τ : ℝ) : ℂ := τ * .I + 1
  let G (s : ℂ) : ℂ := (M.map fun τ : ℝ => s - τ * .I).prod * u s * Φ s
  have hc : c.Injective := fun a b h => by simpa [c] using h
  have op (x : ℝ) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ G {s | 0 < s.re} := ((differentiable_prod M _).differentiableOn.mul hu).mul hΦ
  have eq : Set.EqOn (fun s => (M.map fun τ => s - c τ).prod * G s)
      (fun s => ((Multiset.replicate r 0).map fun τ => s - c τ).prod * Ξ s) {s | 0 < s.re} := by
    refine (((differentiable_prod M c).differentiableOn.fun_mul hG).analyticOnNhd (op 0)).eqOn_of_preconnected_of_eventuallyEq
      (((differentiable_prod _ c).fun_mul hΞ).differentiableOn.analyticOnNhd (op 0)) (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := 2) (by simp) ?_
    filter_upwards [(op 1).mem_nhds (x := 2) (by simp)] with s hs
    have h1 : s - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using hs)
    simp only [h s hs, c, G, Multiset.prod_map_mul, sub_sub, Multiset.map_replicate, Multiset.prod_replicate, Complex.ofReal_zero,
      zero_mul, zero_add]
    rw [mul_left_comm ((s - 1) ^ r), mul_div_cancel₀ _ (pow_ne_zero r h1)]
    ring
  ext t
  have re : (c t).re = 1 := by simp [c]
  have pos : 0 < (c t).re := re ▸ one_pos
  have off : (c t).re ≠ 1 / 2 := by norm_num [re]
  have hG0 : G (c t) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Multiset.prod_ne_zero fun h0 => ?_) (hu0 _ pos)) (mt (hΦ0 _ pos) off)
    obtain ⟨τ, -, h0⟩ := Multiset.mem_map.1 h0
    simpa [re] using congrArg Complex.re h0
  have := analyticOrderAt_congr (eq.eventuallyEq_of_mem ((op 0).mem_nhds pos))
  rwa [order_prod _ hc (hG.analyticAt ((op 0).mem_nhds pos)) hG0, order_prod _ hc (hΞ.analyticAt _) (mt (hΞ0 _) off), Nat.cast_inj] at this

theorem regroup : EulerProductRegrouping := by
  intro K _ _ ℓ n d w _ ρ U ι S β hU hw hS hgood hβ hev
  obtain ⟨T, hT⟩ : ∃ T : Nat.Primes → Finset (Place K), ∀ p v, v ∈ T p ↔ LiesOver v p ∧ v ∉ S :=
    ⟨fun p => (BPlaces.finite_over p.2).toFinset.filter (· ∉ S), fun p v => by simp⟩
  let P (p : Nat.Primes) (v : Place K) : ℂ[X] := expand ℂ (Nat.log p (norm v)) ((U.localPolynomial v).map ι)
  have hP (p : Nat.Primes) (v : T p) := local_facts hU hw ι (hgood v ((hT p v).1 v.2).2) p.2 ((hT p v).1 v.2).1 (P := P p v) rfl
  let γ (p : Nat.Primes) : Multiset ℂ := (∏ v : T p, P p v).roots.map fun z => z / (((p : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)
  have hγ (p : Nat.Primes) (z) (hz : z ∈ γ p) : ‖z‖ = 1 := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun v _ => (hP p v).1)] at hy
    obtain ⟨v, -, hy⟩ := Multiset.mem_bind.1 hy
    have : 0 < (p : ℝ) ^ ((w : ℝ) / 2) := Real.rpow_pos_of_pos (Nat.cast_pos.2 p.2.pos) _
    rw [norm_div, (hP p v).2.1 y hy, Complex.norm_of_nonneg this.le, div_self this.ne']
  have off : ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ S, ¬ LiesOver v p := (eventually_all_finite hS).2 fun v _ =>
    eventually_cofinite.2 <| Set.Subsingleton.finite fun p hp q hq => Subtype.ext (BPlaces.prime_unique p.2 q.2 (not_not.1 hp) (not_not.1 hq))
  obtain ⟨R, hR, hprod⟩ := exists_finiteProduct hβ hγ <| by
    filter_upwards [hev, off] with p hp hpS
    have : {v : Place K | LiesOver v p} = T p := Set.ext fun v =>
      ⟨fun h => (hT p v).2 ⟨h, fun hv => hpS v hv h⟩, fun h => ((hT p v).1 h).1⟩
    rw [hp, Rep.inducedPolynomial, this, finprod_mem_coe_finset, ← Finset.prod_coe_sort]
  refine ⟨R, hR, fun s L L' hs hL hL' => hL'.unique (hprod s L (by linarith) ?_)⟩
  refine (hasProd_primes hT (a := fun v => U.eulerFactor ι v (s + w / 2)) hL).congr_fun fun p => ?_
  rw [factorOf_div _ p.2.ne_zero, LRiemann.factorOf_prod _ fun v => (hP p v).1]
  push_cast
  exact Finset.prod_congr rfl fun v _ => (hP p v).2.2 _

end MainClauses.IntegralRep
