import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix IsUltrametricDist
open Fintype (card)
open scoped NNReal Kronecker

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P κ : Type} [Leaf P] {n : σ → ℕ}

theorem nnnorm_monomialAt_le {R m} {y z : P} (a : z ∈ region P R) (b : y ∈ region P R) {d : Var P →₀ ℕ} (l : d.degree ≤ m) :
    ‖monomialAt z d y‖₊ ≤ ((ℓ : ℝ≥0) ^ R) ^ m := by
  rw [← one_mul (monomialAt ..)]
  refine (nnnorm_monomial_le (r := ℓ ^ R) (fun v => ?_) _ _).trans (by simpa using pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) l)
  rw [sub_eq_add_neg]; exact (nnnorm_add_le_max ..).trans (max_le (b.1 v) (by simpa using a.1 v))

theorem isOper_rearrange (c : IsCount n) (z : P) (m : ∀ i, Jet P (σ.N i) → Jet P (n i)) : IsOper fun i f => polyAt z (jetOf (n i) z f ∘ m i) where
  linear := (Jet.exists_has z).imp fun 𝕜 h => .of_forall fun i 𝕜' l =>
    have h : 𝕜'.Has z := fun v => l (h v)
    { isFn a := isFn_polyAt h fun _ => a.coeff_mem h _
      add a b := by ext; simp [polyAt, jetOf, a.taylor_add b, add_mul, Finset.sum_add_distrib]
      smul _ a := by ext; simp [polyAt, jetOf, a.taylor_smul, mul_assoc, Finset.mul_sum] }
  le R := by
    obtain ⟨ρ, r⟩ := exists_region z
    obtain ⟨s, a⟩ := (c.const_mul (ρ + 1)).pow_le_size ℓ
    obtain ⟨t, b⟩ := (IsCount.N (σ := σ)).pow_le_size (ℓ ^ (R ⊔ ρ))
    refine ⟨ρ, s + t, ?_⟩
    filter_upwards [a, b] with i a b 𝕜 f h y k
    refine nnnorm_sum_le_of_forall_le fun d _ => ?_
    rw [size_add, nnnorm_mul]
    refine mul_le_mul' (le_trans ?_ a) ((nnnorm_monomialAt_le (region_mono le_sup_right r) (region_mono le_sup_left k) d.2.le).trans b)
    simpa [← NNReal.coe_le_coe] using norm_jetOf_le (B := 1) h.1 h.2 r (m i d)

namespace Jets

variable (J : Jets K P)

theorem card_jet_le_card (i) : card (Jet P (σ.N i)) ≤ card (J.Idx i) := by
  choose u e using fun d : Jet P (σ.N i) => J.exists_deg i d.2
  exact Fintype.card_le_of_injective u fun a b h => Subtype.ext (by rw [← e, h, e])

theorem ordinary_jet_monomialAt (c : IsCount n) (y z : P) {E : σ → Type} (d : ∀ i, E i → Var P →₀ ℕ) (l : ∀ i e, (d i e).degree ≤ n i) :
    Ordinary fun i => .of fun u e => J.jet i y (monomialAt z (d i e)) u := by
  obtain ⟨𝕜, p, q⟩ := ((Coef.eventually_has y).and (Coef.eventually_has z)).exists
  obtain ⟨⟨R, a⟩, ρ, b⟩ := And.intro (exists_region y) (exists_region z)
  obtain ⟨t, h⟩ := c.pow_le_size (ℓ ^ (R ⊔ ρ))
  refine .of_le (r := (ℓ : ℝ) ^ t * ℓ ^ ((R ⊔ ρ + 1) * card (Var P))) 𝕜 (h.mono fun i h u e => ⟨(isFn_monomialAt q _).coeff_mem p _, ?_⟩)
  refine (Jet.norm_coeff_le (B := size t i) (isFn_monomialAt q _)
    (fun x m => (nnnorm_monomialAt_le (region_mono le_sup_right b) m (l i e)).trans h) (region_mono le_sup_left a) _).trans ?_
  rw [coe_size, Real.rpow_mul_natCast (by positivity), mul_pow, ← pow_mul, mul_assoc, Finsupp.degree_eq_sum]
  gcongr; exacts [Jet.one_le_ell, Finset.sum_le_card_nsmul _ _ _ fun v _ => (J.deg_lt i u v).le]

theorem exists_picks (c : IsCount n) (z : P) : ∃ (m : ℕ) (A : Fin m → σ → (P → Cl) → P → Cl), (∀ k, IsOper (A k)) ∧
    ∀ᶠ i in σ.𝒰, ∀ d : Var P →₀ ℕ, d.degree ≤ n i → ∃ k v, ∀ f, J.jet i z (A k i f) v = (taylor z f).coeff d := by
  have c := c.add (.const 1)
  obtain ⟨C, l⟩ := id c
  let m := C ^ card (Var P) * (card (Var P)).factorial
  have _ (i) : Nonempty (Jet P (n i + 1)) := nonempty_jet (by omega)
  have : ∀ᶠ i in σ.𝒰, ∃ p : Fin m × Jet P (σ.N i) → Jet P (n i + 1), p.Surjective := l.mono fun i (l : n i + 1 ≤ _) => by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Jet P (n i + 1)) (β := Fin m × Jet P (σ.N i)) (by
      grw [card_jet_le, l, mul_pow, le_card_jet (σ.N_pos i)]; simp [m, mul_assoc])
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨p, s⟩ := skolem.1 this
  refine ⟨m, _, fun k => isOper_rearrange c z fun i v => p i (k, v), s.mono fun i s d l => ?_⟩
  obtain ⟨⟨k, v⟩, e⟩ := s ⟨d, by omega⟩
  obtain ⟨u, h⟩ := J.exists_deg i v.2
  exact ⟨k, u, fun f => by rw [jet, h]; exact (congrFun (jetOf_polyAt z _) v).trans (congrArg (jetOf _ z f) e)⟩

variable {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {C : Chart U} (d : Disjoint J.chart.sites C.sites)

def Reads (Φ : J.Fun → Bop K) (φ : ∀ i, (P → Cl) → U i → J.Idx i × U i → Cl) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (A : κ → σ → (P → Cl) → P → Cl) (y : κ → P) (M : κ → ∀ i, Matrix (J.Idx i × U i) (J.Idx i × U i) Cl),
    (∀ k, IsOper (A k)) ∧ (∀ k, Ordinary (M k)) ∧ (∀ t, Φ t = ∑ k, ordOp K (J.chart.tens C d) (M k) * J.app (A k) t (y k)) ∧
      ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → ∀ w x, φ i f w x = ∑ k, ∑ u, M k i x (u, w) * J.jet i (y k) (A k i f) u

theorem reads_app (o : ordOp K C (fun _ => 1) = 1) {A} (h : IsOper A) (y : P) :
    J.Reads d (J.app A · y) fun i f w x => if x.2 = w then J.jet i y (A i f) x.1 else 0 :=
  ⟨Unit, inferInstance, _, fun _ => y, _, fun _ => h, fun _ => Ordinary.one.kronecker .one,
    by rw [ordOp_kronecker _ _ d .one .one, o, J.chart_one]; simp, by simp [one_apply, ite_and]⟩

namespace Reads

variable {J d} {Φ Ψ : J.Fun → Bop K} {φ ψ : ∀ i, (P → Cl) → U i → J.Idx i × U i → Cl} {t : J.Fun} {R : ℕ} {τ : ℝ}

theorem congr (h : J.Reads d Φ φ) (e : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → ∀ w x, ψ i f w x = φ i f w x) : J.Reads d Φ ψ :=
  let ⟨κ, _, A, y, M, a, o, p, q⟩ := h
  ⟨κ, _, A, y, M, a, o, p, by filter_upwards [e, q] with i e q 𝕜 f h w x; rw [e 𝕜 f h, q 𝕜 f h]⟩

protected theorem zero : J.Reads d (fun _ => 0) fun _ _ _ => 0 := ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, nofun, by simp, by simp⟩

protected theorem add (h : J.Reads d Φ φ) (k : J.Reads d Ψ ψ) : J.Reads d (fun t => Φ t + Ψ t) fun i f w => φ i f w + ψ i f w := by
  obtain ⟨⟨κ, _, A, y, M, a, o, p, q⟩, κ', _, A', y', M', a', o', p', q'⟩ := And.intro h k
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim A A', Sum.elim y y', Sum.elim M M', Sum.rec a a', Sum.rec o o', by simp [p, p'], ?_⟩
  filter_upwards [q, q'] with i q q' 𝕜 f h w x; simp [q 𝕜 f h, q' 𝕜 f h]

protected theorem sum {F : Finset κ} {Φ : κ → J.Fun → Bop K} {φ : κ → _} (h : ∀ k ∈ F, J.Reads d (Φ k) (φ k)) :
    J.Reads d (fun t => ∑ k ∈ F, Φ k t) fun i f w => ∑ k ∈ F, φ k i f w := by
  induction F using Finset.cons_induction with
  | empty => exact .zero
  | cons a F n ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

protected theorem mul (h : J.Reads d Φ φ) {Q} (k : Ordinary Q) :
    J.Reads d (fun t => ordOp K (J.chart.tens C d) Q * Φ t) fun i f w => Q i *ᵥ φ i f w := by
  obtain ⟨κ, _, A, y, M, a, o, p, q⟩ := h
  refine ⟨κ, ‹_›, A, y, _, a, fun j => k.mul (o j), fun t => ?_, q.mono fun i q 𝕜 f h w x => ?_⟩
  · simp only [p, Finset.mul_sum, ordOp_mul _ k (o _), mul_assoc]
  simp only [mulVec, dotProduct, q 𝕜 f h, mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

protected theorem app (h : J.Reads d Φ φ) {B} (b : IsOper B) : J.Reads d (fun t => Φ (J.app B t)) fun i f => φ i (B i f) := by
  obtain ⟨⟨κ, _, A, y, M, a, o, p, q⟩, 𝕜₀, l⟩ := And.intro h b.linear
  refine ⟨κ, ‹_›, _, y, M, fun k => (a k).comp b, o, fun t => by simp [p, app_comp (a _) b], ?_⟩
  filter_upwards [q, l] with i q l 𝕜 f h using q _ _ ((l _ le_sup_left).isFn (h.mono le_sup_right))

theorem combine [Fintype κ] {Φ : κ → J.Fun → Bop K} {φ : κ → _} (h : ∀ k, J.Reads d (Φ k) (φ k)) {E : σ → Type} [∀ i, Fintype (E i)]
    (c : ∀ i, (P → Cl) → U i → E i → Cl) (e : ∀ᶠ i in σ.𝒰, ∀ e, ∃ k x, ∀ 𝕜 f, IsFn 𝕜 f → ∀ w, φ k i f w x = c i f w e)
    {Q : ∀ i, Matrix (J.Idx i × U i) (E i) Cl} (o : Ordinary Q) :
    ∃ a : κ → Bop K, J.Reads d (fun t => ∑ k, a k * Φ k t) fun i f w => Q i *ᵥ c i f w := by
  classical
  have : ∀ᶠ i in σ.𝒰, ∃ s : E i → Option (κ × J.Idx i × U i), ∀ e, ∃ k x, s e = some (k, x) ∧ ∀ 𝕜 f, IsFn 𝕜 f → ∀ w, φ k i f w x = c i f w e :=
    e.mono fun i e => by choose k x e using e; exact ⟨_, fun a => ⟨_, _, rfl, e a⟩⟩
  obtain ⟨s, e⟩ := skolem.1 this
  have m (k) : Ordinary fun i => .of fun e x => if s i e = some (k, x) then (1 : Cl) else 0 :=
    .of_int ⊥ fun _ _ _ => by rw [of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨_, (Reads.sum fun k _ => (h k).mul (o.mul (m k))).congr (e.mono fun i e 𝕜 f h w => congrFun ?_)⟩
  simp only [← mulVec_mulVec, ← mulVec_sum]
  congr 1; ext a
  obtain ⟨k, x, p, q⟩ := e a
  simp [mulVec, dotProduct, p, ite_and, q 𝕜 f h]

theorem norm_le (h : J.Reads d Φ φ) (b : J.Bdd (R + 1) τ t) {r : ℝ} (p : 0 ≤ r)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec ⊥ (region P R) fun _ => size τ i, ∀ w x, ‖φ i f w x‖ ≤ r ^ σ.N i) : ‖Φ t‖ ≤ r := by
  obtain ⟨κ, _, A, y, M, a, o, e, q⟩ := h
  have s := Spanned.comp (Λ' := fun i => {v : κ → J.Idx i → Cl | ∀ w x, ‖∑ k, ∑ u, M k i x (u, w) * v k u‖ ≤ r ^ σ.N i}) (b.lies_app a)
    (fun k => (k, y k)) (by
      filter_upwards [l, q] with i l q
      rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩ w x
      exact q ⊥ f m.1 w x ▸ l f m w x)
  rw [e]
  refine (s.tens C d (.of_forall fun i w x => by simpa using pow_nonneg p _)).norm_le (fun k _ => o k) p
    (.of_forall fun i v m => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_)
  simp only [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun w _ => m w w x

theorem unique (h : J.Reads d Φ φ) (k : J.Reads d Ψ φ) (t) : Φ t = Ψ t := by
  obtain ⟨τ, b⟩ := t.exists_bdd (0 + 1)
  have e {Ψ} (k : J.Reads d Ψ φ) := norm_le_zero_iff.1 ((k.add (h.mul Ordinary.one.neg)).norm_le b le_rfl (by simp [neg_mulVec]))
  exact add_right_cancel ((e h).trans (e k).symm)

theorem map_add (h : J.Reads d Φ φ) (s t) : Φ (s + t) = Φ s + Φ t := by
  obtain ⟨κ, _, A, y, M, -, -, e, -⟩ := h
  simp [e, mul_add, Finset.sum_add_distrib]

theorem map_smul (h : J.Reads d Φ φ) (a : (Bop K)ᵐᵒᵖ) (t) : Φ (a • t) = Φ t * a.unop := by
  obtain ⟨κ, _, A, y, M, -, -, e, -⟩ := h
  simp [e, Finset.sum_mul, mul_assoc]

theorem map_left (h : J.Reads d Φ φ) {x : Bop K} {S} (o : x.On S) (p : Disjoint S J.chart.sites) (q : Disjoint S C.sites) (t) :
    Φ (J.left x t) = x * Φ t := by
  obtain ⟨κ, _, A, y, M, a, -, e, -⟩ := h
  simp only [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Module.End.mul_apply, ← (Off.of_on o p).commute_app (a k), Module.End.mul_apply, (Off.of_on o p).left_apply,
    (o.commute_ordOp (J.chart.tens C d) (by simp [p, q]) _).left_comm]

theorem spanned {Φ : κ → J.Fun → Bop K} {φ : κ → _} (h : ∀ k, J.Reads d (Φ k) (φ k)) (b : J.Bdd (R + 1) τ t) {Λ : ∀ i, Set (κ → U i → Cl)}
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec ⊥ (region P R) fun _ => size τ i, ∀ w u, (fun k v => φ k i f w (u, v)) ∈ Λ i) : Spanned C Λ (Φ · t) := by
  intro F q o e
  convert (Reads.sum fun k m => (h k).mul (Ordinary.one.kronecker (o k m))).norm_le b zero_le_one ?_ using 3 with k m
  · rw [ordOp_one_kronecker (ordOp_eq_one.1 J.chart_one) d (o k m)]
  filter_upwards [l, e] with i l e f m w x
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply] using (norm_le_pi_norm _ x.2).trans (e _ (l f m w x.1))

end Reads
end SteinbergRankThree.Lam.Jets
