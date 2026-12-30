import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PolynomialOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.EulerOperators

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {ℬ : Ordinary (Q.mul Z) R K} {a b m ε : ℝ} {D : α →₀ ℝ} [PolyClosed R] [Q.Linear]

omit [Q.Linear] in
theorem Ordinary.widens_res (w : 𝒜.Widens ℬ.toActs) : 𝒜.res.Widens ℬ.res := fun a h => Lin.Map.graph_injective <| by
  rw [← 𝒜.red_act h, ← w a h]; exact (ℬ.red_act ((h.kronecker .one fun _ _ => RingClosed.mul).submatrix ..)).symm

omit [Q.Linear] in
variable (Q) in
theorem len_add_le (z : 0 ≤ a) (z' : 0 ≤ b) (i) : Q.len a i + Q.len b i ≤ Q.len (a + b) i :=
  Nat.le_floor (by rw [Nat.cast_add, add_mul]; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))

theorem binomial_mem {n r k a : τ → ℕ} (hn : Short n) (hr : Short r) (hk : Short k) (ha : Short a) : R fun i => (binomial (n i) (r i)).eval (k i - a i : Qbar) := by
  simp only [eval_binomial]
  exact SumClosed.ite (fun _ => PolyClosed.choose ((hn.add ha).mono (by simp)) _)
    fun _ => RingClosed.mul (Powers.one.neg hr) (PolyClosed.choose ((hk.add hr).mono (.of_forall fun _ => by omega)) _)

variable (Q R ε) in
structure Differential where
  degree : τ → ℕ × ℕ → ℕ
  symbol : τ → ℕ × ℕ → Qbar[X]
  le : ∀ᶠ i in τ.𝒰, ∀ j, degree i j ≤ Q.len ε i ∧ (symbol i j).natDegree ≤ Q.len ε i
  eval (j : τ → ℕ × ℕ) {k a : τ → ℕ} : Short k → Short a → R fun i => (symbol i (j i)).eval (k i - a i : Qbar)

namespace Differential
variable (T : Differential Q R ε)

def entry (i : τ) (j : ℕ × ℕ) (p : Qbar[X]) : Qbar[X] := X ^ T.degree i j * euler (T.symbol i j) p

theorem isOpers : Acts.IsOpers R T.entry := fun j => (IsOper.mul (.X_pow ((Q.short_len ε).mono (T.le.mono fun _ h => (h _).1)))).comp <|
  .of_monomials (fun _ => LinearMap.isLinear _) fun _ s => by simpa [euler_X_pow] using (Planes.IsPoly.const (T.eval j s (.const 0))).mul (.X_pow s)

def shift (a : ℝ) : Differential Q R ε where
  degree := T.degree
  symbol i j := (T.symbol i j).comp (X - C (Q.len a i : Qbar))
  le := by simpa only [natDegree_comp, natDegree_X_sub_C, mul_one] using T.le
  eval j _ _ s s' := by simpa [sub_sub] using T.eval j s (s'.add (Q.short_len a))

variable (x : Row α 𝒜) (w : 𝒜.Widens ℬ.toActs)
include w

section
variable {A : α → K.Sub Unit} (o : ∀ k, On 𝒜.sitesᶜ (A k)) (o' : ∀ k, On ℬ.sitesᶜ (A k)) (z : 0 ≤ D) (hε : 0 ≤ ε) (thick : ∀ k ∈ D.support, ε ≤ D k)
include o o' z hε thick

theorem relations_le {κ' : Type} [Finite κ'] (l : Nat.card κ + ε < Nat.card κ') :
    x.relations κ A (D + D) ≤ (ℬ.opers κ κ' T.entry).preimage (x.relations κ' A D) := fun y h => Lin.Map.mem_preimage.2 <| x.mem_relations.2 fun k s => by
  have q := x.isMonic_root k (z k)
  rw [w.rem_opers T.isOpers q (x.isMonic_root k (add_nonneg z z k))]
  · exact 𝒜.oper_mem q.rem (𝒜.stable (o k)) (ℬ.op_mem_pow _ _ T.isOpers.entries (ℬ.stable (o' k)) (x.mem_relations.1 h k (by simpa using s)))
  filter_upwards [T.le, Q.le_len (Q.ratio_add (Q.ratio_len (Nat.cast_nonneg _)) (Q.ratio_len hε)) l] with i e l j p g d
  rw [Q.len_nat, Q.len_nat] at l
  obtain rfl | n := eq_or_ne p 0; simp [entry]
  rw [entry, cut_eq_self (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_mul_le_of_le (natDegree_X_pow_le _) natDegree_euler_le).trans_lt
    (by linarith [(natDegree_lt_iff_degree_lt n).2 g, (e j).1]))))]
  exact (dvd_euler ((e j).2.trans (Q.len_mono (thick k s) i)) ((pow_dvd_pow _ (len_add_le Q (z k) (z k) i)).trans d)).mul_left _

theorem window_le (ha : 0 ≤ a) (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) :
    (ℬ.res.opers κ κ T.entry).image (x.window κ A (D + D) a m) ≤ x.window κ A D a m := by
  obtain ⟨n, l⟩ := exists_nat_gt (max (mass (D + D)) (a + Nat.card κ))
  obtain ⟨n', l'⟩ := exists_nat_gt (n + ε)
  rw [max_lt_iff] at l
  rw [x.window_eq (κ := Fin n) (add_nonneg z z) (by rw [Nat.card_fin]; exact l.1.le) o ha hm fit,
    x.window_eq (κ := Fin n') z (by rw [Nat.card_fin]; linarith [l.1, mass_add D D, mass_nonneg z]) o ha hm fit, Lin.Map.image_le_iff]
  intro y h
  obtain ⟨g, hg, d, hd, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 h)
  have v := Ordinary.widens_res w; have s := (T.shift a).isOpers
  have r := Q.ratio_add (Q.ratio_len ha) (Q.ratio_len hm)
  have p := IsOper.mul (Planes.IsPoly.X_pow (R := R) (Q.short_len a))
  refine Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨ℬ.res.opers _ _ (T.shift a).entry g, Lin.Map.mem_preimage.1 <|
    red_le_preimage (ℬ.red_op _ _ s.entries) ((T.shift a).relations_le x w o o' z hε thick (by simpa)) hg, _, ?_, add_sub_cancel ..⟩))
  rw [Acts.mem_deep, ← 𝒜.res.rem_X_pow r] at hd ⊢
  rw [eq_sub_of_add_eq e, map_sub, map_sub, map_sub, v.rem_opers s (.X_pow r) (.X_pow r) (.of_forall fun i j p _ => by
    simp only [X_pow_dvd_iff, coeff_modByMonic_X_pow, entry, coeff_X_pow_mul', coeff_euler]
    exact fun h k l => by simp [h _ ((Nat.sub_le ..).trans_lt l)]) d, hd, map_zero, map_zero, sub_zero, sub_eq_zero, Acts.rem, Acts.raise, Acts.raise,
    v.opers_oper s p, v.oper_opers T.isOpers p, v.oper_opers (fun j => p.comp ((IsOper.cut _).comp (T.isOpers j))) (.cut _),
    v.oper_opers (fun j => (s j).comp ((IsOper.cut _).comp p)) (.cut _)]
  refine DFunLike.congr_fun (Acts.opers_congr (fun j => (IsOper.cut _).comp ((IsOper.cut _).comp (p.comp ((IsOper.cut _).comp (T.isOpers j))))) ?_) y
  filter_upwards [Q.le_len (Q.ratio_add (Q.ratio_len ha) (Q.ratio_len (Nat.cast_nonneg _))) l.2] with i l j p g
  rw [Q.len_nat, Q.len_nat, add_comm] at l
  rw [Nat.card_fin n, cut_eq_self ((Acts.degree_mul_lt_add (natDegree_X_pow_le _) g).trans_le (Nat.cast_le.2 l)), cut_cut_eq, cut_cut_eq,
    show (T.shift a).entry i j (X ^ Q.len a i * p) = X ^ Q.len a i * T.entry i j p by rw [entry, entry, shift, euler_shift, mul_left_comm]]
  refine modByMonic_eq_of_dvd_sub (monic_X_pow _) ((pow_dvd_pow _ (min_le_left ..)).trans ?_)
  rw [← mul_sub, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow _ (Q.len_nat .. ▸ Q.len_mono fit i)).trans (dvd_modByMonic_sub ..))

end

theorem integral_le [Infinite α] {A : Adele → α → K.Sub Unit} {σ η} (h : x.Circle A σ b) (o : ∀ θ k, On ℬ.sitesᶜ (A θ k)) (z : 0 ≤ D) (hε : 0 ≤ ε)
    (thick : ∀ k ∈ D.support, ε ≤ D k) (ha : 0 ≤ a) (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) (θ₀)
    (near : ∀ E ∈ [D, D + D], ∫ θ in Adele.cell 1, dist (x.window κ (A (θ₀ + θ)) E a m) (x.jets κ (A (θ₀ + θ)) m) ≤ η / 2) :
    ∫ θ in Adele.cell 1, exc ((ℬ.res.opers κ κ T.entry).image (x.jets κ (A (θ₀ + θ)) m)) (x.jets κ (A (θ₀ + θ)) m) ≤ η := by
  have j := h.continuous_jets hm fit
  have c {E} (z : 0 ≤ E) := ((h.continuous_window z a m).dist j).onCellAt θ₀
  refine le_trans ?_ ((add_le_add (near (D + D) (by simp)) (near D (by simp))).trans_eq (add_halves η))
  rw [← MeasureTheory.integral_add (c (add_nonneg z z)) (c z)]
  refine MeasureTheory.integral_mono ((continuous_excess₃ ((Lin.Map.continuous_image _).comp j) j).onCellAt _)
    ((c (add_nonneg z z)).add (c z)) fun θ => (excess_triangle₄ _ (x.window κ (A (θ₀ + θ)) D a m) _).trans (add_le_add ?_ (excess_le_dist₂ ..))
  exact (excess_mono₃ le_rfl (T.window_le x w (h.on _) (o _) z hε thick ha hm fit)).trans
    ((Lin.Map.excess_image_le₄ ..).trans ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))

end Differential

theorem Row.Circles.eventually_differential [Infinite α] {x : Row α 𝒜} {β : Type*} {A : β → Adele → α → K.Sub Unit} {σ η} (h : x.Circles A σ b) (hm : 0 ≤ m) (p : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {κ : Type} [Finite κ] {Z} (ℬ : Ordinary (Q.mul Z) R K) (T : Differential Q R ε), m ≤ Nat.card κ → 𝒜.Widens ℬ.toActs →
      ∀ y, (∀ θ k, On ℬ.sitesᶜ (A y θ k)) → ∀ θ₀, ∫ θ in Adele.cell 1, exc ((ℬ.res.opers κ κ T.entry).image (x.jets κ (A y (θ₀ + θ)) m)) (x.jets κ (A y (θ₀ + θ)) m) ≤ η := by
  have lim := (((tendsto_id.const_div_atTop m).mul_const (b + 2)).const_mul 8).eventually_le_const (u := η / 2) (by simpa)
  obtain ⟨s, i, hs, ms⟩ := (lim.and ((eventually_gt_atTop 0).and (eventually_ge_atTop m))).exists
  obtain ⟨δ, u, d⟩ := ((h.uniform (4 * s)).and self_mem_nhdsWithin).exists
  have := fine_neBot (α := α) (M := 2 * s) (by positivity)
  obtain ⟨D, t, e⟩ := (fine_thin (α := α) (M := 2 * s) (half_pos d)).exists
  filter_upwards [self_mem_nhdsWithin, (D.support.eventually_all.2 fun k s => eventually_le_nhds ((t k).1.lt_of_ne' (Finsupp.mem_support_iff.1 s))).filter_mono
    nhdsWithin_le_nhds] with ε z thick κ _ Z ℬ T fit w y o θ₀
  have := mass_add D D
  refine T.integral_le x w (h.circle y) o t.nonneg (le_of_lt z) thick hs.le hm fit θ₀ ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨(u _ (t.mono (half_le_self (le_of_lt d))) (by linarith) hm fit hs ms le_rfl (by linarith) y θ₀).trans i,
    (u _ (add_halves δ ▸ t.add t) (by linarith) hm fit hs ms le_rfl (by linarith) y θ₀).trans i⟩

end RankTwoForms.Integers.Orbits
