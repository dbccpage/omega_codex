import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.BoundedGrowth
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.OperatorMatrices
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.ChartIndependence

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Finset
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {P A I : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [Fintype A] [DecidableEq A] [Fintype I]

theorem len_mul_mul_le {u v : Bop K} {θ θ' s : ℝ} (h : ‖u‖ ≤ (ℓ : ℝ) ^ (θ' - θ - s)) (k : ‖v‖ ≤ (ℓ : ℝ) ^ s) (a) : (u * a * v).len θ ≤ a.len θ' := by
  have n {u : Bop K} {s : ℝ} (h : ‖u‖ ≤ (ℓ : ℝ) ^ s) : ‖Bop.power K s * u‖ ≤ 1 := by grw [norm_mul_le, h, Bop.norm_power, ← Real.rpow_add l_pos]; simp
  refine le_trans (le_of_eq ?_) ((Bop.isSize_len θ').mul_le a (n h) (n k))
  rw [← Bop.len_power_mul _ s, ← Bop.len_power_mul _ (θ' - θ - s), ((Bop.on_power ∅ s).central (u * a)).left_comm]; simp only [mul_assoc]; congr 1; ring

theorem len_le_add (a : Bop K) (θ : ℝ) {τ : ℝ} (p : 0 ≤ τ) : a.len (θ + τ) ≤ a.len θ + τ := by
  have := a.lattice_within
  refine (len_triangle a.lattice (ball θ) (ball (θ + τ))).trans (add_le_add le_rfl ?_)
  have e := (Bop.len_power_mul (1 : Bop K) θ τ).trans (Bop.len_idem norm_one.le (mul_one 1) p)
  rw [Bop.len, Bop.lattice_power_mul] at e; simpa using e.le

theorem sum_len_le_sum [AdicField σ K] (w : A → ℕ) (a : I → Bop K) (b : A → Bop K) (U V : A → I → Bop K) {θ : ℝ} {θs s : I → ℝ}
    (n : ∀ k i, ‖U k i‖ ≤ (ℓ : ℝ) ^ (θs i - θ - s i) ∧ ‖V k i‖ ≤ (ℓ : ℝ) ^ s i)
    (h : ∀ k k', w k ≤ w k' → ‖∑ i, U k i * a i * V k' i - if k = k' then b k else 0‖ ≤ (ℓ : ℝ) ^ (-θ)) : ∑ k, (b k).len θ ≤ ∑ i, (a i).len (θs i) := by
  obtain _ | _ := isEmpty_or_nonempty A
  · simpa using sum_nonneg fun i _ => (a i).len_nonneg (θs i)
  obtain ⟨o⟩ := id ‹Nonempty A›
  obtain ⟨S, c, all⟩ := Bop.exists_on_family (Sum.elim a (Sum.elim b (Sum.elim U.uncurry V.uncurry)))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Function.uncurry] at all
  obtain ⟨oa, ob, oU, oV⟩ := all
  obtain ⟨T, E, d, oE, mE⟩ := Bop.exists_units K A c
  have rule {p : Bop K} (h : p.On S) (x y u v q) : E x y * p * (E u v * q) = if y = u then E x v * (p * q) else 0 := by
    rw [(h.commute (oE u v).1 d).mul_mul_mul_comm, mE, ite_mul, zero_mul]
  have corner {p : Bop K} (h : p.On S) (θ) := Bop.len_idem_mul (oE o o).2.1 (by simp [mE]) (oE o o).1 (h.mono d.subset_compl_right) θ
  let N (k k') := ∑ i, U k i * a i * V k' i
  let M (k k') := if w k ≤ w k' then if k = k' then b k else 0 else N k k'
  have oM (k k') : (M k k').On S := by simp only [M]; split_ifs; exacts [ob k, .zero, .sum fun i _ => ((oU k i).mul (oa i)).mul (oV k' i)]
  have block (x y) : E o x * (∑ k, ∑ k', E k k' * M k k') * E y o = E o o * M x y := by
    rw [← mul_one (E o x), ← mul_one (E y o)]; simp only [mul_sum, sum_mul, rule .one, ite_mul, one_mul, rule (oM _ _)]; simp
  have low := Bop.sum_len_le (a := ∑ k, ∑ k', E k k' * M k k') univ w (fun x => (oE o x).2.1) (fun x => (oE x o).2.1) (fun x y n l => by rw [block]; simp [M, n, l]) θ
  simp only [block, corner (oM _ _)] at low
  refine le_of_mul_le_mul_left ?_ ((E o o).rank_nonneg.lt_of_ne' (mt Bop.rank_eq_zero.1 (oE o o).2.2))
  rw [mul_sum, mul_sum]
  calc _ ≤ _ := le_of_eq_of_le (by simp [M]) low
    _ = (∑ k, ∑ k', E k k' * N k k').len θ := .symm <| Bop.len_congr <| by
      simp only [← sum_sub_distrib, ← mul_sub]
      iterate 2 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ => ?_
      grw [norm_mul_le, (oE _ _).2.1, one_mul]; simp only [M]; split; exacts [h _ _ ‹_›, by simp; positivity]
    _ = (∑ i, (∑ k, E k o * U k i) * (E o o * a i) * ∑ k, E o k * V k i).len θ := by
      congr 1; symm
      simp only [sum_mul, rule (oU _ _), ite_true]; simp only [N, mul_sum, rule ((oU _ _).mul (oa _)), ite_true]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := (le_sum_of_subadditive (Bop.len · θ) (Bop.isSize_len θ).zero.le (Bop.len_add_le · · θ) _ _).trans <| sum_le_sum fun i _ => by
      refine (len_mul_mul_le (s := s i) ?_ ?_ _).trans (corner (oa i) _).le <;>
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_ <;> grw [norm_mul_le, (oE _ _).2.1, one_mul]
      exacts [(n k i).1, (n k i).2]

omit [DecidableEq A] in
theorem exists_row [AdicField σ K] {S : Set Site} (c : S.Countable) : ∃ (T : Finset Site) (E : A → Bop K), ∃ w > (0 : ℝ), Disjoint S T ∧ (∀ k, (E k).On T) ∧
    ∀ a : A → Bop K, (∀ k, (a k).On (↑T)ᶜ) → ∀ θ, len (univ.sup fun k => (a k).lattice) (ball θ) = w * (∑ k, E k * a k).len θ := by
  obtain ⟨T, E, w, p, d, o, e⟩ := Bop.exists_squeeze K Unit A c
  refine ⟨T, E (), w, p, d, o (), fun a h θ => .trans ?_ ((e (.of fun _ => a) (fun _ => h) θ).trans (by simp))⟩
  rw [Bop.matLen]; congr 1
  classical
  refine ge_antisymm (fun _ k => ?_) (Finset.sup_le fun k _ => ?_)
  · obtain ⟨x, m, rfl⟩ := (mem_act _).1 k
    convert sum_mem (t := univ) fun v k => le_sup (f := fun k => (a k).lattice) k ((mem_act _).2 ⟨_, ValuedField.mem_ball_iff.1 m v, rfl⟩)
    ext; simp [Bop.onMap_toMap_apply]
  · grw [← Bop.act_toMap_le (a := .single k () (1 : Bop K)) (t := 0) fun _ _ => by rw [Matrix.single_apply]; split <;> simp, ← act_comp, ← Bop.toMap_mul]
    simp [Bop.lattice]

variable [AdicField σ K]

variable (σ) in
def Compares (Y Z : Set P) (u : ℝ → P → ℝ) (Θ ε : ℝ) (𝕜 : Coef) (C T : ℕ) (η τ κ κ' : ℝ) : Prop :=
  ∀ {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] (w : A → ℕ) (z : A → P) (y : I → P)
    (ψ : A → Thin (Var P) η V) (φ : I → Thin (Var P) η V) (θ : ℝ) (θs s : I → ℝ) (U W : A → I → ∀ i, Matrix (V i) (V i) Cl),
    (∀ k, z k ∈ Y) → θ ∈ Set.Icc 0 Θ → (∀ j, y j ∈ Y ∧ θs j ∈ Set.Icc 0 Θ) → (∀ k j, Sized (θs j + τ - θ - s j) (U k j) ∧ Sized (s j) (W k j)) →
    (∀ k k', w k ≤ w k' → ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜 Z) →
      Sized (-T) fun i => ∑ j, U k j i * (φ j).at C (y j) i (f i) * W k' j i - if k = k' then (ψ k).at C (z k) i (f i) else 0) →
    ∑ k, (κ * θ + κ' - u θ (z k) - ε) ≤ ∑ j, (κ * θs j + κ' - u (θs j) (y j) + ε)

theorem IsLength.compares {Y Z : Set P} {u} {Θ ε : ℝ} (h : IsLength K Z u) (inn : Inner Y Z) (t : 0 ≤ Θ) (p : 0 < ε) :
    ∃ 𝕜 T κ κ', ∃ η > 0, ∃ τ > 0, ∀ᶠ C in atTop, Compares σ Y Z u Θ ε 𝕜 C T η τ κ κ' := by
  obtain ⟨a, S, C₀, η, w, κ, κ', cS, pη, pw, h⟩ := h Θ t _ (half_pos p)
  obtain ⟨𝕜, int⟩ := a.int
  obtain ⟨S', cS', all⟩ := Bop.exists_on_family (Sum.elim a.left.uncurry a.right.uncurry)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Function.uncurry] at all
  obtain ⟨T, E, w', pw', dT, oE, row⟩ := exists_row (K := K) (A := a.Col) (cS'.union a.chart.sites.countable_toSet)
  obtain ⟨τ, pτ, lτ⟩ := exists_pos_mul_lt (half_pos p) (w * w')
  have lim : Tendsto (fun D : ℕ => (ℓ : ℝ) ^ (-D + 1 : ℝ)) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one _ one_lt_l).comp
    (tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  obtain ⟨D, lD⟩ := (eventually_all.2 fun k => eventually_all.2 fun j => (((lim.const_mul ‖a.left k j‖).mul_const ‖a.right k j‖).const_mul ‖E k‖).eventually_le_const
    (u := (ℓ : ℝ) ^ (-Θ)) (by simpa using Real.rpow_pos_of_pos l_pos _)).exists
  refine ⟨𝕜, D, κ, κ', η, pη, τ, pτ, ?_⟩
  filter_upwards [inn.deep, eventually_ge_atTop C₀] with C deep lC V _ _ ch A I _ _ _ ord z y ψ φ θ θs s U W mz mθ my sz err
  obtain ⟨R, dR, one⟩ := exists_chart_one K ch.poly ch.nonempty (cS.union (cS'.union (T.countable_toSet.union a.chart.sites.countable_toSet)))
  simp only [Set.disjoint_union_left] at dR dT
  have d : Disjoint R.sites a.chart.sites := mod_cast dR.2.2.2.symm
  let x (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (j) := ordOp K (R.tens a.chart d) (actOn μ (a.mat j))
  let L : (a.Index → Bop K) →+ Bop K := .mk' (fun x => ∑ k, E k * ∑ j, a.left k j * x j * a.right k j) fun _ _ => by simp [mul_add, add_mul, sum_add_distrib]
  have eL (x) : L x = ∑ k, E k * ∑ j, a.left k j * x j * a.right k j := rfl
  have near (Λ : Thin (Var P) η V) {z θ} (m : z ∈ Y) (t : θ ∈ Set.Icc 0 Θ) : |κ * θ + κ' - w * w' * (L (x (Λ.at C z))).len θ - u θ z| ≤ ε / 2 := by
    obtain ⟨Λ', e⟩ := Λ.exists_scale lC le_rfl
    rw [mul_assoc, eL, ← row _ fun k => .sum fun j _ => (((all.1 k j).mono dT.1.subset_compl_right).mul ((on_ordOp ..).mono ?_)).mul
      ((all.2 k j).mono dT.1.subset_compl_right), ← e]
    · exact h Λ' R d dR.1 (ordOp_eq_one.2 one) z (inn.subset m) θ t
    · simpa using And.intro dR.2.2.1.subset_compl_left dT.2.subset_compl_right
  have o (Λ : Thin (Var P) η V) {z} (m : z ∈ Y) (j) : Ordinary (actOn (Λ.at C z) (a.mat j)) :=
    let ⟨𝕜', b, l, k⟩ := (Λ.bound.and ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z))).exists
    .of_le (r := 1) 𝕜' (b.mono fun i b u v => b _ _ ((deep z m).bound ((int j i u.2 v.2).1.mono l) k fun y m => ((int j i u.2 v.2).2 y m).trans (one_pow _).ge) u.1 v.1)
  have norm {s} {U : ∀ i, Matrix (V i) (V i) Cl} : Sized s U → ‖ordOp K R U‖ ≤ (ℓ : ℝ) ^ s := fun ⟨_, c, _, b⟩ =>
    norm_ordOp_le_of_mul R (by positivity) c (b.mono fun i b u v => Real.rpow_mul_natCast l_pos.le .. ▸ (b u v).2)
  have key := sum_len_le_sum (θ := θ) (θs := (θs · + τ)) (s := s) ord (fun j => L (x ((φ j).at C (y j)))) (fun k => L (x ((ψ k).at C (z k))))
    (fun k j => ordOp K R (U k j)) (fun k j => ordOp K R (W k j)) (fun k j => (sz k j).imp norm norm) fun k k' l => ?_
  · have key := mul_le_mul_of_nonneg_left key (mul_nonneg pw pw'.le)
    rw [mul_sum, mul_sum] at key
    refine le_trans (sum_le_sum fun k _ => ?_) (key.trans (sum_le_sum fun j _ => ?_))
    · linarith [abs_le.1 (near (ψ k) (mz k) mθ)]
    · grw [len_le_add _ _ pτ.le]; linarith [abs_le.1 (near (φ j) (my j).1 (my j).2)]
  have comm (U W x) : ordOp K R U * L x * ordOp K R W = L fun j => ordOp K R U * x j * ordOp K R W := by
    simp only [eL, mul_sum, sum_mul, mul_assoc]; congr! 2 with k _ j
    rw [← ((oE k).commute_ordOp R dR.2.2.1 U).left_comm, ← ((all.1 k j).commute_ordOp R dR.2.1 U).left_comm, ((all.2 k j).commute_ordOp R dR.2.1 W).eq]
  have eq : (∑ j, ordOp K R (U k j) * L (x ((φ j).at C (y j))) * ordOp K R (W k' j) - if k = k' then L (x ((ψ k).at C (z k))) else 0) =
      L (x fun i f => ∑ j, U k j i * (φ j).at C (y j) i f * W k' j i - if k = k' then (ψ k).at C (z k) i f else 0) := by
    simp only [comm]; rw [← map_sum, ← L.map_zero, ← apply_ite, ← map_sub]; congr 1; ext1 c
    have oU (j) := (sz k j).1.ordinary.kronecker (.one (ι := a.Row))
    have oW (j) := (sz k' j).2.ordinary.kronecker (.one (ι := a.Row))
    have oφ (j) := o (φ j) (my j).1 c
    trans ordOp K (R.tens a.chart d) fun i => ∑ j, actOn (fun i f => U k j i * (φ j).at C (y j) i f * W k' j i) (a.mat c) i -
      if k = k' then actOn ((ψ k).at C (z k)) (a.mat c) i else 0
    · simp only [actOn_mul_mul]
      rw [ordOp_sub _ (.sum fun j _ => ((oU j).mul (oφ j)).mul (oW j)) (by split; exacts [o _ (mz k) c, .zero]), ordOp_sum _ fun j _ => ((oU j).mul (oφ j)).mul (oW j),
        Pi.sub_apply, Finset.sum_apply]
      refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) (by split <;> simp [x])
      rw [ordOp_mul _ ((oU j).mul (oφ j)) (oW j), ordOp_mul _ (oU j) (oφ j), ordOp_kronecker _ _ _ (sz k j).1.ordinary, ordOp_kronecker _ _ _ (sz k' j).2.ordinary,
        (commute_ordOp R a.chart d (W k' j) _).eq, ← ordOp_one_kronecker (R := a.chart) one d]
      simp only [Matrix.one_kronecker_one]; rw [mul_assoc _ (ordOp K _ fun _ => 1), ordOp_one_mul, ← mul_assoc, mul_assoc _ _ (ordOp K _ fun _ => 1), ordOp_mul_one]
    · refine congrArg _ (funext fun i => Matrix.ext fun u v => ?_); split <;> simp [actOn, Matrix.sum_apply]
  rw [eq, eL]; simp only [mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  refine le_trans ?_ ((lD c j).trans (Real.rpow_le_rpow_of_exponent_le one_lt_l.le (neg_le_neg mθ.2)))
  grw [norm_mul_le, norm_mul₃_le]; gcongr
  exact norm_ordOp_le _ (by positivity) ((Sized.uniform (S := Integral 𝕜 Z) ⟨0, zero_mem (Integral 𝕜 Z)⟩
    (x := fun i f => ∑ j, U k j i * (φ j).at C (y j) i f * W k' j i - if k = k' then (ψ k).at C (z k) i f else 0) (err k k' l)).mono
      fun i b u v => b _ (int j i u.2 v.2) u.1 v.1)

theorem IsLength.mono {U Y : Set P} {u} (h : IsLength K Y u) (s : U ⊆ Y) : IsLength K U u := fun Θ t ε p =>
  let ⟨a, S, C, η, w, κ, κ', c, pη, pw, h⟩ := h Θ t ε p
  ⟨{ a with int := a.int.imp fun _ h j i u v => Integral_anti s (h j i u v) }, S, C, η, w, κ, κ', c, pη, pw, fun Λ R d e o z m => h Λ R d e o z (s m)⟩

end SteinbergForms.Length
