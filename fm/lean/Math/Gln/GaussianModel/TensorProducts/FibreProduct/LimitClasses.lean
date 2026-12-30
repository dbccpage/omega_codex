import Gln.GaussianModel.TensorProducts.FibreProduct.Defs
import Gln.GaussianModel.AllRanks.Limit.Main

namespace GaussianTensorProducts.Product
open Grand Grand.Limit Build Filter Topology
open Chow (of)

attribute [local instance] ratField

variable {n : ℕ} [NeZero n]

structure SummableMajorantData (S : Single n) (k : ℕ) where
  Q : Type
  [inst : PlacesWithClasses n Q]
  (weak strong : ℕ)
  le : weak ≤ strong
  mem {c : Chain n} : (∃ q : Q, Limit.chain q = c) ↔ c.IsFixed ∧ HasOrder weak c ∧ c.val ≠ 0
  majorant_eq : ∃ C > 0, ∀ q : Q, majorant q = C * maj strong (Limit.chain q)
  approx : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ c : Chain n, HasOrder weak c → |maj strong c - Δ c.val| ≤ ε * maj weak c
  major : ∃ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) ∧ ∀ {c : Chain n} {m}, c.HasMajorant φ m → HasOrder weak c ∧ 1 * maj weak c ≤ m
  Near : (Q → ℝ) → (ℕ → Val (Exponent n) → ℝ) → Prop
  exists_near {u} : IsConvex u → ∃ Δ, Near u Δ
  add {u v Δ Δ'} : Near u Δ → Near v Δ' → Near (u + v) (Δ + Δ')
  convex {u Δ} : Near u Δ → IsConvex u
  polytope {u Δ} : Near u Δ → ∀ j, IsPolytope (Δ j)
  close {u Δ} : Near u Δ → ∀ ε > 0, ∀ᶠ j in atTop, ∀ q, |u q - Δ j (Limit.chain q).val| ≤ ε * maj weak (Limit.chain q)
  tendsto {A : Type} [Fintype A] {u : A → Q → ℝ} {Δ : A → _} : (∀ a, Near (u a) (Δ a)) →
    Tendsto (fun j => (S.numbers.num (∏ a, of (Δ a j)) : ℂ)) atTop (𝓝 (num (∏ a, cls (u a))))
  act (h : linearGL n) : ∃ T, IsPullback (P := Q) (h • ·) T ∧ ∀ x, num (T x) = ((𝔸.absDet h.1 ^ frank n)⁻¹ : ℝ) * num x
  symmetries : 2 ≤ n → Symmetries Q
  fibre : ∃ H : Q → ℝ, IsConvex H ∧ num (cls (Limit.z (P := Q)) * cls (Limit.z' (P := Q)) * cls H ^ (2 * (n - 1))) ≠ 0

attribute [instance] SummableMajorantData.inst

theorem Single.nonempty_limitClassData (Y : Single n) (k₀ : ℕ) : Nonempty (SummableMajorantData Y k₀) := by
  obtain ⟨k₁, places⟩ := Y.places
  choose! k₂ exceptional using Y.exceptional
  obtain ⟨k, -, ψ, sum, cube⟩ := exists_cube n (k₀ + k₁ + k₂)
  obtain ⟨l, hl, approx⟩ := exists_approx n k
  obtain ⟨r, C, hC, exponent⟩ := exists_exponent (NeZero.ne n) l
  obtain ⟨Z, Z', H, pZ, pZ', pH, legs, ne⟩ := Y.fibre
  have gauges (C : ℝ) (j) (h : j ≤ k₀ + k₁ + k₂) : Summable fun i => (C • ψ i).gauge j := (sum.mul_left |C|).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..)
    fun i => (gauge_le_size ..).trans ((size_mono h _).trans_eq (size_smul ..))
  have under' {C : ℝ} (hC : 0 < C) {c : Chain n} {m} (h : c.HasMajorant (fun i => C • ψ i) m) : HasOrder k c ∧ C * maj k c ≤ m :=
    (hasOrder_and_majorant_le (M := m / C) fun φ s => let ⟨a, b, e⟩ := cube ⟨φ, s⟩; hasSum_le (fun i => (le_abs_self _).trans <| by
      simpa [abs_of_pos hC, hC.ne'] using mul_le_of_le_one_left (abs_nonneg (c.val (ψ i))) (b i)) (e c) (HasSum.div_const h C)).imp id (le_div_iff₀' hC).1
  have under {c m} := @under' C hC c m
  obtain ⟨K, sees⟩ := places _ (gauges C _ (by omega))
  have exist : ∃ c : Chain n, c.IsFixed ∧ HasOrder k c ∧ c.val ≠ 0 := by
    by_contra! no
    have e : 2 * frank n - 1 = 2 * (n - 1) + 1 := by have := NeZero.pos n; change 2 * n - 1 = _; omega
    rw [e] at sees
    have p : ∀ j, IsPolytope (Fin.cons (α := fun _ => _) Z' H j) := Fin.cases pZ' pH
    have key {D} (t : IsToric D) : 0 ≤ Y.numbers.num (of D * of Z' * ∏ a, of (H a)) := le_of_forall_pos_le_add fun ε z => by
      obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z K
      have := sees δ D _ d t p fun c m f hm => by
        have m0 := HasSum.nonneg (fun _ => abs_nonneg _) hm
        simp [no c f (under hm).1, t.map_zero, (p _).toric.map_zero, m0, d]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc] at this
      linarith
    exact ne (le_antisymm (by simpa using key pZ.toric.neg) (key pZ.toric))
  obtain ⟨o, rfl, rfl⟩ : ∃ o : Orders n, o.weak = k ∧ o.scale = C := ⟨⟨k, l, r, C, hl, hC, approx, exponent, exist⟩, rfl, rfl⟩
  obtain ⟨m, hY, hv, hw⟩ : ∃ m : Model (Exponent n) (frank n) o.Place, m.Y = Y.numbers ∧ (∀ p, m.val p = p.chain.val) ∧ ∀ p, m.weak p = o.scale * maj o.weak p.chain := by
    refine ⟨⟨Y.numbers, fieldRank_pos n, Y.signed, fun p => p.chain.val, fun p => o.scale * maj o.weak p.chain,
      fun p => mul_le_mul_of_nonneg_left (p.weak.mono o.le).2 hC.le, ⟨?_, fun ⟨φ, e⟩ => ⟨φ.val, e.symm⟩⟩,
      fun h ε hε => by simpa only [mul_assoc] using h.1 _ (mul_pos hε hC), K, ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨φ, rfl⟩
      exact (o.exponent φ).imp fun _ e => funext fun p => e.2 _
    refine fun ε D Δ hε t p a b => sees ε D Δ hε t p fun c m f hm => ?_
    obtain e | ne := eq_or_ne c.val 0
    · have m0 := HasSum.nonneg (fun _ => abs_nonneg _) hm
      simp [e, t.map_zero, (p _).toric.map_zero, m0, hε]
    · exact ⟨neg_le_of_abs_le ((a ⟨c, f, (under hm).1, ne⟩).trans (mul_le_mul_of_nonneg_left (under hm).2 hε.le)),
        fun j => (b j ⟨c, f, (under hm).1, ne⟩).trans (under hm).2⟩
  let _ : Module ℚ (Exponent n) := Module.compHom _ (algebraMap ℚ ℝ)
  let S : PlacesWithClasses n o.Place := { o.places, m.classes with }
  have scale {f : o.Place → o.Place} {K} (h : ∀ p, maj o.weak (f p).chain ≤ K * maj o.weak p.chain) (p) : m.weak (f p) ≤ K * m.weak p := by
    rw [hw, hw, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h p) hC.le
  have cl {Δ} (h : IsPolytope Δ) : m.gauge.inc (of Δ) = cls fun p => Δ (m.val p) := ((m.convex h).tame.cls_eq.trans (m.lim_polytope h)).symm
  have act (g : linearGL n) : ∃ T, IsPullback (P := o.Place) (g • ·) T ∧ ∀ x, num (T x) = ((𝔸.absDet g.1 ^ frank n)⁻¹ : ℝ) * num x := by
    obtain ⟨K, hK⟩ := exists_majorant_smul g.1 o.weak
    obtain ⟨T, a, b, c⟩ := m.exists_pull (g • ·) _ (by simpa only [hv] using Orders.val_smul (o := o) g) (scale fun p => (hK _ p.weak).2)
    exact ⟨T, ⟨S.convex_act g, a, b _⟩, c _ fun Δ p => by rw [hY, ← inv_pow, ← map_inv]; exact Y.act g⁻¹ Δ p⟩
  refine ⟨{
    Q := o.Place, inst := S, weak := o.weak, strong := o.strong, le := o.le, majorant_eq := ⟨_, hC, fun _ => rfl⟩, approx := o.approx, act
    mem := ⟨fun ⟨q, e⟩ => e ▸ ⟨q.fixed, q.weak, q.ne_zero⟩, fun ⟨a, b, c⟩ => ⟨⟨_, a, b, c⟩, rfl⟩⟩
    major := ⟨_, gauges 1 _ (by omega), under' one_pos⟩
    Near u Δ := IsConvex u ∧ m.Approx u Δ ∧ ∀ j, IsPolytope (Δ j)
    exists_near c := (m.approx_convex c).imp fun _ => .intro c
    add a b := ⟨a.1.add b.1, a.2.1.add b.2.1, fun j => (a.2.2 j).add (b.2.2 j)⟩
    convex a := a.1
    polytope a := a.2.2
    close a ε e := (a.2.1.eventually (div_pos e hC)).mono fun j h q => by simpa only [hv, hw, ← mul_assoc, div_mul_cancel₀ _ hC.ne'] using! h q
    tendsto a := ?_, symmetries two := ⟨act, ?_, ?_⟩
    fibre := ⟨_, IsConvex.sum (s := .univ) fun a _ => m.convex (pH a), fun e => ne ?_⟩ }⟩
  · simp only [(a _).1.tame.cls_eq, ← hY]
    exact ((m.num.continuous.tendsto _).comp (Model.tendsto_prod (a · |>.2.1))).congr fun _ => m.num_inc _
  · obtain ⟨T, a, b, -⟩ := m.exists_pull .mirror _ (by simpa only [hv] using Orders.val_mirror (o := o)) (scale fun p => p.weak.hasOrder_fieldMirror.2)
    exact ⟨T, S.convex_mirror, a, b _⟩
  swap
  · have := re_num_prod_eq_zero (fun _ => Chain.z_nonneg _) isConvex_z (fun a => m.convex (pH a)) e
    rw [← hY, ← Complex.ofReal_re (m.Y.num _), ← m.num_inc]
    simp only [map_mul, map_prod, cl pZ, cl pZ', cl (pH _)]
    change (num (P := o.Place) (cls _ * cls _ * _)).re = 0
    rw [cls_congr fun p => (congrArg Z (hv p)).trans (legs _).1, cls_congr fun p => (congrArg Z' (hv p)).trans (legs _).2, cls_real_mul, cls_real_mul,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ this)
  obtain ⟨c₀, m₀, f₀, h₀, tube, sees⟩ := exceptional two _ (gauges o.scale _ (by omega))
  refine ⟨⟨c₀, f₀, (under h₀).1, val_ne_zero tube fun φ => (exponent φ).imp fun _ h => h.2 _⟩, tube, fun E t pos lt => ?_⟩
  by_contra! null
  obtain ⟨D, a⟩ := m.approx_tame t
  have ext (p : o.Place) : Function.extend Orders.Place.chain E 0 p.chain = E p := S.chain_injective.extend_apply ..
  refine lt.ne' ((ext _).symm.trans (sees _ D (Function.extend_nonneg pos le_rfl) a.toric (fun ε hε => (a.eventually hε).mono fun j h c M f hM => ?_) ?_))
  · obtain e | ne := eq_or_ne c.val 0
    · rw [Function.extend_apply' _ _ _ fun ⟨p, k⟩ => p.ne_zero (k ▸ e), e, (a.toric j).map_zero]
      simpa using mul_nonneg hε.le (HasSum.nonneg (fun _ => abs_nonneg _) hM)
    · have := h ⟨c, f, (under hM).1, ne⟩
      rw [hv, hw, ← ext] at this
      exact this.trans (mul_le_mul_of_nonneg_left (under hM).2 hε.le)
  intro Z b Δ pZ eZ p
  have t : Tendsto (fun j => m.gauge.inc (of Z * of (D j) * ∏ i, of (Δ i))) atTop
      (𝓝 ((cls fun p => Z (m.val p)) * cls E * ∏ i, cls fun p => Δ i (m.val p) : Class o.Place)) := by
    simp only [map_mul, map_prod, cl pZ, cl (p _), t.cls_eq]
    exact (a.tendsto.const_mul _).mul_const _
  refine hY ▸ (Model.tendsto_num t).mono_right (congrArg 𝓝 (?_ : 0 = (num (P := o.Place) _).re)).ge
  rw [cls_congr fun p => (congrArg Z (hv p)).trans (eZ _), cls_real_mul, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine (mul_eq_zero_of_right _ (re_num_prod_eq_zero pos isConvex_z (fun i => m.convex (p i)) (null _ ?_))).symm
  obtain ⟨s, hs, e⟩ := IsPolytope.fun_sum (s := .univ) fun i _ => p i
  exact ⟨s, hs, funext fun q => by rw [hv]; exact congrFun e _⟩

end GaussianTensorProducts.Product
