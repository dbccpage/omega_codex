import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.ScalarDivision

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter Topology MeasureTheory Finset
open SteinbergRankThree (AdicField Bop)
open scoped NNReal

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Set Gd} {B Z : Set LeafGroup} {δ ε : D'ˣ} {ι : Type} [Fintype ι]
  {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {w : Fin 2 → Width} {η e : Width} {R : ℕ} {u : L.Fun} {ρ : σ → TubeGroup → ProductSquare → ℝ≥0}

theorem exists_le_of_polys (h : u ∈ polys L.toCuts ρ) : ∃ n : ℕ, L.Le u fun i g z => (ℓ * height z) ^ (n * σ.N i) * ρ i g z :=
  let ⟨_, a, l⟩ := h; a.out.imp fun _ a => le_congr l (a.mono fun _ a g z => mul_le_mul_left (a g z) _)

theorem isNef_height_pow (n : ℕ) : IsNef fun (i : σ) (_ : TubeGroup) (z : ProductSquare) => (ℓ * height z) ^ (n * σ.N i) :=
  (IsNef.ell.mul (nef_height ⊥).isNef).power (IsCount.N.const_mul n)

theorem moderate_sub (c : Hs m) {f : ProductSquare → Hs m} (h : IsFn ⊥ f) : Moderate fun z => ‖c.vec - (f z).vec‖₊ :=
  ((Moderate.const ‖c.vec‖₊).sup (.pi fun i => (Hs.isFn_vec i).comp h)).mono fun z => by
    simpa [sub_eq_add_neg] using IsUltrametricDist.nnnorm_add_le_max c.vec (-(f z).vec)

theorem sub_along_mem_polys (h : u ∈ polys L.toCuts 1) (c : Hs₂) (j t) :
    u - (slot 1 j).along L.toCuts (fun _ => c j) t u ∈ polys L.toCuts fun i _ z => ‖(c j).vec - (z 1 j).vec‖₊ ^ expo t i := by
  obtain ⟨n, l⟩ := exists_le_of_polys h
  obtain ⟨r, x⟩ := exists_region (c j)
  have o := (isAxis 1 c j).isOper (σ := σ) t
  refine ⟨_, ((Moderate.const (ℓ ^ (r + 2))).mul .height).poly ((IsCount.N.const_mul n).add (.expo t)), ?_⟩
  rw [show u - _ = L.app (fun i f => f - (slot 1 j).poly (expo t i) (fun _ => c j) f) u by simp [Jets.app_sub .id o, Slot.along]]
  refine l.app ((isNef_height_pow n).1.mul (.const 1)) (IsOper.id.sub o) (.of_forall fun 𝕜 R ε p => ⟨R + 1 + r, .of_forall fun i g _ f F z y =>
    le_mul_of_one_le_of_le (by simp [p.le]) ?_⟩)
  obtain ⟨k, a, b⟩ := exists_nat_pow_near (one_le_height z) one_lt_ell
  have le := (pow_le_pow_iff_right₀ one_lt_ell).1 (a.trans (mem_region_iff_height.1 y))
  have q : z ∈ region ProductSquare (k + 1 + r) := region_mono (by simp) (mem_region_iff_height.2 b.le)
  obtain ⟨_, s⟩ := ((slot 1 j).eventually_slice F.1 z).exists
  have := sub_taylorPoly_le (B := (ℓ * ℓ ^ (k + 1 + r)) ^ (n * σ.N i)) ⟨s, fun y l => (F.2 _ (region_mono (by omega) ((slot 1 j).set_mem q l))).trans
    (by dsimp only; grw [← mem_region_iff_height.1 ((slot 1 j).set_mem q l)]; simp)⟩ (region_mono (by simp) x) ((slot 1 j).get_mem q) (expo t i)
  simp only [Slot.set_get] at this
  rw [nnnorm_coord_sub, ← nnnorm_neg (_ - (c j).vec), neg_sub] at this
  simp only [Pi.mul_apply, Pi.sub_apply]; grw [Slot.poly, this, ← a]; exact le_of_eq (by simp only [slot, Slot.comp_get, Slot.pi_get]; ring)

def offset (δ : D'ˣ) (j : Fin 2) (z : ProductSquare) : ℝ≥0 := ‖(z 0 j).vec - (other δ z j).vec‖₊

theorem exists_offset {c : Hs₂} {j η} (p : 0 < η)
    (h : u ∈ polys L.toCuts fun i _ z => ‖((unitMat δ • c) j).vec - (z 1 j).vec‖₊ ^ expo ((2 + (Fintype.card ι - 1) * 3 : ℕ) * η) i) :
    ∃ x ∈ polys L.toCuts fun i _ z => offset δ j z ^ order ι η i, u - x ∈ L.vanishTo (fun z => gap (c j) (z 0 j)) η := by
  obtain ⟨𝕜, has⟩ := Coef.exists_subset (Set.finite_range (c j).vec)
  obtain ⟨n, l⟩ := exists_le_of_polys <| polys_mono (τ := fun i _ z => (‖(c j).vec - (z 0 j).vec‖₊ ⊔ offset δ j z) ^
    (2 * expo η i + expo (((Fintype.card ι - 1) * 3 : ℕ) * η) i)) (((((Moderate.const (height ((unitMat δ • c) j))).mul (moderate_entry 1 j)).pow
      (2 * m + 3)).mul (.const (height (c j)))).poly (.expo ((2 + (Fintype.card ι - 1) * 3 : ℕ) * η))) (by
    filter_upwards [eventually_exponent_nat_mul (2 + (Fintype.card ι - 1) * 3) η, eventually_exponent_nat_mul ((Fintype.card ι - 1) * 3) η] with i a b g z
    rw [a, b, ← add_mul, ← mul_pow]; refine pow_le_pow_left' ?_ _
    grw [vec_sub_le_gap, offset, ← IsUltrametricDist.nnnorm_add_le_max, sub_add_sub_cancel, mul_assoc, ← gap_le_height, ← gap_smul (unitMat δ j)⁻¹]
    simp [other]) h
  obtain ⟨x, l, v⟩ := peel (isNef_height_pow n) (nef_nnnorm fun i => (isFn_const (has ⟨i, rfl⟩)).sub ((Hs.isFn_vec i).comp (isFn_entry 0 j)))
    (nef_vec_sub (isFn_entry 0 j) (isFn_other δ j)) p (by positivity) l
  refine ⟨x, ⟨_, (((Moderate.const ℓ).mul .height).poly (IsCount.N.const_mul n)).mul (((moderate_sub (c j) (isFn_entry 0 j)).sup
    (b := offset δ j) (.pi (𝕜 := ⊥) fun i => ((Hs.isFn_vec i).comp (isFn_entry 0 j)).sub ((Hs.isFn_vec i).comp (isFn_other δ j)))).poly
      ((IsCount.expo η).const_mul 2)), le_congr l ((eventually_exponent_nat_mul ((Fintype.card ι - 1) * 3) η).mono fun i e g z => ?_)⟩,
    vanishTo_le_gap (𝕜 := ⊥) (isFn_entry 0 j) .one (fun _ => (mul_one _).ge) v⟩
  rw [e, mul_assoc _ 3]; rfl

theorem exists_offsets {c : Hs₂} (p : η.Pos) (h : u ∈ polys L.toCuts 1)
    (b : u ∈ box L.toCuts (· 1) (unitMat δ • c) fun j => (2 + (Fintype.card ι - 1) * 3 : ℕ) * η j) :
    ∃ x : Fin 2 → L.Fun, (∀ j, x j ∈ polys L.toCuts fun i _ z => offset δ j z ^ order ι (η j) i) ∧ u - ∑ j, x j ∈ box L.toCuts (· 0) c η := by
  have a := sub_along_mem_polys h (unitMat δ • c) 0 ((2 + (Fintype.card ι - 1) * 3 : ℕ) * η 0)
  have a' := sub_along_mem_polys (sub_mem h (polys_mono ((moderate_sub _ (isFn_entry 1 0)).poly (.expo _)) (.of_forall fun _ _ _ => (mul_one _).ge) a))
    (unitMat δ • c) 1 ((2 + (Fintype.card ι - 1) * 3 : ℕ) * η 1)
  rw [sub_sub_cancel, (mem_box h.choose_spec.2.1).1 b, sub_zero] at a'
  obtain ⟨⟨x, X, v⟩, y, Y, v'⟩ := And.intro (exists_offset (p 0) a) (exists_offset (p 1) a')
  have M := L.vanishTo_le_boxIdeal (fun j z => gap (c j) (z 0 j)) η
  exact ⟨![x, y], Fin.forall_fin_two.2 ⟨X, Y⟩, by rw [box]; convert add_mem (M 0 v) (M 1 v') using 1; simp; abel⟩

theorem exists_reach (δ r) : ∃ R, ∀ z ∉ region ProductSquare R, ℓ * height z ≤ ((∏ j, height (z 0 j)) * beyond r δ z) ^ 4 := by
  obtain ⟨y, v⟩ := exists_vertex (m := m)
  have p := ell_pos
  obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (ℓ * (ℓ ^ r * height fun j => unitMat δ j • y) ^ 2) one_lt_ell
  refine ⟨R, fun z n => ?_⟩
  have o : 1 ≤ beyond r δ z := one_le_prod (by simp)
  have : height z ≤ (ℓ ^ r * height fun j => unitMat δ j • y) * (height (z 0) * beyond r δ z) ^ 2 := by
    have : height (z 0) ≤ (ℓ ^ r * height fun j => unitMat δ j • y) * (height (z 0) * beyond r δ z) ^ 2 := by
      grw [← o, ← one_le_height fun j => unitMat δ j • y, ← one_lt_ell]; simp [sq]
    refine height_pi_le.2 ⟨(one_le_height _).trans this, Fin.forall_fin_two.2 ⟨this, height_pi_le.2 ⟨(one_le_height _).trans this, fun j => ?_⟩⟩⟩
    have a : spread (z 0 j) (other δ z j) ≤ ℓ ^ r * beyond r δ z ^ 2 := by
      grw [← le_self_pow₀ o two_ne_zero, beyond, ← single_le_prod (by simp) (mem_univ j), ← le_sup_right]; simp [p.ne']
    grw [height_le_spread (unitMat δ j • y) (z 1 j), show spread (unitMat δ j • y) (z 1 j) = spread y (other δ z j) by
      rw [← spread_smul (unitMat δ j)⁻¹]; simp [other], spread_triangle y (z 0 j), a, spread_le_height, height_eq_one v, height_entry (z 0),
      height_entry (fun j => unitMat δ j • y) j]
    exact le_of_eq (by ring)
  grw [← height_le_prod, ← mul_le_mul_iff_right₀ (height_pos z), mul_left_comm]
  refine le_trans (by grw [this]; exact le_of_eq (by ring)) (mul_le_mul_left (l.trans (not_le.1 (mt mem_region_iff_height.2 n))).le _)

def reach (δ : D'ˣ) (R : ℕ) : ℕ := (exists_reach δ (8 * R)).choose

theorem spread_other (h : Meets R ε) {z} (r : z ∈ region ProductSquare R) (j) : spread (z 0 j) (other ε z j) ≤ ℓ ^ (8 * R) := by
  obtain ⟨y, a, b⟩ := h
  have e : spread (y j) (other ε z j) = spread ((unitMat ε • y) j) (z 1 j) := by rw [← spread_smul (unitMat ε j)]; simp [other]
  have f {y : Hs₂} (h : y ∈ region _ R) := mem_region_iff_height.1 (mem_region_pi.1 h j)
  grw [spread_triangle _ (y j), e, spread_le_height, spread_le_height, f a, f b, f (mem_region_pi.1 r 0), f (mem_region_pi.1 r 1)]
  exact le_of_eq (by ring)

variable {c : ι → Hs₂} (b : Thin 1 B) (v : MeasurableSet V) (s : ∀ j, Spaced (c · j)) (p : η.Pos) (l : ∀ j, peakDeg m * (7 * η j) ≤ w 0 j)
include b v s p l

theorem exists_extension (j) (T : ℝ) : ∃ t₀ : ℤ, ∀ (t) (u : ι → L.Fun),
    (∀ x, ∃ τ, Tame (region ProductSquare (reach δ R)) t τ ∧ L.Le (u x) (τ * fun i _ z => offset δ j z ^ order ι (η j) i)) → ∃ Φ ∈ tubes L (canonical₂ w) V,
      (∀ x, L.only (strip B V δ) (Φ δ - u x) ∈ box L.toCuts (· 0) (c x) η) ∧ (t = t₀ → ∀ ε, Meets R ε → Φ ε ∈ L.ball R T) := by
  have O := isCount_order (σ := σ) (ι := ι) (η j)
  obtain ⟨E, tame⟩ := (((moderate_entry 0 j).poly O).mul (.prod univ fun k => poly_inv_metric (w k) k)).tame (R := reach δ R) subset_rfl
  obtain ⟨E', top⟩ := (((isMetric₂ w).1.mul ((IsWeight.const (ℓ ^ (8 * R))).power O)).eventually_le R L.bounded).exists
  refine ⟨⌊T - E'⌋ - E, fun t u h => ?_⟩
  choose τ a h using h
  choose n N k using fun x => ((a x).mul tame).majorant (fun z => one_le_mul (one_le_prod (by simp)) (one_le_prod (by simp))) _
    (exists_reach δ (8 * R)).choose_spec
  obtain ⟨Φ, t', e, small⟩ := exists_exactly (δ := δ) b v s p l (sum_induction (s := univ) n IsCount (fun _ _ => .add) (.const 0) fun x _ => N x) (8 * R) j
    (u := fun x => MulOpposite.op (dilate K (-(t + E : ℤ))) • u x) fun x => le_congr (le_dilate.2 (h x)) <| (k x).mono fun i k g z => by
      have pos : 0 < metric₂ w i g z := prod_pos fun _ _ => metric_pos ..
      have k := (k g z).trans (mul_le_mul_right (pow_le_pow_right₀ (one_le_mul (one_le_prod (by simp)) (one_le_prod (by simp)))
        (single_le_sum (f := n) (by simp) (mem_univ x) i)) _)
      simp only [Pi.mul_apply, prod_inv_distrib, ← mul_assoc] at k ⊢
      grw [offset, vec_sub_le_cross, mul_pow, mul_assoc, ← mul_assoc (τ ..), (mul_inv_le_iff₀ pos).1 k, size_neg, inv_mul_le_iff₀ (by simp), gauge, beyond]
      exact le_of_eq (by ring)
  refine ⟨_, Submodule.smul_mem _ (MulOpposite.op (dilate K (t + E : ℤ))) t', fun x => ?_, fun q ε meets => ?_⟩
  · simpa [smul_sub, smul_smul, ← MulOpposite.op_mul, ← dilate_add, -Int.cast_add] using Submodule.smul_mem _ (MulOpposite.op (dilate K (t + E : ℤ))) (e x)
  refine (Jets.Bdd.mul_right (small ε R E' (top.mono fun i top g x z y => ?_)) (norm_dilate _).le).mono le_rfl
    (by rw [q, sub_add_cancel]; linarith [Int.floor_le (T - E')])
  have : beyond (8 * R) ε z ≤ 1 := prod_le_one fun j _ => by grw [spread_other meets y, zpow_neg, zpow_natCast]; simp [ell_pos.ne']
  grw [← top g (subset_closure x) z y, gauge, this, cross_le_spread, spread_other meets y]; simp

theorem exists_solution (C : Cover (reach δ R)) (z : Thin C.radius Z) (q : e.Pos) (sub : ∀ g ∈ strip B V δ, g 1 ∈ Z) {G : ι → L.Fun}
    (h : ∀ x, G x ∈ polys L.toCuts 1)
    (k : ∀ x, L.only (strip B V δ) (G x) ∈ box L.toCuts (· 1) (unitMat δ • c x) fun j => (2 + (Fintype.card ι - 1) * 3 : ℕ) * η j) (T) :
    ∃ Φ : C.peaks → D'ˣ → L.Fun, (∀ a, Φ a ∈ tubes L (canonical₂ w) V) ∧ ∃ Ψ ∈ tubes L (canonical₂ (w + ![0, peakDeg m • e])) V,
      (∀ ε, Meets R ε → Ψ ε ∈ L.ball R T) ∧
        ∀ x, L.only (strip B V δ) (G x - ∑ a : C.peaks, theta L Z a e (Φ a δ) - Ψ δ) ∈ box L.toCuts (· 0) (c x) η := by
  have M := measurable_strip b.1 v δ
  choose u U near using fun x => exists_offsets p ((h x).imp fun _ h => ⟨h.1, h.2.only M (by simp)⟩) (k x)
  choose t ext using fun j => exists_extension (L := L) (δ := δ) (R := R) (w := w + ![0, peakDeg m • e]) b v s p (by simpa using l) j T
  choose y Y rest using fun j x => C.divide z q ((nef_vec_sub (𝕜 := ⊥) (isFn_entry 0 j) (isFn_other δ j)).isNef.power (isCount_order _)) (U x j) (t j)
  choose Ψ tube' fits' small using fun j => ext j _ _ (rest j)
  have ex (j a) : ∃ Φ ∈ tubes L (canonical₂ w) V, ∀ x, L.only (strip B V δ) (Φ δ - y j x a) ∈ box L.toCuts (· 0) (c x) η := by
    choose τ P le using (Y j · a)
    choose n N using fun x => (P x).tame (R := reach δ R) subset_rfl
    exact ((exists_extension b v s p l j 0).choose_spec (univ.sup n : ℕ) _ fun x => ⟨_, (N x).mono (mod_cast le_sup (mem_univ x)), le x⟩).imp
      fun _ h => ⟨h.1, h.2.1⟩
  choose Φ tube fits using ex
  refine ⟨fun a => ∑ j, Φ j a, fun a => sum_mem fun j _ => tube j a, ∑ j, Ψ j, sum_mem fun j _ => tube' j,
    fun ε h => by rw [Finset.sum_apply]; exact sum_mem fun j _ => small j rfl ε h, fun x => ?_⟩
  have keep (a : C.peaks) {s} (h : L.only (strip B V δ) s ∈ box L.toCuts (· 0) (c x) η) :
      L.only (strip B V δ) (theta L Z a e s) ∈ box L.toCuts (· 0) (c x) η := by
    rw [((isForm_theta z q a).commute_only M).swap_apply]
    refine (iSup_le fun j s ⟨τ, w, l⟩ => Submodule.mem_iSup_of_mem j ⟨_, (isMetric₂ _).1.mul w, ((isForm_theta z q a).le
      (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (gap_le_one ..) _)) l).trans fun _ _ _ => (mul_assoc ..).ge⟩ :
      box L.toCuts (· 0) (c x) η ≤ (box L.toCuts (· 0) (c x) η).comap (theta L Z a e)) h
  refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem (box L.toCuts (· 0) (c x) η) (only_mem_boxIdeal M (near x))
    (sum_mem (t := univ) fun j _ => add_mem (fits' j x) (sum_mem (t := univ) fun a _ => keep a (fits j a x))))
  simp only [map_sub, map_sum, map_add, Fin.sum_univ_two, Pi.add_apply, sum_add_distrib, sum_sub_distrib, only_only M M, Set.inter_self,
    only_only M (measurable_pi_apply 1 z.1), Set.inter_eq_left.2 (show _ ⊆ (fun g : TubeGroup => g 1) ⁻¹' Z from sub)]
  abel

end

end SteinbergForms.Lam.Tube
