import Gln.GaussianModel.Varieties.Fibre.Generic.JetUnits

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Weil Contract Module TensorProduct Finset
open GaussianVarieties.Class (formsIn meet toRing)

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {Y : Variety Qbar} [e' : Embedded Y S] {s u τ : S.ι → ℕ} {a : ℕ}

section
variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {X : Variety A} [e : Embedded X S] [Jets.Base X]

omit [IsDomain A] [IsPrincipalIdealRing A] [Jets.Base X] in
theorem formsIn_map (J : Ideal X.A) [X.Homog J] (g) : formsIn (J.map (e.change e').ring) g = .span Qbar ((e.change e').ring '' {f ∈ J | f ∈ X.deg (e.degree g)}) := by
  refine le_antisymm (fun f m => ?_) (Submodule.span_le.2 (Set.image_subset_iff.2 fun f m => ⟨Ideal.mem_map_of_mem _ m.1, by simpa using (e.change e').map_mem m.2⟩))
  obtain ⟨x, k⟩ := (bijective_scalars Y (X.O.sub J)).2.exists.1 (LinearMap.mem_range.1 ((SetLike.ext_iff.1 (range_pull_incl (e.change e') J) f).2 m.1))
  rw [← Y.O.proj_of_mem m.2, ← k]
  refine x.inductionOn (fun c m => ?_) fun _ _ a b => by simpa only [map_add] using add_mem a b
  rw [Map.scalars_tmul, LinearMap.map_smul_of_tower, map_smul]
  refine Submodule.smul_mem _ c (Mod.induction (P := fun m => Y.O.proj _ ((e.change e').pullStructureSheafIso.hom ((e.change e').toPull _ m.1)) ∈ Submodule.span Qbar _) (X.O.sub J)
    (e.degree.surjective.forall.2 fun h y o => ?_) (fun _ _ a b => by simpa only [← map_add] using! add_mem a b) m)
  have := e.change_degree e' h ▸ (e.change e').map_mem (a := y.1) o
  rw [Map.pullStructureSheafIso_toPull]
  obtain rfl | n := eq_or_ne h g
  exacts [Submodule.subset_span ⟨y.1, ⟨y.2, o⟩, (Y.O.proj_of_mem this).symm⟩, Set.mem_of_eq_of_mem (Y.O.proj_of_ne this (by simpa)) (zero_mem _)]

set_option backward.isDefEq.respectTransparency false in
theorem cut_of (J : (S.ι → ℕ) → Ideal X.A) [∀ u, X.Homog (J u)] (h : ∀ b ≥ a, ∀ ε > 0, ∃ T : Set S.Mark, T.Finite ∧ ∀ᶠ n : ℕ in atTop,
    (J (n • s)).map (e.change e').ring ≤ meet Y T (n • s) ∧ finrank Qbar (formsIn (meet Y T (n • s)) (b • intCastVector₂ (n • s))) ≤
      finrank Qbar (formsIn ((J (n • s)).map (e.change e').ring) (b • intCastVector₂ (n • s))) + ε * S.vol ((n • s) ·)) : (Ord.ideal J).Cut s a := fun b l ε p => by
  obtain ⟨⟨T, f, h⟩, i, bar, tmul⟩ := And.intro (h b l ε p) (exists_barEquiv X Y)
  refine ⟨_, f.image (·, fun _ => .zero), h.mono fun n h => ?_⟩
  generalize n • s = u at h
  let j := LinearEquiv.funUnique Unit Qbar _ ≪≫ₗ i.toLinearEquiv
  have span (J : Ideal X.A) [X.Homog J] : Submodule.span Qbar ((fun (f : Unit → X.A) i => (1 : Qbar) ⊗ₜ[A] f i) '' {f | f () ∈ J ∧ ∀ i, f i ∈ X.deg ((b : ℤ) • e.unit u)}) =
      (formsIn (J.map (e.change e').ring) (b • intCastVector₂ u)).map j.symm.toLinearMap := by
    rw [formsIn_map, Submodule.map_span, Set.image_image, ← (Equiv.funUnique Unit X.A).image_preimage {f ∈ J | _}, Set.image_image, map_nsmul]
    exact congrArg _ (congrArg₂ Set.image (funext fun f => j.eq_symm_apply.2 ((tmul ..).trans (one_smul ..))) (by ext; simp [Unique.forall_iff]; exact fun _ => .rfl))
  have all (x) : x ∈ (X.deg (b • e.unit u)).baseChange Qbar ↔ i x ∈ Y.deg (e'.degree (b • intCastVector₂ u)) := by
    have := formsIn_map (Y := Y) (⊤ : Ideal X.A) (b • intCastVector₂ u)
    rw [Ideal.map_top, formsIn, Submodule.restrictScalars_top, top_inf_eq] at this
    rw [this, Submodule.baseChange_eq_span, ← Submodule.apply_mem_span_image_iff_mem_span (f := i.toLinearMap) i.injective, map_nsmul]; simp [Set.image_image, tmul]; rfl
  have fin {U V : Submodule Qbar (Unit → Qbar ⊗[A] X.A)} (a : U = (formsIn ((J u).map (e.change e').ring) (b • intCastVector₂ u)).map j.symm.toLinearMap)
      (k : V = (formsIn (meet Y T u) (b • intCastVector₂ u)).map j.symm.toLinearMap) : U ≤ V ∧ finrank Qbar V ≤ finrank Qbar U + ε * S.vol (u ·) ^ 1 := by
    rw [a, k, j.symm.finrank_map_eq, j.symm.finrank_map_eq, pow_one]; exact ⟨Submodule.map_mono (inf_le_inf_right _ h.1), h.2⟩
  refine fin (span _) ?_
  have (I : Ideal (S.Poly Qbar)) (x) : x ∈ I.map e.bar ↔ i x ∈ I.map e'.reduce := by
    simp [Ideal.mem_map_iff_of_surjective _ e'.surjective, ← bar,
      Ideal.mem_map_iff_of_surjective e.bar fun x => (e'.surjective (i x)).imp fun _ h => i.injective ((bar _).trans h)]
  refine Submodule.ext fun x => .trans ?_ (Submodule.mem_map_equiv _).symm
  simp only [Ord.marked, iInf_image, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem, Submodule.mem_comap]
  refine and_comm.trans (and_congr (forall₂_congr fun m _ => .trans ?_ (this ..)) ⟨fun h => (all _).1 (h () trivial), fun h _ _ => (all _).2 h⟩)
  change (∀ c : Unit → Qbar, True → (∑ i : Unit, c i • LinearMap.proj (R := Qbar) i) x ∈ _) ↔ _
  exact ⟨fun h => by simpa using! h 1 trivial, fun h c _ => by simpa using! Submodule.smul_of_tower_mem _ (c ()) h⟩

theorem cut_unit : (Ord.unit X).Cut s a := cut_of (Y := S.var Qbar) (fun _ => ⊤) fun b _ ε p => ⟨∅, Set.finite_empty, .of_forall fun n => by
  rw [meet, iInf_emptyset, Ideal.map_top, Blocks.vol]; exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩⟩

end

variable (Y τ) in
def monomial : Y.A := ∏ k, (e'.system k).val 0 ^ τ k

theorem monomial_deg : monomial Y τ ∈ Y.deg (e'.unit τ) := by
  obtain ⟨j, o⟩ := S.axis_surjective fun _ => 0
  exact Set.mem_of_eq_of_mem (by simp [Embedded.axes, Blocks.axes, o, monomial, Embedded.system]) ((e'.axes τ).mem j)

omit e' in
theorem finrank_monomial (e' : Embedded Y S) (I : Ideal Y.A) {g h} (eq : g + intCastVector₂ τ = h) : finrank Qbar (formsIn I g) ≤ finrank Qbar (formsIn (.span {monomial Y τ} * I) h) :=
  (Submodule.equivMapOfInjective (.mulLeft Qbar (monomial Y τ)) (fun _ _ => (mul_cancel_left_mem_nonZeroDivisors (prod_mem fun k _ => pow_mem (coord_regular e' k 0) _)).1)
    _).finrank_eq.trans_le <| Submodule.finrank_mono <| Submodule.map_le_iff_le_comap.2 fun _ m =>
      ⟨Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m.1, Y.mul_mem monomial_deg m.2 (by rw [← eq, map_add, add_comm]; rfl)⟩

def shift (t : S.ι → ℝ) (m : S.Mark) : S.Mark := fun k => ({.X 0}, t k) :: m k
def divisor (t : S.ι → ℝ) (k : S.ι) : S.Mark := Function.update Blocks.Mark.zero k [({.X 0}, t k)]

theorem product_cons {P : Factor} (n : ℕ) (t) (m : P.Mark) (u) : Factor.Mark.product (({.X 0 ^ n}, t) :: m) u = .span {.X 0} ^ (n * ⌈t * u⌉₊) * m.product u := by
  rw [pow_mul, Ideal.span_singleton_pow]
  exact congrArg (Ideal.span · ^ _ * _) (Set.sep_eq_self_iff_mem_true.2 fun _ h => h ▸ ⟨_, MvPolynomial.isHomogeneous_X_pow ..⟩)

section
variable {t : S.ι → ℝ} (eq : ∀ k, ⌈t k * u k⌉₊ = τ k) {f : Y.A}
include eq

theorem mul_mem_shift {m} : f * monomial Y τ ∈ ((shift t m).ideal u).map e'.reduce ↔ f ∈ (m.ideal u).map e'.reduce := by
  rw [← toRing_mem, ← toRing_mem]
  convert Blocks.Mark.mul_mem_shift (u := 1) (m := fun k => (m k).map fun p => (p.1, p.2 * u k)) (E := fun v => if v.2 = 0 then τ v.1 else 0) (f := toRing Y f) using 3
  · refine iSup_congr fun k => congrArg (fun I => Ideal.map _ (saturate (I ⊔ _))) ?_
    rw [shift, ← pow_one (MvPolynomial.X 0), product_cons]; rw [Blocks.Mark.shift, Fintype.prod_eq_single 0 (by simp +contextual), product_cons]
    simp [eq, Factor.Mark.product, Function.comp_def]
  · simp [monomial, Blocks.monomial, Fintype.prod_sigma, Embedded.system]
    exact congrArg _ (prod_congr rfl fun _ _ => by rw [Fintype.prod_eq_single 0 (by simp +contextual)]; simp)
  · simp [Blocks.Mark.ideal, Factor.Mark.ideal, Factor.Mark.product, Function.comp_def]

theorem product_divisor (k) : (divisor t k k).product (u k) = .span {.X 0} ^ τ k := by
  simpa [divisor, eq, Factor.Mark.product] using product_cons (P := S.factor k) 1 (t k) [] (u k)

theorem monomial_mem (k) : monomial Y τ ∈ ((divisor t k).ideal u).map e'.reduce := Ideal.prod_mem _ (mem_univ k) <| (map_mark ..).ge <| Ideal.mem_iSup_of_mem k <|
  Set.mem_of_eq_of_mem (by simp) (Ideal.mem_map_of_mem (x := .X 0 ^ τ k) _ fun _ => ⟨0, Ideal.mem_sup_left (by simp [product_divisor eq, Ideal.span_singleton_pow])⟩)

theorem exists_dvd (d : S.Divides a) (pos : ∀ k, 0 < u k) {g : S.ι → ℤ} (l : ∀ k, a * (τ k + 1 : ℕ) ≤ g k) (m : f ∈ Y.deg (e'.degree (g + intCastVector₂ τ)))
    (h : ∀ k, f ∈ ((divisor t k).ideal u).map e'.reduce) : ∃ y ∈ Y.deg (e'.degree g), y * monomial Y τ = f := by
  obtain ⟨j, o⟩ := S.axis_surjective fun _ => 0
  have ax (τ) : (e'.axes τ).val j = monomial Y τ := by simp [Embedded.axes, Blocks.axes, o, monomial, Embedded.system]
  obtain ⟨y, m, k⟩ := (d.dvd (u := τ + 1) (ν := Pi.single j 1) (f := toRing Y (monomial Y 1 * f)) (fun _ => Nat.succ_pos _) l).1
    ⟨(Class.map_toRing _).le ⟨_, Y.mul_mem (ax 1 ▸ (e'.axes 1).mem j) m ((map_add ..).symm.trans (congrArg e'.degree (by ext; simp; ring))), rfl⟩, fun k => toRing_mem.2 <| by
      refine Submodule.mem_comap (f := LinearMap.mulLeft Y.A (monomial Y 1)) |>.1 <| SetLike.le_def.1 ?_ (h k)
      refine (map_mark ..).trans_le (iSup_le fun i => Ideal.span_le.2 <| Set.image_subset_iff.2 fun p m => ?_)
      refine Submodule.mem_comap.2 <| Ideal.mem_of_dvd _ (mul_dvd_mul_right (dvd_prod_of_mem _ (mem_univ i)) _) <| (map_mark ..).ge <| Ideal.mem_iSup_of_mem i <|
        Set.mem_of_eq_of_mem (by simp) (Ideal.mem_map_of_mem (x := .X 0 * p) _ fun v => (m v).imp fun r m => ?_)
      change _ ∈ (Blocks.Mark.divisor (S.exponents (Pi.single j 1)) k i).product (τ i + 1) ⊔ _
      rw [mul_left_comm]
      refine (Ideal.mul_sup ..).trans_le (sup_le_sup (b := (Blocks.Mark.divisor (S.exponents (Pi.single j 1)) k i).product (τ i + 1)) ?_ Ideal.mul_le_right) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m)
      obtain rfl | n := eq_or_ne i k
      · rw [product_divisor eq, ← pow_succ']
        refine le_trans (product_divisor (t := 1) (u := τ + 1) (τ := τ + 1) (fun _ => by rw [Pi.one_apply, one_mul, Nat.ceil_natCast]) i).ge (le_of_eq ?_)
        have (v : (S.factor i).Var) : S.exponents (Pi.single j 1) ⟨i, v⟩ = if 0 = v then 1 else 0 := (Fintype.sum_eq_single j (by simp +contextual)).trans (by simp [o])
        simp [divisor, Blocks.Mark.divisor, this]
      · simp [divisor, n, Blocks.Mark.zero, Factor.Mark.product, (pos i).ne', Ideal.bot_pow]⟩
  obtain ⟨y, m', rfl⟩ := (Class.map_toRing (X := Y) g).ge m
  refine ⟨y, m', (mul_cancel_left_mem_nonZeroDivisors (r := monomial Y 1) (prod_mem fun k _ => pow_mem (coord_regular e' k 0) _)).1 ((toRing Y).injective (.trans ?_ k))⟩
  rw [mul_left_comm, ← ax, ← ax, ← axes_add, add_comm 1 τ]; simp [Blocks.toric, Pi.single_apply, Embedded.axes]

end

theorem chi_ideal {I : Ideal Y.A} [Y.Homog I] {g} (h : (Y.O.sub I).Good (e'.degree g)) : ClassSpace.chi (ClassSpace.twist (e'.degree g) (.ord R (Y.O.sub I))) = finrank Qbar (formsIn I g) := by
  rw [ClassSpace.twist_ord, ClassSpace.chi_ord .of_finite, Mod.euler_twist, zero_add, h.euler]
  exact congrArg (fun n : ℕ => (n : ℝ)) (LinearEquiv.finrank_eq ⟨⟨⟨fun v => ⟨v.1.1, v.1.2, v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩, fun _ => rfl, fun _ => rfl⟩)

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {X Z : Obj} [X.Moving] [Z.Moving] {c ε : ℝ}
include γ

theorem eventually_chi (I : Ideal X.var.A) [X.var.Homog I] (b : ℕ) (o : 0 < c) (p : 0 < ε) : ∀ᶠ c' : ℝ in 𝓝 c, ∀ᶠ n : ℕ in atTop, ∀ g : X.S.ι → ℕ, (∀ k, g k ≤ b * n) →
    ClassSpace.chi (ClassSpace.twist (X.e.unit g) (ClassSpace.ord R (X.var.O.sub (I ^ ⌈c' * n⌉₊)) - ClassSpace.ord R (X.var.O.sub (I ^ ⌈c * n⌉₊)))) ≤ ε * X.S.volAt n := by
  obtain ⟨q, h⟩ := (Weil.IsPoly.sub (g := fun _ => 1) (fun ℓ => ⟨.C (ℓ 1), by simp⟩) (isPoly_pow R I)).exists_coeff
  obtain ⟨N, h⟩ := h.exists
  have (j) (l : j < N) : ∃ K : ℕ, ∀ n > K, ∀ g : X.S.ι → ℕ, (∀ k, g k ≤ b * n) → |ClassSpace.chi (ClassSpace.twist (X.e.unit g) 1 * (n : ℝ) ^ j • q j) / X.S.volAt n| ≤ K := by
    by_contra! no
    choose n lt g le big using no
    let δ : Germs F R := { γ with n := n ∘ γ.n, pos _ := (lt _).pos, tendsto := tendsto_atTop_mono (fun _ => (lt _).le) γ.tendsto }
    choose a _ t using fun k => (isCompact_Icc (a := (0 : ℝ)) (b := b)).ultrafilter_le_nhds' (γ.filter.map fun i => (g (γ.n i) k / δ.n i : ℝ))
      (Ultrafilter.mem_map.2 (univ_mem' fun i => ⟨by dsimp only; positivity, div_le_of_le_mul₀ (by simp) (by simp) (mod_cast le ..)⟩))
    exact not_tendsto_atTop_of_tendsto_nhds ((δ.limCl_twist (X := X.var) (g := fun i => intCastVector₂ (g (γ.n i))) (a := a) (by simpa using! t)).mul (exists_lim I δ h l).choose_spec).chi.abs
      (tendsto_atTop_mono (fun _ => (big _).le) (tendsto_natCast_atTop_atTop.comp γ.tendsto))
  choose! K k using this
  filter_upwards [lt_mem_nhds o, ((show Continuous fun x : ℝ => ∑ j ∈ range N, |c ^ j - x ^ j| * K j by fun_prop).tendsto' c 0 (by simp)).eventually_lt_const p] with x o' l
  have t {c : ℝ} (o : 0 < c) := (tendsto_nat_ceil_mul_div_atTop o.le).comp tendsto_natCast_atTop_atTop
  have e {c : ℝ} (o : 0 < c) := (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop o)).eventually h
  filter_upwards [e o, e o', (tendsto_finsetSum (range N) fun j _ => (((t o).pow j).sub ((t o').pow j)).abs.mul_const (K j : ℝ)).eventually_le_const l,
    (range N).eventually_all.2 fun j _ => eventually_gt_atTop (K j), eventually_gt_atTop 0] with n a a' l high pos g le
  simp only [Function.comp] at a a' l
  rw [← div_le_iff₀ (by rw [Blocks.volAt, X.vol]; positivity), ← sub_sub_sub_cancel_left _ _ 1, a, a', ← sum_sub_distrib, map_sum, map_sum, sum_div]
  refine (sum_le_sum fun j m => ?_).trans l
  grw [← k j (mem_range.1 m) n (high j m) g le, ← abs_mul, ← le_abs_self, ← ClassSpace.twist_eq_mul]
  simp [div_pow]; field_simp; rfl

set_option maxHeartbeats 800000 in
open CategoryTheory MonoidalCategory CartesianMonoidalCategory in
theorem eventually_marks (f : X ⟶ Z) (i : ℕ) : letI W := X ⊗ Z; letI I := (CartesianMonoidalCategory.lift (𝟙 X) f).map.imageIdeal
    ∀ᶠ b : ℕ in atTop, ∀ s : W.S.ι → ℕ, (∀ k, 0 < s k) → ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ t : W.S.ι → ℝ, (∀ k, t k ≤ i) → ∀ ε > 0, ∃ T : Set W.S.Mark, T.Finite ∧ ∀ᶠ n : ℕ in atTop,
      .span {monomial W.var (⌈t · * n⌉₊)} * I ^ ⌈c * n⌉₊ ≤ meet W.var T (n • s) ∧ ∀ g, g + (⌈t · * n⌉₊) = b • n • s →
        finrank Qbar (formsIn (meet W.var T (n • s)) (b • intCastVector₂ (n • s))) ≤ ClassSpace.chi (ClassSpace.twist (W.e.unit g) (.ord R (W.var.O.sub (I ^ ⌈c * n⌉₊)))) + ε * W.S.volAt n := by
  let j := CartesianMonoidalCategory.lift (𝟙 X) f
  obtain ⟨⟨C, good⟩, a, d⟩ := And.intro (exists_good j.map.imageIdeal 1) (X ⊗ Z).S.eventually_divides.exists
  filter_upwards [eventually_ge_atTop (C + a * (i + 1) + i)] with b big s pos c m t le ε p
  obtain ⟨x, T, one, fin, h⟩ : ∃ (x : ℝ) (T : Set (X ⊗ Z).S.Mark), x ≤ 1 ∧ T.Finite ∧ ∀ᶠ n : ℕ in atTop, (∀ m ∈ T, j.map.imageIdeal ^ ⌈c * n⌉₊ ≤ (m.ideal fun _ => n).map (X ⊗ Z).e.reduce) ∧
      ∀ g : _ → ℕ, (∀ k, g k ≤ b * univ.sup s * n) → ClassSpace.chi (ClassSpace.twist ((X ⊗ Z).e.unit g)
        (ClassSpace.ord R ((X ⊗ Z).var.O.sub (j.map.imageIdeal ^ ⌈x * n⌉₊)) - ClassSpace.ord R ((X ⊗ Z).var.O.sub (j.map.imageIdeal ^ ⌈c * n⌉₊)))) ≤ ε * (X ⊗ Z).S.volAt n ∧
        ∀ y ∈ (X ⊗ Z).var.deg ((X ⊗ Z).e.unit g), (∀ m ∈ T, y ∈ (m.ideal fun _ => n).map (X ⊗ Z).e.reduce) → ∀ z ∈ (X ⊗ Z).var.irr, ∃ r : ℕ, z ^ r * y ∈ j.map.imageIdeal ^ ⌈x * n⌉₊ := by
    obtain rfl | o := m.1.eq_or_lt
    · exact ⟨0, ∅, zero_le_one, Set.finite_empty, .of_forall fun n => by simp [Blocks.volAt, Blocks.vol, -Blocks.cast_units]; intros; positivity⟩
    obtain ⟨x, l, h, o⟩ := ((eventually_chi γ j.map.imageIdeal (b * univ.sup s) o p).and (lt_mem_nhds o)).exists_lt
    obtain ⟨y, u, v⟩ := exists_between l
    obtain ⟨P, sum, cut⟩ := Jets.exists_points f.map (b * univ.sup s : ℕ) o u
    refine ⟨x, (fun q => Jets.coordsMark (q.1.map ((Map.id _).pair f.map)) q.2) '' SetLike.coe P, l.le.trans m.2, P.finite_toSet.image _, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0, P.eventually_all.2 fun q m => eventually_le_mark f ⟨q.1, q.2, (sum q m).1, (sum q m).2.trans_lt v, rfl⟩] with n h o k
    exact ⟨Set.forall_mem_image.2 k, fun g l => ⟨h g l, fun y m k => cut n o (intCastVector₂ g) (fun k => mod_cast l k) y m fun q m => Set.forall_mem_image.1 k m⟩⟩
  let mark (m : (X ⊗ Z).S.Mark) := shift (fun k => t k / s k) fun k => (m k).map fun p => (p.1, p.2 / s k)
  refine ⟨mark '' T ∪ .range (divisor fun k => t k / s k), (fin.image _).union (Set.finite_range _), (h.and (eventually_gt_atTop 0)).mono fun n ⟨⟨sub, h⟩, o⟩ => ?_⟩
  have div (r : ℝ) (k) : r / s k * ((n • s) k : ℕ) = r * n := by have := pos k; simp; field_simp
  have eq (k) := congrArg Nat.ceil (div (t k) k)
  have iff (m y) : y * monomial _ (⌈t · * n⌉₊) ∈ ((mark m).ideal (n • s)).map (X ⊗ Z).e.reduce ↔ y ∈ (m.ideal fun _ => n).map (X ⊗ Z).e.reduce := (mul_mem_shift eq).trans <| by
    simp only [Blocks.Mark.ideal, Factor.Mark.ideal, Factor.Mark.product, List.map_map, Function.comp_def, div]
  refine ⟨le_iInf₂ ?_, fun g k => ?_⟩
  · rintro _ (⟨m, k, rfl⟩ | ⟨k, rfl⟩) <;> refine Ideal.span_singleton_mul_le_iff.2 fun y o => ?_
    exacts [mul_comm y _ ▸ (iff ..).2 (sub m k o), Ideal.mul_mem_right _ _ (monomial_mem eq k)]
  have B (j) : g j ≤ b * univ.sup s * n ∧ C * n ≤ g j ∧ a * (⌈t j * n⌉₊ + 1) ≤ g j := by
    have k : g j + ⌈t j * n⌉₊ = b * (n * s j) := congrFun k j
    have l : ⌈t j * n⌉₊ ≤ i * n := Nat.ceil_le.2 (by grw [le]; simp)
    have := Nat.mul_le_mul big (Nat.le_mul_of_pos_right n (pos j))
    refine ⟨by grw [← le_sup (mem_univ j)]; nlinarith, by nlinarith [Nat.zero_le (a * (i + 1) * n)], by nlinarith [Nat.mul_le_mul_left a (add_le_add l o), Nat.zero_le (C * n)]⟩
  have G {x} (l : x ≤ 1) := good x l n o (intCastVector₂ g) fun j => Nat.cast_le.2 (B j).2.1
  obtain ⟨chi, sat⟩ := h g (B · |>.1)
  rw [map_sub, map_sub, sub_le_iff_le_add', Embedded.unit, chi_ideal (G one)] at chi
  refine le_trans (Nat.cast_le.2 ((Submodule.finrank_mono fun y m => ?_).trans (Submodule.finrank_map_le (.mulRight Qbar (monomial _ (⌈t · * n⌉₊))) _))) chi
  have mem (w) (o) := Ideal.mem_iInf.1 (Ideal.mem_iInf.1 m.1 w) o
  obtain ⟨y, o, rfl⟩ := exists_dvd eq d (fun k => mul_pos o (pos k)) (g := intCastVector₂ g) (fun j => mod_cast (B j).2.2)
    ((X ⊗ Z).var.O.mem_of_eq m.2 (congrArg _ (funext fun j => by simpa [intCastVector₂] using congr(($k.symm j : ℤ))))) fun k => mem _ (.inr ⟨k, rfl⟩)
  exact ⟨y, ⟨mem_of_good _ (G one) ((Variety.Mod.good_congr ((X ⊗ Z).var.O.incl _) ⟨Subtype.val_injective, fun a => ⟨⟨a, by simp⟩, rfl⟩⟩).1 (G zero_le_one)) o
    (sat y o fun m k => (iff ..).1 (mem _ (.inl ⟨m, k, rfl⟩))), o⟩, rfl⟩

end GaussianVarieties.Fibre.Generic
