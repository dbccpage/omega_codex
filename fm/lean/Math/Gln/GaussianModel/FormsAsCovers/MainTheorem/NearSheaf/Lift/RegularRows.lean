import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.SectionAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.KoszulRegularityIndependence
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Koszul

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology FunctionOperatorPair Tests.Sec Finset

section
variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {L : Val E → ℝ}

omit [Algebra ℚ K] in
theorem central_of_fixed {x : K} (h : ∀ g : 𝔖, g • x = x) : x ∈ Subring.center K := Subring.mem_center_iff.2 fun _ => (Apart.commute (.of_fixed h)).symm

omit [Algebra ℚ K] in
theorem map_central {F : Type} [OpField F] (f : K →ₒ F) {x} (h : x ∈ Subring.center K) : f x ∈ Subring.center F :=
  central_of_fixed fun g => by rw [← map_smul, FormsAsCovers.Near.Lift.fixed_of_central h]

theorem exists_const_params (l : IsPolytope L) : ∃ (s : Finset E) (t : _ → E → Subring.center (UltraPower K late)) (x : _), IsParams X L x ∧ s.Nonempty ∧
    (∀ φ ∈ s, ∀ G : Val E, G φ ≤ L G) ∧ ∀ i, (x i).1 = ∑ φ ∈ s, emb _ X.Lim (t i φ).1 * X.unit φ := by
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 l
  have : Countable E := have := X.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {Q : Val E → ℝ // IsPolytope Q} := Function.Surjective.countable
    (f := fun s : {s : Finset E // s.Nonempty} => ⟨_, s.1, s.2, rfl⟩) fun ⟨_, s, h, e⟩ => ⟨⟨s, h⟩, Subtype.ext e.symm⟩
  let : LinearOrder s := .lift' _ s.equivFin.injective
  let f : (ℕ → ℚ) →+* UltraPower K late := (UltraPower.mk late).comp ((algebraMap ℚ K).compLeft ℕ)
  have c q : f q ∈ Subring.center _ := Subring.mem_center_iff.2 <| (UltraPower.mk_surjective late).forall.2 fun s =>
    Commute.map (funext fun n => (Algebra.commutes (q n) (s n)).symm) (UltraPower.mk late)
  let alg : Algebra (ℕ → ℚ) (Cen X) := (((emb _ X.Lim).toRingHom.comp f).codRestrict (Cen X) fun q => map_central _ (c q)).toAlgebra
  have mem {f} (m : f ∈ Submodule.span (ℕ → ℚ) (cenUnit X '' s)) : f.1 ∈ X.𝒜 L := Submodule.span_induction (p := fun f _ => f.1 ∈ X.𝒜 L)
    (by rintro _ ⟨φ, m, rfl⟩; exact X.unit_mem (le φ m)) (X.𝒜 L).zero_mem (fun _ _ _ _ => (X.𝒜 L).add_mem)
    (fun _ _ _ h => zero_add L ▸ X.mul_mem (X.const_mem _) h) m
  let g := (algebraMap (ℕ → ℚ) (Cen X)).rangeRestrict
  have same {f} (m : f ∈ Submodule.span (algebraMap (ℕ → ℚ) (Cen X)).range (cenUnit X '' s)) : f ∈ Submodule.span (ℕ → ℚ) (cenUnit X '' s) :=
    Submodule.span_induction (fun _ m => Submodule.subset_span m) (zero_mem _) (fun _ _ _ _ => add_mem) (by rintro ⟨_, q, rfl⟩ _ - h; exact Submodule.smul_mem _ q h) m
  choose q _ _ t using fun x : ℝ => x.exists_seq_rat_strictMono_tendsto
  have many : Pairwise fun x y => IsUnit (g (q x) - g (q y)) := fun x y n => .of_mul_eq_one (g (q x - q y)⁻¹) <| by
    rw [← map_sub, ← map_mul, ← map_one g]
    refine Subtype.ext (Subtype.ext (congrArg (emb (UltraPower K late) X.Lim) (UltraPower.mk_congr late ?_)))
    filter_upwards [Nat.hyperfilter_le_atTop (((t x).sub (t y)).eventually_ne (sub_ne_zero.2 n))] with i (h : _ ≠ _)
    exact congrArg (algebraMap ℚ K) (mul_inv_cancel₀ (show q x i - q y i ≠ 0 from mod_cast h))
  obtain ⟨x, m, ex⟩ := exists_parameters (u := fun φ : s => cenUnit X φ) (V := .span _ (cenUnit X '' s)) (N := fun (Q : {Q // IsPolytope Q}) a => X.Γ (Q.1 + a • L))
    many Rk (fun _ _ => le_of_Rk X) (fun _ _ => X.fg_Γ _) (fun _ _ => Rk_ne_top (X.fg_Γ _) _) (fun Q f m a v h => X.Γ_mono (le_of_eq (by module)) (mem (same m) _ v h))
    (fun φ => Submodule.subset_span ⟨_, φ.2, rfl⟩) (fun Q a _ c m z => by
      have e (T : Finset s) : 0 + (Q.1 + a • L) + ∑ _ ∈ T, L = Q.1 + (a + #T) • L := by rw [sum_const]; module
      obtain ⟨b, k, rfl⟩ := (exactFrom X).koszul (cenUnit X) (fun φ P _ v m => X.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := fun φ : s => φ.1) (fun _ => l)
        (fun φ => le φ φ.2) (fun G => let ⟨φ, m, k⟩ := ge G; ⟨⟨φ, m⟩, k.ge⟩) (Q.2.add (l.nsmul a)) (c := c) (fun T => e T ▸ m T) (funext z)
      exact ⟨b, fun T => X.Γ_mono (e T).le (k T), by simp⟩) fun Q => fwdDiff_vol X Q.2 l
  choose a e using fun i => (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (same (m i))
  exact ⟨s, fun i φ => ⟨_, c (a i φ)⟩, x, ⟨fun i => mem (same (m i)), fun q => ex ⟨_, q⟩⟩, (ge 0).imp fun _ => And.left, le,
    fun i => by rw [← e i]; exact AddSubmonoidClass.coe_finsetSum ..⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D : P → ℝ}

theorem exists_isChart_same_coordinates {n Q y} (q : IsPolytope Q) (h : IsParams (Y.variety n) Q y) :
    ∃ x, Y.all.IsChart (Q ∘ X.val n) x ∧ ∀ i, Y.fn (x i) = Y.fn fun _ => (y i).1 := by
  have this m : ∃ R x, IsPolytope R ∧ IsParams (Y.variety m) R x ∧ (n ≤ m → R ∘ X.val m = Q ∘ X.val n ∧ ∀ i, (x i).1 = (y i).1) := by
    by_cases l : n ≤ m; swap
    · obtain ⟨-, -, x, p, -⟩ := exists_const_params (Y.variety m) .zero; exact ⟨_, x, .zero, p, (absurd · l)⟩
    obtain ⟨f, maps, e⟩ := X.mono l
    replace maps := Chart.Maps.map (c := .id ..) maps Y.change
    have one (s : UltraPower Y.F late) : UltraPower.map late (.id _) s = s := by simp
    let g : (Y.variety n).Hom (Y.variety m).toPads f := ⟨.id Y.F, fun _ => rfl, maps.x, fun {_ s} m => (congrArg (· ∈ _) (one s)).mpr (maps.mem m)⟩
    exact ⟨_, (pullCen g <| y ·), q.comp f, ⟨fun i => g.mem (h.mem i), h.pull g q⟩, fun _ => ⟨funext fun p => congrArg Q (e p), fun _ => one _⟩⟩
  choose R x r p e using this
  have ge : ∀ᶠ m in late, n ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  exact ⟨_, ⟨R, x, Model.Near.of_eq r (ge.mono (e · · |>.1)), p, rfl⟩, fun i => UltraPower.mk_congr late (ge.mono (e · · |>.2 i))⟩

theorem exists_near_sum {Q} (q : X.Near D Q) {x : ℕ → Fin (d + 1) → Subring.center Y.Ring} (h : ∀ n, Y.all.IsChart (Q n ∘ X.val n) (x n)) {a} (m : a ∈ Y.all.sec ((d + 1) • D)) :
    ∃ b : _ → ℕ → Y.Ring, (∀ i, Tendsto (Y.fn <| b i ·) late (Y.nearby (d • D))) ∧ Tendsto (fun n => ‖Y.fn (∑ i, (x n i).1 * b i n - a)‖) late (𝓝 0) := by
  have near (k : ℕ) : X.Near (k • D) (k • Q) := Tests.Tower.near_nsmul (T := Y.tower) q k
  let p (n) (ε : ℝ) := ∃ (τ : Y.Ringˣ) (b : _ → Y.Ring), τ.1 ∈ Y.all.sec (ε • X.first) ∧ (∀ i, b i ∈ Y.all.sec (ε • X.first + d • Q n ∘ X.val n)) ∧
    ‖Y.fn (∑ i, (x n i).1 * b i - a * τ)‖ ≤ 2 * ε
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun n j => p n (1 / (j + 1)))
    (fun n => ⟨1, 0, Y.all.one (by simpa using X.first_nonneg), fun _ => zero_mem _, (Laurent.rank_le_one _).trans (by simp)⟩) fun j => by
      have pos : (0 : ℝ) < 1 / (j + 1) := by positivity
      generalize (1 / (j + 1) : ℝ) = ε at pos
      have big := X.isBig_first.smul pos
      obtain ⟨δ, z, k⟩ := Y.eventually_fraction' (near (d + 1)).convex big.convex big.pos pos
      filter_upwards [(near (d + 1)).lim δ z] with n close
      obtain ⟨τ, mτ, s, ms, large, e⟩ := Y.nearby_sec (l := pure ()) (s := fun _ => a) m k _ (X.isConvex ((near (d + 1)).polytope n)) close
      obtain ⟨b, mb, rfl⟩ := exists_sum_chart (h n) big.convex (Y.sec_le (add_comm ..).le ms)
      obtain ⟨c, l, u⟩ := Free.exists_unit τ
      refine ⟨u.unit, b, add_mem mτ (Y.sec_le big.nonneg (Y.const_mem_sec c)), mb, ?_⟩
      grw [u.unit_spec, mul_add, ← sub_sub, map_sub, norm_sub_le, map_sub, norm_sub_rev, map_mul, map_mul, rank_mul_le_right, Y.fn_const, OpHom.rank_map]
      linarith
  choose τ b mτ mb e using h
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  have weak (k : ℕ) {s : ℕ → Y.Ring} (m : ∀ n, s n ∈ Y.all.sec ((1 / (J n + 1) : ℝ) • X.first + k • Q n ∘ X.val n)) :
      Tendsto (Y.fn <| s ·) late (Y.nearby (k • D)) := Y.nearby_of_weak (near k).convex fun δ z => by
    obtain ⟨M, pos, le⟩ := X.exists_le_weak X.isConvex_first
    filter_upwards [(near k).lim _ (half_pos z), (lim.mul_const M).eventually_le_const (u := δ / 2) (by simpa)] with n close (small : _ / _ * _ ≤ _)
    refine ⟨_, Divisors.add_mem (Divisors.smul_mem (by positivity) X.isConvex_first) (X.isConvex ((near k).polytope n)), fun p => ?_, m n⟩
    have w := X.weak_pos p
    have : 1 / (J n + 1) * X.first p ≤ δ / 2 * X.weak p := by grw [le_of_abs_le (le p), ← mul_assoc, small]
    change _ * _ + (k • Q) n (X.val n p) ≤ _
    linarith [le_of_abs_le (close p)]
  have inv := Y.nearby_inv (b := fun n => Y.fn ↑(τ n)⁻¹) (zero_smul ℕ D ▸ weak 0 (s := (τ ·)) fun n => by simpa using mτ n) (by simp [← map_mul])
  refine ⟨fun i n => b n i * ↑(τ n)⁻¹, fun i => ?_, squeeze_zero (fun _ => norm_nonneg _) (fun n => le_trans ?_ (e n)) (by simpa only [mul_zero] using! lim.const_mul 2)⟩
  · simpa only [map_mul, add_zero] using! Y.nearby_mul (near d).convex (Model.Near.zero (X := X)).convex (weak d (mb · i)) inv
  · rw [← rank_mul_unit ((τ n).isUnit.map Y.fn), ← map_mul]; simp only [sub_mul, sum_mul, mul_assoc, Units.inv_mul, mul_one, le_rfl]

namespace Extension
open Room
variable {𝕊 : Room Y} (Z : Extension 𝕊)

theorem exists_fixed_chart {n Q} (q : IsPolytope Q) : ∃ x A, Y.all.IsChart (Q ∘ X.val n) x ∧ Tendsto (fun _ : ℕ => A) late ((Y.variety n).sections Q) ∧
    ∀ i, ∃ w ∈ Z.setting.span A, fst w ∈ Subring.center _ ∧ UltraPower.diag late (fst w) ∈ (Z.model.variety n).𝒜 Q ∧ snd w = 𝕊.σ (x i) := by
  obtain ⟨s, t, y, p, ne, le, eq⟩ := exists_const_params (Y.variety n) q
  obtain ⟨x, c, e⟩ := exists_isChart_same_coordinates q p
  refine ⟨x, (Y.variety n).x '' s, c, ?_, fun i => ⟨∑ φ ∈ s, Z.setting.old ((Y.variety n).x φ) * FunctionOperatorPair.const (𝕊.j (t i φ)),
    sum_mem fun φ m => Submodule.smul_mem _ (MulOpposite.op _) (Submodule.subset_span ⟨_, ⟨φ, m, rfl⟩, rfl⟩), ?_, ?_, ?_⟩⟩
  · have one {φ} (l : ∀ G : Val _, G φ ≤ Q G) : Tendsto (fun _ : ℕ => {(Y.variety n).x φ}) late ((Y.variety n).sections Q) :=
      tendsto_const_pure.mono_right fun _ => (Y.variety n).x_mem_sections l
    clear eq
    induction ne using Nonempty.cons_induction with
    | singleton φ => rw [coe_singleton, Set.image_singleton]; exact one (le φ (by simp))
    | cons φ s _ _ ih =>
      rw [coe_cons, Set.image_insert_eq]
      exact (Y.variety n).tendsto_union.comp ((one (le φ (by simp))).prodMk (ih fun ψ m => le ψ (mem_cons_of_mem m)))
  · rw [map_sum]
    exact sum_mem fun φ _ => mul_mem (map_central Z.change.hom (central_of_fixed ((Y.variety n).smul_x · φ))) (map_central _ (map_central 𝕊.j (t i φ).2))
  · simp only [map_sum, map_mul]
    exact sum_mem fun φ m => add_zero Q ▸ (Z.model.variety n).mul_mem ((Z.model.variety n).unit_mem (le φ m))
      ((congrArg (· ∈ _) (emb_mk fun _ => 𝕊.j (t i φ))).mp ((Z.model.variety n).const_mem _))
  · rw [← 𝕊.act_fn, e, 𝕊.act_fn, eq, map_sum]
    refine (sum_congr rfl fun φ _ => ?_).trans (map_sum (𝕊.σ.comp (Pi.constRingHom ℕ _)) ..).symm
    exact (congrArg₂ (· * ·) (𝕊.act_fn _) (𝕊.thick.const _).symm).trans ((map_mul 𝕊.σ ..).symm.trans
      (congrArg 𝕊.σ (funext fun _ => (Y.variety n).commute_unit φ _)))

variable (N : 𝕊.Source H)

theorem isExact_up_frame_axes : IsExact (up N) (fun i => twice _ (𝕊.σ ((frame Y H).val ((Y.all.axes H).x i)))) (frame Y H).h := fun g =>
  FormsAsCovers.Near.Lift.Semi.acyclic (f := along (twice 𝕊.L)) (𝔸 := Y.all.axes H) (v := 𝕊.σ.comp (frame Y H).val) (σ := (twice 𝕊.L).toRingHom)
    (V := fun k => N.sec (g + k • (frame Y H).h)) (fun _ _ => funext fun _ => map_mul (twice 𝕊.L) ..)
    (FormsAsCovers.Near.Lift.folds _ ev fun a i => (Apart.commute ⟨_, (𝕊.ambient H).scalar i, 𝕊.lies_off a⟩).symm) (fun _ => N.fg _) (fun _ => sees N _)
    (fun _ _ _ => N.smul_mem _ (𝕊.lies_off _)) (N.step g) (N.exact g)

variable (𝕊) in
def termwise : (ℕ → Y.Ring) →+* UltraPower (UltraPower 𝕊.L late) late := mk₂.comp (RingHom.pi fun q => 𝕊.σ.comp (Pi.evalRingHom _ q.1))

variable (big : X.IsBig H)
include big

theorem isExact_up_termwise {Q} (q : X.Near H Q) {y : ℕ → Fin (d + 1) → Subring.center Y.Ring} (hy : ∀ n, Y.all.IsChart (Q n ∘ X.val n) (y n)) :
    IsExact (up N) (fun i => termwise 𝕊 (y · i)) (frame Y H).h := by
  obtain ⟨u, chart, val⟩ := exists_chart_eq Y H
  have shifts {D} (c : IsConvex D) {a : ℕ → Y.Ring} (t : Tendsto (Y.fn <| a ·) late (Y.nearby D)) : Shifts (up N) D (termwise 𝕊 a) := fun _ _ l _ m => by
    simpa only [Function.comp, act_fn] using! nearby_smul_mem N big c l (t.comp tendsto_fst_pairFilter) m
  let scalar (a : ℕ → Subring.center Y.Ring) : Subring.center (ℕ → Y.Ring) :=
    ⟨(a ·), Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (a n).2 (s n)⟩
  have old := isExact_up_frame_axes N
  rw [funext fun i => show twice _ (𝕊.σ ((frame Y H).val ((Y.all.axes H).x i))) = termwise 𝕊 (fun _ => u i) from congrArg (twice _ <| 𝕊.σ ·) (val i)] at old
  refine IsExact.change (h := (frame Y H).h) (termwise 𝕊) (x := fun i => scalar (y · i)) (y := fun j => scalar fun _ => u j) old
    (fun i => shifts H.2 (Y.nearby_of_weak H.2 fun δ p => (q.lim δ p).mono fun n l =>
      ⟨_, X.isConvex (q.polytope n), fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p)), Y.mem_of_isChart (hy n) i⟩))
    (fun j => shifts H.2 (Y.nearby_sec (.of_forall fun _ => Y.mem_of_isChart chart j))) fun j => ?_
  obtain ⟨b, near, e⟩ := exists_near_sum q hy (SetLike.pow_mem_graded (A := Y.all.part H) (i := (convex P).polar H) (d + 1) (Y.mem_of_isChart chart j))
  refine ⟨d + 1, b, fun i => ?_, mk₂_eq_iff.2 ((e.comp tendsto_fst_pairFilter).congr fun k => ?_)⟩
  · rw [succ_nsmul, add_sub_cancel_right]; exact shifts (nsmul_mem H.2 d) (near i)
  · rw [Function.comp, ← norm_hom 𝕊.act, act_fn, map_sub]; simp [scalar]

theorem isExact {h : Nef H} {x} (c : Z.model.all.IsChart h x) : IsExact (up N) (fun i => Z.hom ⟨_, mem_ring (Z.model.mem_of_isChart c i)⟩) h := by
  obtain ⟨Q, q⟩ := X.exists_near H.2
  choose y A hy t w span cen mem eq using fun n => Z.exists_fixed_chart (q.polytope n)
  obtain ⟨v, val⟩ : ∃ v : _ → Subring.center Z.model.Ring, ∀ i, (v i).1 = fun n => UltraPower.diag late (fst (w n i)) :=
    ⟨fun i => Tests.Tower.scalar (T := Z.model.tower) fun n => ⟨_, map_central (UltraPower.diag _) (cen n i)⟩, fun _ => rfl⟩
  have m i : (v i).1 ∈ Z.model.all.sec H := val i ▸ (Tests.Tower.mem_sec (T := Z.model.tower) q).2 (.of_mem (mem · i))
  have e i : Z.hom ⟨_, mem_ring (m i)⟩ = termwise 𝕊 (y · i) :=
    (IsSlow.hom_eq (z := fun k => w k.1 i) (fun n => ⟨_, t n, fun _ => span n i⟩) q.polytope (congrArg Z.model.fn (val i))).trans
      (congrArg mk₂ (funext fun k => eq k.1 i))
  exact IsExact.chart (V := up N) (u := (frame Y H).h) mem_ring Z.hom (fun s m _ _ l _ => smul_mem_up big N s m l) m
    ((congrArg (IsExact (up N) · (frame Y H).h) (funext e)).mpr (isExact_up_termwise N big q hy)) c h.1.2

end Extension
end FormsAsCovers.Summit.Near
