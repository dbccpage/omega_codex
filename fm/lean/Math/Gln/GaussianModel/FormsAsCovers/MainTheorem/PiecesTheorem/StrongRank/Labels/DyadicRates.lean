import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LargeTwists

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram RamanujanBound.Axes Filter Topology Transport
open Products.Rough (HasLengths ex ex_mono ex_map_le)
open Products.Rough.Remote (Agrees)
open Products (GradedSubmodules)
open Summit.Model.Over (mul mul_mul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c u v : Deg H} {M : Y.Mod H} {δ ε : ℝ}

theorem spans_powers (reg : Model.Over.IsRegular M) {x : Fin 2 → _} {e : Deg H} (div : Products.Lat.Divides Y x u e) (cv : Cvx u.1) (n : ℕ) : ∀ (k : Fin 2 → ℕ) (c : Deg H), k 0 + k 1 = n →
    Cvx (c - (n + 2) • u).1 → ⨆ t, (mul M (c - (k t + 1) • u) c (x t ^ (k t + 1))).hom.range = ⊤ := by
  have sec (t) (k : ℕ) {a b : Deg H} (e : b - a = k • u := by module) : (x t).1 ^ k ∈ Y.all.sec ↑(b - a) := by
    rw [e]; clear e
    induction k with
    | zero => rw [pow_zero, zero_smul]; exact Y.all.one le_rfl
    | succ k ih => rw [pow_succ, succ_nsmul]; exact Y.all.mul ih (div.mem t)
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro k c sum start
  refine top_unique ((div.spans (a := c - u) (b := c) reg (by
    rw [show c - u - 1 • u = c - (n + 2) • u + n • u by module]; exact start.add ((convex P).Convex.nsmul_mem cv n)) cv (sub_add_cancel ..)).ge.trans (iSup_le fun t => ?_))
  rw [show M.act (c - u) c (Y.all.of u (x t)) = mul M (c - u) c (x t) by rw [Model.Over.mul, sub_sub_cancel]]
  obtain zero | pos := (k t).eq_zero_or_pos
  · exact le_iSup_of_le t (by rw [zero, zero_add, one_smul, pow_one])
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (by fin_cases t <;> simp at pos <;> omega)
  rw [← Submodule.map_top, ← ih n n.lt_succ_self (Function.update k t j) (c - u) (by fin_cases t <;> simp at e ⊢ <;> omega)
    (by rwa [show c - u - (n + 2) • u = c - (n + 1 + 2) • u by module]), Submodule.map_iSup, ← pow_one (x t).1]
  refine iSup_mono fun s => ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  erw [mul_mul (sec s _ (sub_sub_cancel ..)) (sec t 1 (a := c - u) (b := c))]
  obtain rfl | ne := eq_or_ne s t
  · exact ⟨_, (mul_mul (sec s 0 (by rw [Function.update_self, e]; module)) (sec s _) w).trans (congrArg (mul M _ c · w) (by rw [← pow_add, ← pow_add, Function.update_self, e, add_comm 1]))⟩
  exact ⟨_, (mul_mul (sec t 1 (by rw [Function.update_of_ne ne]; module)) (sec s _) w).trans
    (congrArg (mul M _ c · w) (by rw [Function.update_of_ne ne, pow_one, Subring.mem_center_iff.1 (x t).2]))⟩

theorem isPencil_leg (h : Fibres.Finer.FibreRefinement.IsLeg X u.1) : IsPencil (Y.all.axes H) u := by
  obtain ⟨x, _, div⟩ := h.divides Y
  let f (j) : Axes.Form (Y.all.deg H) := ⟨u, Y.all.of u (x j), Tests.Filtration.of_mem .., fun s => (Subring.mem_center_iff.1 (Y.all.cen u (x j)).2 s).symm⟩
  exact ⟨f 0, f 1, rfl, rfl, fun i => (div.noZero i).imp fun _ m => Ideal.span_mono (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩)) m⟩

variable [HasLengths M] {Q : Y.Cx H} {p : M ⟶ Frame.rowsOf Q} {Z : GradedSubmodules M}

theorem rated_ex_top_subs (reg : Model.Over.IsRegular M) (x : Fibres.Finer.FibreRefinement.IsLeg X u.1) (y : Fibres.Finer.FibreRefinement.IsLeg X v.1) (start : Cvx a.1) (Z : GradedSubmodules M) :
    IsAsymptoticToArea a u v (ex ⊤ <| Z.1 ·) := by
  have le (a b s) : ex (mul M a b s).hom.range (Z.1 b) ≤ ex ⊤ (Z.1 a) :=
    (ex_mono (Submodule.map_top _).ge (Submodule.map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem Z m ..)).trans (ex_map_le (mul M a b s).hom ⊤ (Z.1 a))
  have sup {c} (A B C : Submodule Y.Cᵐᵒᵖ (M.obj c)) : ex (A ⊔ B) C ≤ ex A C + ex B C := ENNReal.toReal_le_add (Prime.Yoneda.Rk_sup_le A B C) (Rk.ne_top A C) (Rk.ne_top B C)
  have key {u a : Deg H} (x : Fibres.Finer.FibreRefinement.IsLeg X u.1) (cv : Cvx a.1) : ∀ i > 0, ∀ j > 0, ex ⊤ (Z.1 (a + (i + j : ℕ) • u)) ≤ ex ⊤ (Z.1 (a + i • u)) + ex ⊤ (Z.1 (a + j • u)) := by
    obtain ⟨_, _, div⟩ := x.divides Y
    rintro (_ | i) _ (_ | j) _; any_goals omega
    generalize e : a + (i + 1 + (j + 1)) • u = c
    have := spans_powers reg div x.isConvex (j + i) ![j, i] c rfl (by rwa [show c - (j + i + 2) • u = a by rw [← e]; module])
    rw [show a + (i + 1) • u = c - (j + 1) • u by rw [← e]; module, show a + (j + 1) • u = c - (i + 1) • u by rw [← e]; module]
    exact (ex_mono (this.ge.trans (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) le_rfl).trans ((sup ..).trans (add_le_add (le ..) (le ..)))
  exact (Prime.Yoneda.exists_rate (c := fun i j => ex ⊤ (Z.1 (a + i • u + j • v))) (fun _ _ => Products.Rough.ex_nonneg ..)
    (fun n _ i p j q => by rw [add_right_comm a, add_right_comm a (i • u), add_right_comm a (j • u)]; exact key x (a := a + n • v) (start.add (y.nsmul n).isConvex) i p j q)
    fun n _ => key y (a := a + n • u) (start.add (x.nsmul n).isConvex)).imp fun _ => And.left

theorem agrees_mono {U} (h : Agrees p a U δ) (le : δ ≤ ε) : Agrees p a U ε := ⟨h.1.trans le, h.2.trans le, h.3.trans le⟩

theorem agrees_unit {n φ} (h : Agrees p a (Z.1 a) δ) (e : (X.val n · φ) = (b - a).1) : Agrees p b (Z.1 b) δ := by
  have x : (Products.Lat.unit Y φ).1 ∈ Y.all.sec ↑(b - a) := Products.Lat.unit_mem Y e.le
  have y : (Products.Lat.unit Y (-φ)).1 ∈ Y.all.sec ↑(a - b) := Products.Lat.unit_mem Y fun p => by rw [map_neg, congrFun e p]; simp
  have one {a b : Deg H} {φ ψ : X.E n} (x : (Products.Lat.unit Y φ).1 ∈ Y.all.sec ↑(b - a)) (y : (Products.Lat.unit Y ψ).1 ∈ Y.all.sec ↑(a - b)) (e : φ + ψ = 0) :
      Y.all.of (b - a) (Products.Lat.unit Y φ) * Y.all.of (a - b) (Products.Lat.unit Y ψ) = 1 := by
    rw [← Tests.Filtration.of_mul x y (show _ = 0 by abel), ← Subring.coe_mul, ← Products.Lat.unit_add, e, Products.Lat.unit_zero]; exact Tests.Filtration.of_one
  have back (v) : mul M a b (Products.Lat.unit Y φ) (mul M b a (Products.Lat.unit Y (-φ)) v) = v := by
    rw [mul_mul y x, ← Subring.coe_mul, ← Products.Lat.unit_add, add_neg_cancel, Products.Lat.unit_zero]; simp [Model.Over.mul, Tests.Filtration.of_one]
  have zero {A B : Submodule Y.Cᵐᵒᵖ (M.obj b)} (l : A ≤ B) : ex A B ≤ 0 := (congrArg ENNReal.toReal (Rk.eq_zero l)).le
  refine agrees_mono (agrees_near (ε := 0) (s := Y.all.of (b - a) (Products.Lat.unit Y φ)) h ?_ (zero fun v _ => ⟨_, back v⟩) (zero fun v m => ⟨_, GradedSubmodules.act_mem Z m .., back v⟩)) (by simp)
  refine (lossAt_factor (a' := b) (b' := a) (t := Y.all.of (a - b) (Products.Lat.unit Y (-φ))) (Tests.Filtration.of_mem ..) (Tests.Filtration.of_mem ..)).trans ?_
  rw [one x y (add_neg_cancel _), one y x (neg_add_cancel _)]; simp [← (hasSum_lossAt _ _ _ Q).tsum_eq, isoError_eq_zero_iff.2 (IsIso.id _)]

theorem agrees_quadrant (reg : Model.Over.IsRegular M) (x : Fibres.Finer.FibreRefinement.IsLeg X u.1) (y : Fibres.Finer.FibreRefinement.IsLeg X v.1) (start : Cvx c.1) {α β γ n : ℕ} {g φ} {w : ℝ}
    (pos : 0 < α ∧ 0 < β ∧ 0 < w) (e : (X.val n · φ) = (c + γ • v - g).1) (lt : δ < ε) (h : ∀ᶠ i : ℕ in atTop, Agrees p (g + 2 ^ i • (β • u + α • v)) (Z.1 _) (δ * (4 ^ i * w))) :
    ∀ᶠ t : ℕ × ℕ in atTop, Agrees p (c + t.1 • β • u + t.2 • α • v) (Z.1 _) (ε * (t.1 * t.2 * w)) := by
  obtain ⟨α0, β0, w0⟩ := pos
  have lim (γ : ℕ) : Tendsto (fun t : ℕ × ℕ => (t.1 * β, t.2 * α + γ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => ⟨Nat.le_mul_of_pos_right _ β0, le_add_right (Nat.le_mul_of_pos_right _ α0)⟩) tendsto_id
  have two : Tendsto (fun i : ℕ => ((2 ^ i, 2 ^ i) : ℕ × ℕ)) atTop atTop := tendsto_atTop_diagonal.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine ((lim 0).eventually (eventually_agrees (p := p) (Z := Z) (isPencil_leg x) (isPencil_leg y) (rated_ex_top_subs reg x y start)
    (mul_lt_mul_of_pos_right lt (show 0 < w / (β * α) by positivity)) (((lim γ).comp two).frequently (h.mono fun i k => ?_).frequently))).mono fun t k => ?_
  · exact agrees_mono (agrees_unit k (e.trans (congrArg Subtype.val (by dsimp only [Function.comp]; module)))) <| by
      have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((Products.Rough.ex_nonneg ..).trans k.2) (by positivity)
      dsimp only [Function.comp]; grw [← Nat.le_add_right (2 ^ i * α) γ]
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; push_cast; exact le_of_eq (by field_simp)
  rw [smul_smul, smul_smul]; exact agrees_mono k (le_of_eq (by push_cast; rw [add_zero]; field_simp))

end FormsAsCovers.Summit.Strong
