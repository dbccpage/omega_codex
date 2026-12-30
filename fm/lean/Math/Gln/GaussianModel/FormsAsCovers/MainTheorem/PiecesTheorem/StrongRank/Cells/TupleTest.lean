import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.TameRankLimits

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

theorem kernel_const (V : Tuple A) {T z} (k : V.IsKernel T z) : V.IsKernel T 0 ∧ V.IsKernel T 1 :=
  ⟨⟨k.1, k.2, .of_fixed smul_zero, fun _ _ _ => keeps_ker.2 ⟨0, by simp⟩⟩, k.1, k.2, .of_fixed smul_one, fun a _ _ => keeps_ker.2 ⟨a, by simp⟩⟩

theorem exists_two {α : Bool → Type} (x : α true) (y : α false) : ∃ f : ∀ b, α b, f true = x ∧ f false = y := ⟨Bool.rec y x, rfl, rfl⟩

theorem space_one (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) : c.space (A.ι 1) = ⊥ := funext fun m => by
  obtain ⟨a, -, -, ⟨l, -⟩, e⟩ := h.exists_space (x := 1) (.of_fixed smul_one) Set.countable_empty
  rw [_root_.map_one, ← e, ← h.loc_mk, show UltraPower.mk tripleUltrafilter a.1 = 0 from (one_mul _).symm.trans l, show c.loc m 0 = 0 from (h.loc c m).map_zero]; simp

def _root_.FormsAsCovers.Summit.Prime.CellChoice.IsUsual (O : CellChoice f c) : Prop := ∀ m, let _ := O.consts m; O.C m = Classical.arbitrary _

theorem _root_.FormsAsCovers.Summit.Prime.CellChoice.IsUsual.eq {I : Type} {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {π π'} {q : 𝒰.map π = tripleUltrafilter} {q' : 𝒰.map π' = tripleUltrafilter} {O : CellChoice f (c.along π q)}
    {O' : CellChoice f (c.along π' q')} (mem : ∀ x, f x ∈ B.consts) (k : O.IsUsual) (l : O'.IsUsual) : ∃ V plain, O' = { V := V, consts := O.consts, plain := plain, C := O.C } := by
  have same (O : Σ c, CellChoice f c) m x := let _ := O.2.consts m; O.2.V.isEven (O.2.plain m) x ⟨_, B.mem_seqs.2 fun _ => B.le (mem x)⟩ rfl
  have e m x := sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (ev : Op (c.Λ m).L →+* _) _).symm.trans (norm_eq_zero.2 ((map_sub ..).trans (sub_eq_zero.2
    ((same ⟨_, O⟩ m x).symm.trans (same ⟨_, O'⟩ m x)))))))
  obtain @⟨V, i, plain, C⟩ := O; obtain @⟨V', j, plain', C'⟩ := O'
  have ext {K : Type} [OpField K] (i j : Consts 𝕐.C K) (e : ∀ x, (letI := i; emb 𝕐.C K x) = emb 𝕐.C K x) : i = j := by cases i; cases j; congr; exact DFunLike.ext _ _ e
  obtain rfl : i = j := funext fun m => ext _ _ (e m)
  obtain rfl : C = C' := funext fun m => (k m).trans (l m).symm
  exact ⟨V', plain', rfl⟩

theorem exists_common_twist_values (mem : ∀ x, f x ∈ B.consts) : ∃ O : ∀ c : B.Cell tripleUltrafilter, CellChoice f c, (∀ c, (O c).IsUsual) ∧ ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) {π} (q : 𝒰.map π = tripleUltrafilter) (γ),
    (∃ V plain, O ((c.twist γ).along π q) = { V := V, consts := (O (c.along π q)).consts, plain := plain, C := (O (c.along π q)).C }) := by
  have O (c : B.Cell tripleUltrafilter) := (CellChoice.nonempty (c := c) mem).some
  have each (c : B.Cell tripleUltrafilter) : ∃ i : ∀ m, Consts 𝕐.C (Op (c.Λ m).L), ∀ m, c.IsEven f m := ⟨(O c).consts, fun m => let _ := (O c).consts; (O c).V.isEven ((O c).plain m)⟩
  let make (c : B.Cell tripleUltrafilter) (i : ∀ m, Consts 𝕐.C (Op (c.Λ m).L)) (k : ∀ m, c.IsEven f m) : CellChoice f c :=
    ⟨(O c).V, fun m x a e => ((O c).plain m x a e).trans ((let _ := (O c).consts; (O c).V.isEven ((O c).plain m) x a e).symm.trans (k m x a e)), fun _ => Classical.arbitrary _⟩
  refine ⟨fun c => make c _ (each c).choose_spec, fun _ _ => rfl, fun c π q γ => ?_⟩
  have key i j k (e : i = j) : ∃ V plain, make ((c.twist γ).along π q) i k = { V := V, consts := j, plain := plain, C := fun _ => Classical.arbitrary _ } := by subst e; exact ⟨_, _, rfl⟩
  refine key _ _ (each ((c.twist γ).along π q)).choose_spec ?_
  have same {α : Type} {p q : α → Prop} (x : ∃ a, p a) (y : ∃ a, q a) (e : p = q) : x.choose = y.choose := by subst e; rfl
  exact same _ _ (funext fun i => propext (forall₄_congr fun m x a e => (congrArg (c.ρ m) (Subtype.ext (funext fun t => B.act_const (γ t) (Set.mem_of_eq_of_mem (congrFun e (π t)) (mem x))))).congr_left))

open Term FormsAsCovers.Labels in
set_option maxHeartbeats 1600000 in
theorem eventually_loose (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ᶠ W in atTop, ∀ᶠ E : ℝ in atTop, ∀ [NeZero N] {B : Ground} {P ν : Type} [Limit.Divisors P]
    {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Generic.HasStandard (𝕐.all.axes H)] {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A}
    {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {l L ε : ℝ} (S : F.Term p R f Θ W) (τ : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐, ℤˣ → (∀ m, (Θ.D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ),
    (∀ x, f x ∈ B.consts) → (∀ c (O : CellChoice f c), ∃ μ : O.StrongRankData K Θ.D C l L ε Θ.Φ, μ.τ = τ O.𝕋) → ε ∈ Set.Ioc 0 1 → 0 ≤ l →
    ∃ (O : ∀ c, CellChoice f c) (ρ : ∀ c, (S.weak (O c)).FiniteModuleReading (K + 2 * d + 2)) (T : S.tuple.Loose 1 ε),
      (∀ c, (O c).IsUsual) ∧ ∀ c X Y, T.t c X Y = -τ (O c).𝕋 (-1) ((ρ c).mod (S.sub (O c) Y) (S.sub (O c) X)) / E := by
  filter_upwards [eventually_agree d K wide C0, Generic.eventually_nonempty_reading d (K + 2 * d + 2)] with N ⟨top, C', agree⟩ reads
  have loss : 0 ≤ CellChoice.loss d K := zero_le_one.trans CellChoice.one_le_loss
  obtain ⟨D, D0, D₁, D₂, D₃, D₄⟩ := ((eventually_ge_atTop (0 : ℝ)).and <| (eventually_ge_atTop (C * (CellChoice.loss d K * (N * (d + 2))))).and <| (eventually_ge_atTop C).and <|
    (eventually_ge_atTop (|C'| * (d + 2))).and (eventually_ge_atTop (2 * (K + 2 * d + 2 : ℕ) ^ 2 * N * (d + 2) : ℝ))).exists
  filter_upwards [eventually_ge_atTop (N + (K + 2 * d + 2) + top)] with W large
  filter_upwards [eventually_ge_atTop ((K + 2 * d + 2 : ℕ) ^ 2 * (4 * (2 * D) + 1))] with E hκ
  obtain ⟨κ, rfl⟩ : ∃ κ, κ * (4 * (2 * D) + 1) = E := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  replace hκ := le_of_mul_le_mul_right hκ (by positivity)
  have κ1 : 1 ≤ κ := hκ.trans' (one_le_pow₀ (mod_cast by omega))
  intro _ B P ν _ 𝕏 𝕐 H _ A _ _ 𝔸 R Q h g F p f Θ _ _ l L ε S τ mem meters small l0
  obtain ⟨O, usual, share⟩ := exists_common_twist_values mem
  choose μ eq using meters
  have ρ c := (reads (S.weak (O c))).some
  have ε0 := small.1; have late := (congrArg Ultrafilter.toFilter Θ.on.filter).le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ → ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ, ∀ s c X Y, (μ c (O c)).τ s ((ρ c).mod (S.sub (O c) Y) (S.sub (O c) X)) = σ s c X Y := ⟨_, fun _ _ _ _ => rfl⟩
  have near {c X Y X₁ Y₁} x y x₁ y₁ l k s := Term.near (X := X) (Y := Y) (X₁ := X₁) (Y₁ := Y₁) x y (μ c (O c)) (ρ c) (le_self_add.trans large) x₁ y₁ l k s
  simp only [hσ] at near
  have mono {c : B.Cell tripleUltrafilter} {X Y : c.Sub} (l : X ≤ Y) : limit X ≤ limit Y := ultralimit_mono₄ (by first | exact l | exact .of_forall l)
  have zero s c X : σ s c X X = 0 := hσ .. ▸ (ρ c).zero _ ((μ c (O c)).rank s)
  have close {c X Y} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (k : X ≤ Y) : |σ 1 c X Y + σ (-1) c X Y| ≤ D * (S.tuple.cellKoszulLength c X Y + ε * exc (limit Y) (limit X)) := by
    have := Term.close x y (μ c (O c)) (ρ c) (le_self_add.trans large) k
    rw [hσ, hσ] at this; linarith only [this, mul_le_mul_of_nonneg_right D₁ (Tuple.bracket_defect_nonneg h x y k), mul_le_mul_of_nonneg_right D₂ (mul_nonneg ε0.le (exc_nonneg (limit Y) (limit X)))]
  have scale {x y : ℝ} (k : |x| ≤ y) : |x / κ| ≤ y := by rw [abs_div]; exact (div_le_self (abs_nonneg _) (κ1.trans (le_abs_self _))).trans k
  refine ⟨O, ρ, Tuple.Brackets.loose (C := 2 * D) h ⟨fun s c X Y => σ s c X Y / κ, by simp [zero], fun x y x' y' l k s => ?_, fun s c _ _ _ _ _ _ l k => ?_, fun {c X Y} x y k => ?_, ?_, ?_⟩
    (by positivity) ⟨ε0.le, small.2⟩, usual, fun c X Y => by rw [← eq, hσ, ← div_div, neg_div κ]; rfl⟩
  · rw [← sub_div, abs_div, abs_of_pos (one_pos.trans_le κ1), div_le_iff₀' (by positivity)]
    have := near x y x' y' l k s; exact this.trans (mul_le_mul_of_nonneg_right hκ (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans this) (by positivity)))
  · simp only [← add_div, ← hσ]; exact div_le_div_of_nonneg_right ((ρ c).add ((μ c (O c)).rank s) (S.steady _ _) (S.steady _ _) (S.steady _ _) (S.sub_mono _ l) (S.sub_mono _ k)) (by positivity)
  · rw [← add_div, ← excess_of_ge₂ (mono k)]; exact scale (by linarith only [close x y k, abs_nonneg (σ 1 c X Y + σ (-1) c X Y)])
  swap
  · intro I _ 𝒰 c π q γ X same x x'
    have z := Tuple.bracket_defect_nonneg h .bot x bot_le
    have flaw : S.tuple.cellKoszulLength ((c.twist γ).along π q) ⊥ X = S.tuple.cellKoszulLength (c.along π q) ⊥ X :=
      congrArg (fun a : ∀ m, Op (c.Λ m).L => irregularity (ultralimitOperator a : Op c.L) (limit (⊥ : c.Sub)) (limit X)) (funext fun m => same m _ S.tuple.d_mem)
    rw [← sub_div, ← hσ, ← hσ, eq _ (O ((c.twist γ).along π q))]
    refine scale (le_trans (le_mul_of_gt (C := D) (b := S.tuple.cellKoszulLength (c.along π q) ⊥ X) fun η o => ?_) (by linarith only [mul_nonneg D0 z, mul_nonneg D0 (mul_nonneg ε0.le (rk_nonneg (limit X)))]))
    obtain ⟨V, plain, e⟩ := share c q γ
    generalize ρ ((c.twist γ).along π q) = ρ'; revert ρ'; rw [e]; intro ρ'
    replace z := z.trans_lt o
    have := Generic.Weak.FiniteModuleReading.compare (η := (d + 2) * η) ((μ _ (O (c.along π q))).rank (-1)) ρ' (ρ (c.along π q)) le_rfl le_rfl
      ⟨S.steady _ _, S.steady _ _, (flawed .bot x' bot_le (flaw.trans_lt o)).mono fun _ k n i => k n (Icc_subset_Icc_right (by omega) i)⟩
      ⟨S.steady _ _, S.steady _ _, (flawed .bot x bot_le o).mono fun _ k n i => k n (Icc_subset_Icc_right (by omega) i)⟩ (by positivity)
      (.of_forall fun m => Term.exists_shadow _ V plain (by omega) (same m) x x')
    rw [eq] at this ⊢
    exact le_trans this (by linarith only [mul_le_mul_of_nonneg_right D₄ z.le])
  intro c c' T U z Z Z' k few far u u' le same
  obtain ⟨k₀, k₁⟩ := kernel_const _ k
  have out := far.mono_left Set.subset_union_left; have t := Tuple.IsTrue.value (V := S.tuple) few out u
  have x := ((k.cellKoszulLength_bot_eq_irr_ker h c).1.lattice t).1; have y := ((k.cellKoszulLength_bot_eq_irr_ker h c).1.lattice (.value few out u')).1
  have i₁ := k.irr_nonneg' h c; have i₀ := k₀.irr_nonneg' h c
  rw [Tuple.ker_zero'] at i₀
  have gap : exc (limit (c.space (A.ι z) ⊓ Z')) (limit (c.space (A.ι z) ⊓ Z)) = exc (limit (c.space (A.ι z) ⊓ Z')) (limit Z) := by
    simp only [limit, Pi.inf_def, ultralimit_inf]; rw [excess_of_ge₂ (inf_le_inf_left _ (mono le)), excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (mono le)]
  rw [← mul_div_assoc, ← sub_div]; refine scale ?_
  obtain pos | pos := ((exc_nonneg _ _).trans_eq (excess_of_ge₂ (mono le))).eq_or_lt
  · have := near x x x y le_rfl (inf_le_inf_left _ le) (-1)
    rw [gap, show exc (limit (c.space (A.ι z) ⊓ Z')) (limit Z) = 0 from ((excess_mono₃ (mono inf_le_right) le_rfl).trans ((excess_of_ge₂ (mono le)).trans pos.symm).le).antisymm (exc_nonneg ..)] at this
    simpa [zero, ← pos] using this
  have move := near x y t (t.lattice y).2 inf_le_right le_sup_right (-1)
  rw [gap, show exc (limit (Z ⊔ c.space (A.ι z) ⊓ Z')) (limit Z) = exc (limit (c.space (A.ι z) ⊓ Z')) (limit Z) by
    rw [show limit (Z ⊔ c.space (A.ι z) ⊓ Z') = limit Z ⊔ limit (c.space (A.ι z) ⊓ Z') from ultralimit_sup ..]; simp [exc, sup_comm], two_mul (exc _ _), sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at move
  suffices |σ (-1) c Z (Z ⊔ c.space (A.ι z) ⊓ Z') + (rk (limit Z') - rk (limit Z)) * σ 1 c' ⊥ (c'.space (A.ι z))| ≤ D * (rk (limit Z') - rk (limit Z)) * (S.tuple.irr z.ker + S.tuple.irr ⊤ + ε) by
    have cl : |σ 1 c' ⊥ (c'.space (A.ι z)) + σ (-1) c' ⊥ (c'.space (A.ι z))| ≤ D * (S.tuple.irr z.ker + S.tuple.irr ⊤ + ε) := by
      grw [close .bot (k.cellKoszulLength_bot_eq_irr_ker h c').1 bot_le, (k.cellKoszulLength_bot_eq_irr_ker h c').2, excess_le_rk₂, rk_le_one]; gcongr D * ?_; linarith only [i₀]
    rw [move]; rw [abs_le] at this cl ⊢; constructor <;> linarith only [this.1, this.2, mul_le_mul_of_nonneg_left cl.1 pos.le, mul_le_mul_of_nonneg_left cl.2 pos.le]
  refine le_mul_of_gt fun η o => ?_
  have η0 : 0 < η := by linarith only [o, i₀, i₁, ε0]
  obtain ⟨Λ⟩ := nonempty_sheafLayout (R.twist S.cv) ((B.countable.mono Set.subset_union_left).union k.1) few (far.mono_left (Set.union_subset_union_left _ Set.subset_union_left)) Set.subset_union_left
  have lim : Tendsto (fun m => exc (Z' m) (Z m)) Θ.D.𝒰 (𝓝 (exc (limit Z') (limit Z))) := (tendsto_exc_ultralimit (hyperfilter ℕ) Z' Z).mono_left late
  rw [excess_of_ge₂ (mono le)] at lim
  generalize rk (limit Z') - rk (limit Z) = r at pos lim ⊢
  have all : c'.IsSub U (⊤ : c'.Sub) := .top
  clear move gap x y t
  obtain ⟨cs, rfl, rfl⟩ : ∃ cs : Bool → B.Cell tripleUltrafilter, cs true = c ∧ cs false = c' := ⟨(cond · c c'), rfl, rfl⟩
  obtain ⟨Z, rfl, low⟩ := exists_two (α := fun b => (cs b).Sub) Z ⊥
  obtain ⟨Z', rfl, high⟩ := exists_two (α := fun b => (cs b).Sub) Z' ⊤
  replace u : ∀ b, (cs b).IsSub U (Z b) := Bool.forall_bool.2 ⟨by rw [low]; exact .bot, u⟩
  replace u' : ∀ b, (cs b).IsSub U (Z' b) := Bool.forall_bool.2 ⟨by rwa [high], u'⟩
  replace le : ∀ b, Z b ≤ Z' b := Bool.forall_bool.2 ⟨low.trans_le bot_le, le⟩
  replace same := same.filter_mono late
  rw [show σ 1 (cs false) ⊥ ((cs false).space (A.ι z)) = σ 1 (cs false) (Z false) (Z false ⊔ (cs false).space (A.ι z) ⊓ Z' false) by rw [low, high, inf_top_eq, bot_sup_eq]]
  have plain m ⦃w⦄ (_ : B.IsLocal w) (_ : Lies Uᶜ w) : exc (FormsAsCovers.Tuples.img ((cs false).loc m w) (Z' false m)) (Z false m) = exc (Z' false m) (Z false m) * ‖(cs false).loc m w‖ := by simp [low, high]
  have rank m {α β : Type} [Fintype α] [Fintype β] (M : Matrix β α h.ring) :=
    Λ.rank_rep (m := m) (a := 1) (c' := cs false) h (u false) (u' false) (le false) ((O (cs false)).φ m) (by simp [low, high]) M
  have key := agree (S.ready.twist S.cv) (S.fresh Λ) (X := F.generic p T S.π S.cv Λ.J 1) (Y := F.generic p T S.π S.cv Λ.J z) (δ := (d + 2) * η) (c := cs) (O := fun b => O (cs b))
    (fun b => μ _ (O (cs b))) (fun b => ρ (cs b)) (π := fun b m => Λ.rep (m := m) h (u b) (u' b) (le b) ((O (cs b)).φ m)) (fun b => S.gives (O (cs b)) Λ (u b) (u' b) (le b))
    (r := ⟨_, pos.le⟩) (a := fun m => ⟨_, exc_nonneg (Z' true m) (Z true m)⟩)
  specialize key fun b => S.invariant (O (cs b)) Λ (u b) (u' b) (le b)
  specialize key (List.forall_mem_cons.2 ⟨S.steps Λ k₁, List.forall_mem_singleton.2 (S.steps Λ k)⟩)
  specialize key (by rintro _ ⟨x, rfl⟩; exact ⟨QuaternionForms.move Λ.fresh x, QuaternionForms.map_move Λ.fresh A.ι (_root_.map_smul A.ι) x⟩)
  specialize key (S.isFixed Λ k₁) (S.isFixed Λ k) generic_mono (by positivity) small l0 pos lim
  specialize key fun M tame => by
    rw [Λ.rank_generic, show Mx.rk (M.map (moved h Λ.first · |>.1)) = _ from Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (M.map h.ring.subtype)]
    exact ((ENNReal.tendsto_ofReal (tendsto_tame Λ.toLayout (cs false) tame)).mono_left late).congr fun m => ((rank m M).trans (congrArg _ (one_mul _))).symm
  specialize key (same.mono fun m same => ⟨(excess_le_rk₂ (Z' true m) (Z true m)).trans (rk_le_one _), fun M => by
    rw [Λ.rank_rep h (u true) (u' true) (le true) _ same M, rank m M, one_mul, ENNReal.ofReal_mul (exc_nonneg ..), ENNReal.ofReal_eq_coe_nnreal (exc_nonneg ..)]; rfl⟩) (-1)
  have key := key ?_
  · have value b s (same : ∀ᶠ m in Θ.D.𝒰, ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → exc (FormsAsCovers.Tuples.img ((cs b).loc m w) (Z' b m)) (Z b m) = exc (Z' b m) (Z b m) * ‖(cs false).loc m w‖) :=
      (S.eq_of_matches (O (cs b)) ((μ _ (O (cs b))).rank s) (ρ (cs b)) (S.steady_fibre _ Λ (u b) (u' b) (le b) k₁) (S.steady_fibre _ Λ (u b) (u' b) (le b) k)
        (S.steady _ (Z b ⊔ (cs b).space (A.ι 1) ⊓ Z' b)) (S.steady _ (Z b ⊔ (cs b).space (A.ι z) ⊓ Z' b)) (same.mono fun _ same n i =>
          have i := Icc_subset_Icc_right (show _ ≤ W by omega) i; (isRow Λ k i).matches _ (u b) (u' b) (le b) (isRow Λ k₁ i) k k₁ out (nef Θ n) same)).trans (hσ ..)
    have v₁ := value true (-1) same; have v₂ := value false 1 (.of_forall plain)
    rw [space_one h, bot_inf_eq, sup_bot_eq] at v₁ v₂
    rw [← v₁, ← v₂]; rw [neg_neg] at key
    exact le_trans key (show C' * r * ((d + 2) * η) ≤ _ by grw [le_abs_self C', ← D₃]; exact le_of_eq (by ring))
  filter_upwards [flawed (O := O (cs false)) .bot (k.cellKoszulLength_bot_eq_irr_ker h (cs false)).1 bot_le (η := η) (by rw [(k.cellKoszulLength_bot_eq_irr_ker h (cs false)).2]; linarith only [o, i₀, ε0]),
    flawed (O := O (cs false)) .bot (k₀.cellKoszulLength_bot_eq_irr_ker h (cs false)).1 bot_le (η := η) (by rw [(k₀.cellKoszulLength_bot_eq_irr_ker h (cs false)).2, Tuple.ker_zero']; linarith only [o, i₁, ε0])] with m f₁ f₀ n i
  have mem {j} (l : j ≤ d + 1) : n + j ∈ Icc 1 W := by rw [mem_Icc] at i ⊢; omega
  have go {z G} (k : S.tuple.IsKernel T z) (row : ∀ {n}, n ∈ Icc 1 W → S.IsRow (a := n • Θ.𝔹.h) Λ z G) j (l : j ≤ d + 1) :
      Cvx (n • Θ.𝔹.h + j • Θ.𝔹.h).1 ∧ Matches (𝕐 := 𝕐) (S.fibre (O (cs false)) Λ (u false) (u' false) (le false) G m) (S.fibre (O (cs false)) Λ (u false) (u' false) (le false) (F.generic p T S.π S.cv Λ.J 1) m)
        (S.sub (O (cs false)) ((cs false).space (A.ι z)) m) (S.sub (O (cs false)) ⊥ m) (n • Θ.𝔹.h + j • Θ.𝔹.h) := by
    have := (row (mem l)).matches (O (cs false)) (u false) (u' false) (le false) (isRow Λ k₁ (mem l)) k k₁ out (nef Θ _) (plain m)
    have e (X : (cs false).Sub) : Z false ⊔ X ⊓ Z' false = X := by rw [low, high, inf_top_eq, bot_sup_eq]
    rw [e, e, space_one h] at this; rw [← add_smul]; exact ⟨nef Θ _, this⟩
  refine ⟨(koszul_matches Θ.𝔹 (go k (isRow Λ k))).trans_le (f₁ n (mem (j := 0) (by simp))), (koszul_matches Θ.𝔹 (go (G := ⊤) k₀ fun i =>
    let ⟨x, y, a, b, c, d, e, _, f⟩ := isRow Λ k₀ i; ⟨x, y, a, b, c, d, e, fun _ _ => iff_of_true trivial (by simp), f⟩)).trans_le (f₀ n (mem (j := 0) (by simp))), ?_⟩
  have e := (go k (isRow Λ k) 0 (by simp)).2.gap; have true := (k.cellKoszulLength_bot_eq_irr_ker h (cs false)).1
  have len := gap_le (O := O (cs false)) .bot true true true bot_le le_rfl m (mem (j := 0) (by simp))
  rw [zero_smul, add_zero, ← gauge_eq, ← gauge_eq] at e
  rw [show Generic.gap (S.sub (O (cs false)) ((cs false).space (A.ι z)) m) (S.sub (O (cs false)) ((cs false).space (A.ι z)) m) _ = 0 from congrArg ENNReal.toReal (QuaternionForms.Gauge.eq_zero _ le_rfl)] at len
  refine (mul_le_of_le_one_right ε0.le ((congrArg ENNReal.toReal e).trans_le (le_trans (by simpa using! len) (rk_le_one ((cs false).space (A.ι z) m))))).trans ?_
  linarith only [o, i₀, i₁, η0, mul_nonneg (d.cast_nonneg (α := ℝ)) η0.le]

end FormsAsCovers.Summit.Prime.Inner.Folding
