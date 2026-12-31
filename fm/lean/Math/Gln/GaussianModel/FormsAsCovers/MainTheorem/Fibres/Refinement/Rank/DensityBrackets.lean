import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.LengthRescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Densities.ProportionalDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Finset Robustness.Ranks
open Transport hiding along
open Generic (reach matrix)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
open Rate.Fast (HasRows)
open Strong (Rounded HasNorm)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P R ι : Type} [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Ring R] [Algebra ℚ R] [BigLength R]
  {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} R)} (fin : HasRows M) {o b : Deg H} {a r η : ℝ} {ω : ℝ → ℝ}

def Mirrors {l : Deg H} (T : Rounded 𝕐 l η ω) (c : ℝ≥0) (Y X : Generic.Part M) (o : Deg H) : Prop := ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β]
  (a : α → Generic.window (Strong.bare 𝕐 H) l (reach d)) (b : β → Generic.window (Strong.bare 𝕐 H) l (reach d)) (s : α → β → _), (∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) →
    T.c * Grand.ParametrisedFamilies.gauge _ (matrix T.V (a ·) (b ·) s).range ⊥ = c * Grand.ParametrisedFamilies.gauge R (matrix (Y.mod X) (a · + o) (b · + o) s).range ⊥

def _root_.FormsAsCovers.Summit.Strong.Rounded.weaken {l δ ν} (T : Rounded 𝕐 (H := H) l η ω) (x : η ≤ δ) (y : ω ≤ ν) : Rounded 𝕐 l δ ν :=
  have le : η / T.c ≤ δ / T.c := by gcongr
  { T with
    under := fun θ m => (T.under θ m).trans (div_le_div_of_nonneg_right (y θ) T.c.2)
    reads := ⟨T.reads.1.imp fun _ k => ⟨⟨k.1.1, k.1.2.imp fun _ l n m => (l n m).trans le⟩, k.2.mono le⟩, (T.reads.2 · · |>.trans le)⟩ }

variable (𝒰 : Ultrafilter ι) {l : ι → Deg H} (am : ∀ i, IsAmple (𝕐.all.rich H) (l i)) (c : ι → ℝ≥0) (K : Generic.Part M)

variable (l o) in
def AreThin : Prop := ∀ N : ℕ, ∃ μ ≥ 0, ∃ ν, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ : ℝ, δ ≤ ν δ) ∧ ∀ᶠ i in 𝒰, ∀ b, IsConvex (b - l i).1 → IsConvex (N • l i - b).1 →
  letI V := Generic.Part.sp ⊤ K fin
  c i * len (V.obj (b + o)) ≤ μ ∧ ∀ ⦃x g⦄ ⦃δ : ℝ⦄, x ∈ injective 𝕐 H → x ∈ 𝕐.all.deg H g → IsConvex (δ • l i - g).1 → c i * (len (V.obj (b + o)) - rank (V.act (b - g + o) (b + o) x)) ≤ ν δ * μ

variable (o) in
structure AreBrackets (τ : ι → Test H) (n : ℕ) (C : ℝ) (σ : ℤˣ → Generic.Part M → Generic.Part M → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : Generic.Part M} : K ≤ X → X ≤ Y → Y ≤ Z → σ s Z X ≤ σ s Y X + σ s Z Y
  zero (s : ℤˣ) {X : Generic.Part M} : K ≤ X → σ s X X = 0
  near (s : ℤˣ) {X Y X' Y' : Generic.Part M} {η : ℝ} : K ≤ X → X ≤ X' → Y ≤ Y' → 0 ≤ η → (∀ᶠ i in 𝒰, ∀ t ∈ Icc 1 (reach d),
    letI gap (Y X : Generic.Part M) := c i * (Grand.ParametrisedFamilies.gauge R (Y.row (t • l i + o)) (X.row _)).toReal; gap Y X + gap Y' X' - 2 * gap Y X' ≤ η) → |σ s Y X - σ s Y' X'| ≤ C * η
  value {X Y : Generic.Part M} {η : ℝ} : K ≤ X → 0 < η → (∀ᶠ i in 𝒰, ∀ t ∈ Icc 1 n, c i * koszulHomologyLength₃ (am i).axes (Y.sp X fin) (t • l i + o) ≤ η) → |σ 1 Y X + σ (-1) Y X| ≤ C * η ∧
    ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in 𝒰, ∀ (T : Rounded 𝕐 (l i) η ω), ∀ X₀ ≤ X, ∀ Y₀ ≤ Y, Mirrors T (c i) Y₀ X₀ o → (∀ t ∈ Icc 1 (reach d),
      letI gap (Y X : Generic.Part M) := c i * (Grand.ParametrisedFamilies.gauge R (Y.row (t • l i + o)) (X.row _)).toReal; gap Y₀ X₀ + gap Y X - 2 * gap Y₀ X ≤ η) → ∀ s : ℤˣ, |σ s Y X - (s : ℤ) * τ i T.chi| ≤ C * η

irreducible_def bareCount (d : ℕ) [NeZero d] : ℕ := ((eventually_rounding d (reach d)).and (eventually_gt_atTop 0)).exists.choose
def bracketCostConstant (d : ℕ) [NeZero d] : ℝ := (6 * reach d ^ 2 + |Generic.Scale.slack d| + 2) * bareCount d

theorem bareCount_pos : 0 < bareCount d := bareCount_def d ▸ ((eventually_rounding d (reach d)).and (eventually_gt_atTop 0)).exists.choose_spec.2

variable (o) in
abbrev longMod (Y X : Generic.Part M) (i : ι) := (reweighted (c i) fin Y X).twist o

variable (o) in
def longMap {X Y X' Y' : Generic.Part M} (y : Y ≤ Y') (x : X ≤ X') (i : ι) : longMod fin o c Y X i ⟶ longMod fin o c Y' X' i :=
  (GrMod.twistF _ _ o).map (Generic.Part.spMap (V := weigh (c i) M) (X := X) (Y := Y) (X' := X') (Y' := Y') (hasRows_weigh (c i) fin) y x)

omit [NeZero d] [Algebra ℚ R] in
theorem isoError_longMap {X Y X' Y' : Generic.Part M} (y : Y ≤ Y') (x : X ≤ X') (i a) : letI gap (Y X : Generic.Part M) := c i * (Grand.ParametrisedFamilies.gauge R (Y.row (a + o)) (X.row _)).toReal
    isoError ((longMap fin o c y x i).app a) = gap Y X + gap Y' X' - 2 * gap Y X' :=
  (isoError_eq _).trans (congrArg₂ (· - 2 * ·) (congrArg₂ _ (len_reweighted (c i) fin ..) (len_reweighted (c i) fin ..))
    ((Generic.Part.rank_spMap (V := weigh (c i) M) (X := X) (Y := Y) (X' := X') (Y' := Y') (hasRows_weigh (c i) fin) y x _).trans
      (ENNReal.toReal_mul (a := c i) (b := Grand.ParametrisedFamilies.gauge R (Y.row _) (X'.row _)))))

variable {fin 𝒰 c K}

set_option maxHeartbeats 800000 in
theorem AreThin.exists_near (thin : AreThin fin o 𝒰 l c K) {X Y : Generic.Part M} (le : K ≤ X)
    (flaws : ∀ᶠ i in 𝒰, ∀ t ∈ Icc 1 (reach d + 1 + bareCount d), c i * koszulHomologyLength₃ (am i).axes (Y.sp X fin) (t • l i + o) ≤ η) : ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ i in 𝒰,
    ∃ Q, Generic.IsNear (𝔸 := 𝕐.all.axes H) (Strong.thicks 𝕐 H) (l i) (reach d) (longMod fin o c Y X i) Q (bareCount d * η) ∧ (Strong.thicks 𝕐 H).Under (l i) ω Q := by
  have round := ((eventually_rounding d (reach d)).and (eventually_gt_atTop 0)).exists.choose_spec.1
  rw [← bareCount_def] at round
  generalize bareCount d = N at *
  obtain ⟨μ, μ0, ν, lim, more, thin⟩ := thin N
  have small := (lim.add (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (N * μ)
  rw [add_zero, zero_mul] at small
  refine ⟨_, small, (thin.and flaws).mono fun i ⟨thin, flaws⟩ => ?_⟩
  have nef := (am i).nef
  have ray {b} : b ∈ Generic.window (Strong.thicks 𝕐 H) (l i) (reach d) → ∃ t ∈ Icc 1 (reach d), b = t • l i := fun k => k.imp fun _ => .imp_right (·.resolve_right (by simp))
  obtain ⟨Q, rounds, -, size, loss⟩ := @round ⟨⟨𝕐.all.rich H, ⟨RescaledLength (c i) R⟩⟩, Frame.moves 𝕐 H, l i, am i, Strong.thicks 𝕐 H⟩ (am i).axes inferInstance rfl
    (Generic.window (Strong.thicks 𝕐 H) (l i) (reach d)) (longMod fin o c Y X i) μ η ν (fun _ k => by obtain ⟨t, m, rfl⟩ := ray k; exact ⟨nsmul_mem nef t, nef_sub nef (mem_Icc.1 m).2⟩) {
    le := fun _ => more _
    kill := fun _ => False.elim
    flaw := fun b j n k => by
      obtain ⟨t, m, rfl⟩ : ∃ t ∈ Icc 1 (reach d + 1), b = t • l i := j.elim (fun e => ⟨1, by simp, by simpa using e⟩) fun m => (ray m).imp fun _ => .imp_left (Icc_subset_Icc_right (by simp) ·)
      exact (Robustness.Hodge.koszulHomologyLength_twist.trans (defect_weightedDivisor ..)).trans_le (add_nsmul (l i) t n ▸ flaws (t + n) (by rw [mem_Icc] at m ⊢; omega))
    thick := by
      have top : Y ≤ ⊤ := fun _ => le_top
      have one (a) := (Generic.Part.rank_spMap fin top (le_refl X) a).trans (Generic.Part.len_subquotient_eq fin a).symm
      have two (a) := (Generic.Part.rank_spMap fin (le_refl ⊤) le a).trans (Generic.Part.len_subquotient_eq fin a).symm
      have eq (a) : len ((longMod fin o c Y X i).obj a) = c i * len ((Y.sp X fin).obj (a + o)) := by rw [Generic.Part.len_subquotient_eq]; exact len_reweighted (c i) fin ..
      generalize Generic.Part.spMap fin top (le_refl X) = f, Generic.Part.spMap fin (le_refl ⊤) le = p at one two
      refine ⟨fun a => c i * (len ((Generic.Part.sp ⊤ X fin).obj (a + o)) - len ((Y.sp X fin).obj (a + o))), fun a m =>
        ⟨⟨mul_nonneg (c i).2 (sub_nonneg.2 ((one _).ge.trans (rank_le_tgt _))), le_trans ?_ (thin a m.1 m.2).1⟩, fun x g δ u deg _ dom k => ?_⟩⟩
      · grw [eq, ← mul_add, add_sub_cancel, ← two, rank_le_src]
      have h := (thin _ k.1 k.2).2 u deg dom.2
      have h₁ := rank_sylvester (f.app (a + o)) ((Generic.Part.sp ⊤ X fin).act _ (a + g + o) x); have h₂ := rank_sylvester ((Generic.Part.sp ⊤ K fin).act (a + o) (a + g + o) x) (p.app _)
      grw [← f.comm, rank_comp_le_left, one] at h₁; grw [p.comm, rank_comp_le_right, two] at h₂
      rw [add_sub_cancel_right] at h
      rw [eq, show rank ((longMod fin o c Y X i).act a (a + g) x) = _ from rank_reweighted (c i) fin ..]
      linarith only [h, mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (c i).coe_nonneg] }
  have thick (θ) (m : θ ∈ Set.Icc (0 : ℝ) 1) : Transport.thin (injective 𝕐 H) (l i) (θ • l i) Q ≤ ν θ * (N * μ) :=
    thin_le_of (mul_nonneg (m.1.trans (more θ)) (by positivity)) fun x u deg => loss u deg m.1 m.2 (.refl ((𝕐.all.rich H).nef.smul_mem m.1 nef))
  exact ⟨Q, ⟨⟨squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Icc_mem_nhdsGT one_pos) thick) (by simpa using lim.mul_const _), fun _ => False.elim, fun _ => False.elim⟩,
    rounds.1.span_of_nearIso_on_window fun _ => ⟨fun _ => False.elim, fun _ => False.elim⟩, fun n m => rounds.2 _ ⟨n, m, .inl rfl⟩⟩, fun θ m =>
      (add_le_add (thick θ m) (mul_le_mul_of_nonneg_left size m.1)).trans_eq (add_mul ..).symm⟩

set_option maxHeartbeats 1600000 in
theorem AreThin.exists_brackets (thin : AreThin fin o 𝒰 l c K) (c0 : ∀ᶠ i in 𝒰, 0 < c i)
    {𝒯 U} (norm : HasNorm 𝕏 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) {N : ι → ℝ} (top : Tendsto N 𝒰 atTop) {τ : ι → Test H}
    (long : ∀ᶠ i in 𝒰, IsConvex ((l i).1 - U) ∧ IsConvex (l i - r • (polar H + N i • b)).1 ∧ τ i ∈ 𝒯 (l i)) :
    ∃ σ, AreBrackets fin o 𝒰 am c K τ (reach d + 1 + bareCount d) (a * bracketCostConstant d) σ := by
  have fine : Strong.AreLong b U (Y := fun _ => 𝕐) l (fun _ => Strong.thicks 𝕐 H) 𝒰 := ⟨nb, r, r0, 0, N, top, (long.and (top.eventually_ge_atTop 0)).mono fun i ⟨k, p⟩ =>
    ⟨⟨r0, add_mem (by exact H.2) ((𝕏.self.all.rich H).nef.smul_mem (x := b) p nb), k.2.1⟩, k.1, fun n _ =>
      let ⟨z, inj, mem⟩ := Strong.exists_injective 𝕐 ((𝕐.all.rich H).nef.smul_mem (x := l i - r • (polar H + N i • b)) (show 0 ≤ (n : ℝ)⁻¹ by positivity) k.2.1)
      ⟨z, mem, fun _ j _ => ⟨mul_mem_injective inj j, mul_mem_injective j inj⟩⟩⟩⟩
  have rank := @(Generic.exists_reach d).choose_spec.2
  rw [← Generic.reach_def] at rank
  choose σ ext using fun s : ℤˣ => rank 𝒰 (.of_forall fun _ => ⟨fun _ => False.elim, fun _ => False.elim⟩) (norm.isDeepTest (R := fun i => RescaledLength (c i) R) (am := am) (c := (s : ℤ) / a)
    (by obtain rfl | rfl := Int.units_eq_one_or s <;> simp [abs_div, abs_of_pos a0, a0.ne']) fine (long.mono fun _ k => k.2.2))
  clear rank fine
  let L := Strong.stage (Y := fun _ => 𝕐) (R := fun i => RescaledLength (c i) R) (am := am) (κ := fun _ => Strong.thicks 𝕐 H)
  have fit (Y) {X} (le : K ≤ X) : IsFit (L := L) 𝒰 (reach d) (longMod fin o c Y X) := let ⟨μ, _, _, _, _, k⟩ := thin (reach d)
    ⟨μ, k.mono fun i k t m => ⟨(len_reweighted (c i) fin ..).trans_le (le_trans (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (Generic.Part.finite fin _ _)
      ((Grand.ParametrisedFamilies.gauge R).mono le_top (le _))).trans (Generic.Part.len_subquotient_eq (Y := ⊤) fin _).ge) (c i).2)
        (k _ (by simpa only [one_smul] using! nef_sub (am i).nef (mem_Icc.1 m).1) (nef_sub (am i).nef (mem_Icc.1 m).2)).1), fun _ => False.elim⟩⟩
  have one : (1 : ℝ) ≤ bareCount d := Nat.one_le_cast.2 bareCount_pos
  refine ⟨fun s Y X => a * σ s (longMod fin o c Y X), fun s X Y Z le x y => ?_, fun s X le => ?_, fun s X Y X' Y' η le x y η0 k => ?_, fun {X Y η} le η0 flaws => ?_⟩
  · choose z e using fun i => Generic.Part.exists_short (V := weigh (c i) M) (X := X) (Y := Y) (Z := Z) (hasRows_weigh (c i) fin) x y
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((ext s).ext (.of_forall fun i => (e i).map_of_exact (GrMod.twistF _ _ o)) (fit Z le) (fit Z (le.trans x))) a0.le
  · have null (i a) : len ((longMod fin o c X X i).obj a) = 0 := (len_reweighted (c i) fin ..).trans (by simp)
    have both (i a) : len ((longMod fin o c X X i ⊞ longMod fin o c X X i).obj a) = 0 := by rw [Rate.Fast.len_sum, null, add_zero]
    have := (ext s).near (η := 0) (M' := fun i => longMod fin o c X X i ⊞ longMod fin o c X X i) (fun _ => 0) (fit X le) ⟨0, .of_forall fun i _ _ => ⟨(both ..).le, fun _ => False.elim⟩⟩
      (.of_forall fun i => sum_nonpos fun _ _ => (isoError_eq _).trans_le (by erw [null, both]; simp [rank_nonneg]))
    rw [(ext s).sum (fit X le) (fit X le)] at this
    exact mul_eq_zero_of_right _ (by simpa using this)
  · grw [← mul_sub, abs_mul, abs_of_pos a0, (ext s).near (η := reach d * η) (longMap fin o c y x) (fit Y le) (fit Y' (le.trans x)) (k.mono fun i k => ?_)]
    · grw [bracketCostConstant, ← one, ← sub_nonneg]; ring_nf; positivity
    exact (sum_le_card_nsmul _ _ η fun t m => (isoError_longMap ..).trans_le (k t m)).trans (by simp)
  obtain ⟨ω, lim, near⟩ := thin.exists_near am le flaws
  have (i : ι) := (HasZeroObject.zero (C := (𝕐.all.axes H).Mod (RescaledLength (c i) R))).nonempty
  obtain ⟨Q, near⟩ := skolem.1 near
  have close : ∀ᶠ i in 𝒰, ∀ s : ℤˣ, |a * σ s (longMod fin o c Y X) - (s : ℤ) * τ i (Q i).obj.chi| ≤ a * (3 * reach d ^ 2 * (bareCount d * η) + bareCount d * η) := eventually_all.2 fun s =>
    (Generic.abs_rank_sub (L := L) (M := longMod fin o c Y X) (Q := Q) (ext s) (fun ε p => ((lim.eventually_le_const p).and (Icc_mem_nhdsGT one_pos)).mono fun θ m =>
      near.mono fun _ k => ⟨k.1.has, (k.2 θ m.2).trans m.1⟩) (near.mono fun _ => And.left) (by positivity : 0 < bareCount d * η)).mono fun i l =>
        le_of_eq_of_le (by nth_rw 2 [← abs_of_pos a0]; rw [← abs_mul]; exact congrArg _ (by field_simp)) (mul_le_mul_of_nonneg_left l a0.le)
  have : 0 ≤ a * |Generic.Scale.slack d| * (bareCount d * η) ∧ 0 ≤ a * reach d ^ 2 * (bareCount d * η) := ⟨by positivity, by positivity⟩
  unfold bracketCostConstant
  refine ⟨?_, fun ν small => ?_⟩
  · obtain ⟨i, k⟩ := close.exists
    have x := abs_le.1 (k 1); have y := abs_le.1 (k (-1))
    push_cast at x y; rw [abs_le]; constructor <;> linarith only [x.1, x.2, y.1, y.2, this.1]
  filter_upwards [close, near, long, c0, top.eventually (norm.like (Y := 𝕐) (ω := ω ⊔ ν) (η := bareCount d * η) a0 nb r0 (by simpa using! lim.max small) (by positivity)
    (by positivity : 0 < a * (bareCount d * η)))] with i close ⟨near, under⟩ long c0 like T X₀ x Y₀ y same gaps s
  let own : Rounded 𝕐 (l i) (bareCount d * η) ω := ⟨_, Q i, (Frame.rowModuleFunctor _ _).obj (longMod fin o c Y₀ X₀ i), 1, one_pos, by simpa using under, by
    rw [NNReal.coe_one, div_one]
    exact ⟨⟨_, IsNearIsoOn.casts ⟨((longMap fin o c y x i).app ·), fun _ _ _ _ => GrMod.Hom.comm .., by
      rintro ⟨_, t, m, rfl | ⟨_, ⟨⟩, _⟩⟩
      exact (isoError_longMap ..).trans_le ((gaps t m).trans (le_mul_of_one_le_left η0.le one))⟩, near.roof⟩, near.irreg⟩⟩
  have key := like _ long.1 long.2.1 (cond · (T.weaken (le_mul_of_one_le_left η0.le one) le_sup_right) (own.weaken le_rfl le_sup_left)) (fun a b s m =>
    (same a b s m).trans (.symm ((one_mul _).trans ((gauge_range_eq_rank ..).trans ((congrArg _ (mrank_spaces _ (a · + o) (b · + o) s)).trans (ENNReal.ofReal_toReal (by
      rw [← Generic.erank_matrix]
      exact ne_top_of_le_ne_top (by rw [objectLength_biproduct]; exact ENNReal.sum_ne_top.2 fun _ _ => Generic.Part.finite_mod _ _ (hasRows_weigh _ fin) _) (imageLength_le_tgt _)))))))) _ long.2.2
  replace key : |τ i T.chi - τ i ((1 : ℝ) • (Q i).obj.chi)| ≤ _ := key
  grw [one_smul, le_abs_self (Generic.Scale.slack d), abs_le] at key
  have x := abs_le.1 (close s)
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at x ⊢ <;> rw [abs_le] <;> constructor <;> linarith only [x.1, x.2, key.1, key.2, this.2]

end FormsAsCovers.Summit.Fibres.Finer
