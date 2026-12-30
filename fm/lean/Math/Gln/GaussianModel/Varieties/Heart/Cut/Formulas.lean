import Gln.GaussianModel.Varieties.Heart.Cut.UntranslatedCut

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {n m l k : ℕ} [NeZero n] {s : Scale S.width}
  {θ : ℝ} {a c : ℤ} {A E Y : FiniteComplexes X R} {L : Layers X}

theorem Stage.vol_nonneg (z : Stage R S.width) : 0 ≤ z.vol n := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_vol (NeZero.pos n)))

variable (X R) in
theorem exists_forms_le (B : ℤ) : ∃ C > (0 : ℝ), ∀ (n) [NeZero n] (g a) (k : ℕ), g = a • (polar X n).deg + k • e.step → a ≤ B → k ≤ n → rdim R (forms X R g) ≤ C * vol S n := by
  refine (e.exists_finrank_le fun _ => B + 1).imp fun C => .imp_right fun h n _ g a k w p q => ?_
  rw [w, ← natCast_zsmul, show (polar X n).deg = unitDeg X n from rfl, degree_eq, forms, realDim_baseChange₂]
  refine (h (S.units n) _ (S.units_pos (NeZero.pos n)) fun i => ?_).trans (by simp)
  unfold Blocks.units; split <;> norm_cast <;> nlinarith

variable (X) in
theorem exists_testObject_le (K : Bundle R S.width) (B : ℤ) : ∃ C ≥ (0 : ℝ), ∀ {n} [NeZero n] (z : Place X R n) (L : Layers X) (g a) (k : ℕ), g = a • (polar X n).deg + k • e.step → a ≤ B →
    (∀ i, k + L.ht i ≤ n) → rdim R (((z.kernel K).probe L).deg g) ≤ card L.N * (C * z.vol n) := by
  obtain ⟨C, C0, h⟩ := exists_forms_le X R (K.tw 1 + B)
  refine ⟨card (K.cx.V 1) * C, by positivity, fun {n} _ z L g a k w p q => (realModuleDim_mono inf_le_left).trans ?_⟩
  grw [rdim_pi_univ_eq_sum, Probe.move_deg, rdim_pi_univ_eq_sum, Finset.sum_le_sum (s := .univ (α := L.N)) (f := fun i => rdim R ((Probe.self X R).deg ((z.kernel K).b + g + L.ht i • e.step)))
    fun i _ => h n _ (K.tw 1 + a) _ (by rw [w]; dsimp only; module) (by omega) (q i)]
  simp [Stage.vol]; exact le_of_eq (by ring)

theorem Rig.inj (G : Rig R s θ l) (Z : Setup X R n m s) (z : Place X R n) (near : ∀ i, k + L.ht i ≤ n) {f : A ⟶ E} {q : E ⟶ Y} (t : IsTri f q) (h : Z.σ.above (-0.1) Y)
    (le : 0 ≤ a ∧ a + l ≤ s.v := by omega) : ((G.view (n := n) z L k).rank a).r f = ((G.view z L k).rank a).dim A := by
  rw [← RankFn.r_id, G.rank_eq, G.rank_eq]
  have := pi_gt_three; have ⟨_, _⟩ := abs_le.1 G.mid
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [RankFn.r_id, RankFn.comap_dim, RankFn.comap_r]
  exact FormsAsCovers.Hall.Angles.rank_of_above (t.map (z.lines L k _)) ((Z.turns z near (abs_le.2 (by omega))).above h)

variable (s) in
def Defines (f : E ⟶ sheaf R α (c • (polar X n).deg)) (T : Marked.Formula S.Spot R α) : Prop := ∀ {θ l} (G : Rig R s θ l) (z : Place X R n) (L k), ∀ a ≥ (2 * S.width + 5 : ℤ),
  (G.view z L k).Yields a f (((z.kernel G.K).markedOn L (S.units n) ((a + c) • (polar X n).deg + k • e.step)).val T)

theorem Defines.gives {f : E ⟶ sheaf R α (c • (polar X n).deg)} {T} (h : Defines s f T) (G : Rig R s θ l) (z : Place X R n) (a : ℤ) (le : 2 * S.width + 5 ≤ a := by omega) :
    G.Gives z 0 a f ((G.marked z (a + c)).val T) := by
  convert h G z (.one X) 0 a le using 0
  rw [Kernel.val_one, show (a + c) • (polar X n).deg + 0 • e.step = (a + c) • (polar X n).deg by module]; rfl

theorem Kernel.val_eq {ρ : R →ₐ[Qbar] R} (K : Kernel X ρ) (u g) (T : Marked.Formula S.Spot R α) :
    (K.markedOn L u g).val T = ((K.markedOn L u g).sol T.conds).map ((K.probe L).mat (constant X T.out.transpose)) :=
  congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun a => (form_apply ..).trans (by rw [Probe.mat_apply]; rfl))

theorem Setup.defines (Z : Setup X R n m s) (le : m ≤ c) (T : Marked.Formula S.Spot R α) [Fintype T.conds] {f : E ⟶ _}
    (t : IsTri f (conditions n (Subtype.val : T.conds → _) (c • (polar X n).deg))) : Defines s (f ≫ matrix _ (maps_constant T.out.transpose _)) T := fun G z L k a h => by
  have y := (View.yields_sol (w := G.view z L k) (a := a) Z.regularSaturatedFrom₂ (G.le 1) (Setup.room (by omega)) (RankFn.isExact _ t)).push Z.twist_bound (maps_constant T.out.transpose _)
  rwa [add_smul, add_right_comm, Kernel.val_eq]

variable (X R m s) in
theorem exists_mass_le (c : ℤ) : ∃ C ≥ (0 : ℝ), ∀ {n} [NeZero n] (Z : Setup X R n m s) {α : Type} [Fintype α] {M : X.Rep R} (fin) (u : Free R α (c • (polar X n).deg) ⟶ M),
    (∀ g, Function.Surjective (u.part g)) → e.GoodFrom M.toMod 0 → Z.σ.mass ⟨(Cx.of X R).obj M, fin⟩ ≤ card α * (C * vol S n) := by
  obtain ⟨C, C0, h⟩ := exists_forms_le X R (S.width + c)
  refine ⟨|s.C| * (S.width + 1) * C, by positivity, fun {n} _ Z α _ M fin u onto good => ?_⟩
  have hl (k : ℕ) := Cx.cohomologyLength_of_good (R := R) (good.at (h := k • (polar X n).deg) (by simpa using polar_mem (X := X) (n := n) k.cast_nonneg))
  have le (k) (l : k ∈ Finset.range (S.width + 1)) : moduleLength R (M.Part (k • (polar X n).deg)) ≤ .ofReal (card α * (C * vol S n)) := by
    refine (moduleLength_le_of_surjective (u.part _ ∘ₗ partRows.toLinearMap) ((onto _).comp partRows.surjective)).trans ((ENNReal.ofReal_toReal FinDim.ne_top).ge.trans (ENNReal.ofReal_le_ofReal ?_))
    exact (rdim_pi_univ_eq_sum _).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => h n _ (k + c) 0 (by module) (by grind) bot_le).trans_eq (nsmul_eq_mul ..))
  have := one_le_vol (S := S) (NeZero.pos n)
  have size : (polar X n).size ((Cx.of X R).obj M) ≤ (S.width + 1) * (card α * (C * vol S n)) := ENNReal.toReal_le_of_le_ofReal (by positivity) <| by
    rw [Axes.Large.esize_eq 0 fun j n k _ => ((polar X _).cohomologyDim_toLarge ..).trans ((hl k j).trans (ite_eq_right (by grind)))]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k l => le_trans ?_ (le k l)).trans (by rw [← ENNReal.ofReal_nsmul]; simp)
    exact ((tsum_congr fun j => ((polar X _).cohomologyDim_toLarge ..).trans (hl k j)).trans (tsum_ite_eq ..)).le
  exact (Z.std.mass_le _).trans ((mul_le_mul (le_abs_self _) size ENNReal.toReal_nonneg (abs_nonneg _)).trans_eq (by ring))

variable (X R s) in
theorem eventually_defines (le : m ≤ c) (b : ℕ) : ∃ C : ℝ, ∀ {n} [NeZero n] (Z : Setup X R n m s) {t} (T : Marked.Formula S.Spot R Unit), Bounded T t b →
    ∃ (E Y : _) (f : E ⟶ sheaf R Unit (c • (polar X n).deg)) (q : _ ⟶ Y), IsTri f q ∧ Defines s f T ∧ Z.σ.below π Y ∧
      Z.σ.mass E + Z.σ.mass (sheaf R Unit (c • (polar X n).deg)) ≤ C * vol S n := by
  obtain ⟨C, C0, mass⟩ := exists_mass_le X R m s c
  refine ⟨(2 * b + 1) * C, fun {n} _ Z t T ⟨uses, few, short⟩ => ?_⟩
  have := uses.finite.fintype; have := one_le_vol (S := S) (NeZero.pos n); have := Z.small; have := pi_gt_three
  obtain ⟨E, f, t⟩ := IsTri.cocone (conditions n (Subtype.val : T.conds → _) (c • (polar X n).deg))
  obtain ⟨Y, q, u⟩ := IsTri.cone (f ≫ matrix _ (maps_constant T.out.transpose _))
  have room : 0 + c • (polar X n).deg - (m : ℤ) • (polar X n).deg ∈ e.cone := by rw [zero_add, ← sub_smul]; exact polar_mem (by omega)
  refine ⟨E, Y, _, q, u, Z.defines le T t, u.isExt.below₃ (t.isExt.below₁ (θ := 2 * π) (Z.narrow_free le).2.mono (Z.narrow _ (Z.regularSaturatedFrom₂.points room _)).2)
    (Z.narrow_free le).2.mono, ?_⟩
  have free (α : Type) [Fintype α] : Z.σ.mass (sheaf R α _) ≤ _ := mass Z _ (𝟙 (Free R α _)) (fun _ x => ⟨x, rfl⟩) (good_free' Z.regularSaturatedFrom₂.1 room)
  grw [Z.σ.isNorm.le_add t.isExt.inv, Z.σ.mass_shift, free, free, mass Z _ _ (Points.onto _) (Z.regularSaturatedFrom₂.points room _), few, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, short]
  simp; linarith

variable (X R) in
theorem eventually_close : ∀ᶠ m : ℕ in .atTop, ∀ (K : Bundle R S.width) (a : ℤ), m ≤ K.tw 1 + a → ∀ t b, ∀ ε > 0, ∀ᶠ x in slight, ∀ [NeZero x.1] (z : Place X R x.1) {L k j}
    (σ : Spread R L k j) {α : Type} [Fintype α] {T : Marked.Formula S.Spot R α}, Bounded T t b → (∀ i, k + L.ht i ≤ x.2) → (∀ i, j i ≤ if S.moving i then x.2 else 0) →
      Close (card L.N * (ε * z.vol x.1)) ((rows L.N (((z.kernel K).marked (S.units x.1) (a • (polar X x.1).deg)).val T)).map (σ.all α _))
        (((z.kernel K).markedOn L (S.units x.1) (a • (polar X x.1).deg + k • e.step)).val T) := by
  filter_upwards [eventually_steady X R] with m steady K a le t b ε ε0
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 ((b + b) * (t.card + 1) * card (K.cx.V 1))
  filter_upwards [steady t _ le δ δ0] with x steady _ z L k j σ α _ T ⟨uses, few, short⟩ near low
  have := one_le_vol (S := S) (NeZero.pos x.1)
  refine (σ.close (K := z.kernel K) (add_smul _ a (unitDeg X x.1) ▸ steady j low) near uses).mono ?_
  grw [few, short, Stage.vol, ← small.le]; simp; exact le_of_eq (by ring)

variable (X m) in
theorem eventually_dim (G : Rig R s θ l) (le : m ≤ c) (b : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ x : ℕ × ℕ in slight,
    ∀ [NeZero x.1] (Z : Setup X R x.1 m s) (z : Place X R x.1) {α : Type} [Fintype α] {A Y : FiniteComplexes X R} {l' : ℕ}
    {f : A ⟶ sheaf R α (c • (polar X x.1).deg)} {q : sheaf R α (c • (polar X x.1).deg) ⟶ Y} (M : Model (polar X x.1) m f m (m + (m + S.width)) l'), card α ≤ b → IsTri f q → Z.σ.Between (-0.1) (π / 6 - 0.1) A →
    Z.σ.above (-0.1) Y → ∀ (a : ℤ) (L : Layers X) (k : ℕ), 2 * S.width + 5 ≤ a ∧ a + l ≤ s.v → (∀ i, k + L.ht i ≤ x.2) →
      |rdim R (M.val ((z.kernel G.K).probe L) (a • (polar X x.1).deg + k • e.step)) - card L.N * rdim R (M.val (z.kernel G.K).plain (a • (polar X x.1).deg + 0 • e.step))| ≤
        card L.N * (ε * z.vol x.1) := by
  obtain ⟨C, C0, dim⟩ := exists_testObject_le X G.K (s.v + c)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 (b * C)
  filter_upwards [slight_poly (S.width + 1) δ0, slight_le] with x poly room _ Z z α _ A Y l' f q M few t mid high a L k ha near
  obtain ⟨p, zero, sum⟩ := Z.exists_poly (a := a) G z mid (by omega)
  have := z.vol_nonneg (n := x.1)
  have one (k) (h : k ≤ x.1) : p k = ((G.view z (.one X) k).rank a).r f := by rw [G.inj (L := .one X) (k := k) (a := a) Z z (fun _ => h) t high, sum (.one X) k fun _ => h]; simp
  rw [← (M.yields Z G z (near · |>.trans room)).1.rank, G.inj Z z (near · |>.trans room) t high, sum _ _ (near · |>.trans room), ← (M.gives Z G z (Nat.zero_le _)).rank, ← one 0 bot_le,
    ← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (poly p (b * (C * z.vol x.1)) zero (fun k h => ?_) _ (near i)).trans (by nlinarith))
  have y := (M.yields (a := a) (k := k) (L := .one X) Z G z fun _ => h).1
  grw [one k h, abs_of_nonneg (RankFn.nonneg ..), y.rank, realModuleDim_mono y.le, rdim_pi_univ_eq_sum, dim z (.one X) _ (a + c) k (by dsimp only [View.degree]; module) (by omega) fun _ => h, ← few]; simp

variable (R s m) in
structure ThreeBundles (l : ℕ) where
  src : Rig R s (-(π / 3)) l
  tgt : Rig R s (π / 3) l
  mid : Rig R s 0 0
  c : ℕ
  far : m + (m + S.width) + (S.width + 3 + 2) * (m + S.width) ≤ c
  high : m + S.width + 3 ≤ c
  wide : 4 * S.width + 2 * l + 12 ≤ s.v

end GaussianVarieties.Heart
