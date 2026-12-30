import Gln.GaussianModel.Varieties.Heart.Cut.Formulas
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.CutImprovement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked MulOpposite
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α β γ V : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] {n m l k : ℕ} [NeZero n] {s : Scale S.width}
  {θ : ℝ} {a b b' c : ℤ} {A E Y : FiniteComplexes X R} {L : Layers X} {ρ : R →ₐ[Qbar] R} {g : X.G}
  [AddCommGroup V] [Module R V] [Module (Forms X R)ᵐᵒᵖ V] [SMulCommClass R (Forms X R)ᵐᵒᵖ V]

abbrev right (f : Forms X R) : Module.End R V := ⟨⟨(op f • ·), smul_add _⟩, fun _ _ => (smul_comm ..).symm⟩

def annihilated (m : Matrix β γ (Forms X R)) (A : Submodule R V) : Submodule R (β → V) := rows β A ⊓ ⨅ c, (∑ b, right (m b c) ∘ₗ LinearMap.proj (φ := fun _ => V) b).ker

instance (m : Matrix β γ (Forms X R)) (A : Submodule R V) [FinDim R A] : FinDim R (annihilated m A) := finDim_of_le inf_le_left

theorem Close.dim {V : Type} [AddCommGroup V] [Module R V] {A B : Submodule R V} [FinDim R A] [FinDim R B] {δ} (h : Close δ A B) : |rdim R A - rdim R B| ≤ δ :=
  abs_sub_le_iff.2 ⟨(sub_le_sub_left (realModuleDim_mono inf_le_right) _).trans h.1, (sub_le_sub_left (realModuleDim_mono inf_le_right) _).trans h.2⟩

instance instFinDimSubtypeMemSubmoduleBotForallInt {V : Type} [AddCommGroup V] [Module R V] : FinDim R ((⊥ : ℤ → Submodule R V) a) := inferInstanceAs (FinDim R (⊥ : Submodule R V))

instance (z : Place X R n) (K u) (T : Marked.Formula _ _ α) : FinDim R (((z.kernel K).marked u g).val T) := inferInstanceAs (FinDim R (Submodule.map ..))
instance (z : Place X R n) (K u) (T : Marked.Formula _ _ α) : FinDim R (((z.kernel K).markedOn L u g).val T) := inferInstanceAs (FinDim R (Submodule.map ..))

def whole {W : Conds S.Spot R α} (h : W.Finite) : Marked.Formula S.Spot R α := open Classical in ⟨W, h, 1⟩

@[simp] theorem val_whole (x : Marked R R S.Spot V) {W : Conds S.Spot R α} (h : W.Finite) : x.val (whole h) = x.sol W := by
  classical
  exact (congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun a => (x.form_apply ..).trans (by simp [whole, Matrix.one_apply, apply_ite, DFunLike.ite_apply]))).trans (map_id _)

namespace Model
variable {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) (K : Kernel X ρ)

theorem right_mem {x : R} {f d} (o : ∀ y, Commute x (ρ y)) (h : f ∈ X.deg d) : (M.val K.plain g).map (right (x ⊗ₜ f)) ≤ M.val K.plain (g + d) :=
  have comm (φ : R →ₐ[Qbar] R) (o : ∀ y, Commute x (φ y)) (u) : Commute (changeCoefficients φ X.A u) (x ⊗ₜ f) := u.inductionOn (fun _ _ => .tmul (o _).symm (.all ..)) (by simp +contextual)
  M.val_mem (u := right (x ⊗ₜ f)) ⟨fun u v => funext fun p => (comm (odd ρ) (fun _ => o _) u).right_comm (v p), K.mul_mem (comm _ fun _ => o _) (forms_tmul x (by simpa))⟩

theorem annihilated_le {j} (σ : Spread R L k j) (u : Matrix β γ (Forms X R)) {δ} {U} (le : U ≤ (M.val (K.probe L) (g + k • e.step)).comap (σ.all α _))
    (lead : Leads L.ht (LinearMap.proj · |>.compLeft _ |>.compLeft α) (M.val (K.probe L) (g + k • e.step)) fun i => M.val K.plain (g + (k + L.ht i) • e.step))
    (dim : ∀ i, rdim R (M.val K.plain (g + (k + L.ht i) • e.step)) ≤ rdim R (M.val K.plain (g + 0 • e.step)) + δ) :
    rdim R (annihilated u U) ≤ card L.N * (rdim R (annihilated u (M.val K.plain (g + 0 • e.step))) + card β * δ) := by
  let on {V} [AddCommGroup V] [Module R V] (x : Probe (formed X R) R V) : (β → α → K.ι → V) →ₗ[R] γ → α → K.ι → V :=
    .pi fun c => .pi fun a => .pi fun p => .proj c ∘ₗ x.mat u ∘ₗ (.proj p ∘ₗ LinearMap.proj (φ := fun _ => K.ι → V) a : _ →ₗ[R] V).compLeft β
  have ker (A) : annihilated u A = rows β A ⊓ (on (.self X R)).ker := by ext; simp [annihilated, on, funext_iff, Probe.mat_apply]
  have sum := ((lead.rows β).ker (c' := (LinearMap.proj · |>.compLeft _ |>.compLeft α |>.compLeft γ)) (f := on (L.inner R)) (f₀ := on (.self X R)) fun v i z =>
    funext₃ fun c a p => congrFun ((Probe.self X R).tri_move L.moves u (v · a p) i fun j l => congr(($(z j l) · a p))) c).rdim_le_sum_of_leads fun _ z => funext₃ fun b a p => funext fun i => congrFun₃ (z i) b a p
  rw [← realDim_map_eq₂ (g := (σ.all α _).compLeft β) fun _ _ => (map_eq_zero_iff _ (σ.all_inj _).comp_left).1]
  refine (realModuleDim_mono ?_).trans (sum.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul ..)))
  · rintro _ ⟨v, ⟨m, z⟩, rfl⟩
    refine ⟨fun b t => le (m b t), funext₃ fun c a p => .trans ?_ (congr(σ.J ($((mem_iInf _).1 z c) · a p)).trans (map_zero _))⟩
    simp [on, Probe.mat_apply, Spread.all, Spread.on, flipRows, ← σ.inner, ← map_sum σ.J, Finset.sum_fn]
  obtain ⟨x, mem, reg⟩ : ∃ x ∈ X.deg ((k + L.ht i) • e.step), x ∈ nonZeroDivisors X.A := ⟨_, SetLike.pow_mem_graded _ (mon_mem e 0 _), pow_mem (mon_regular ..) _⟩
  have inj : Function.Injective (right (V := α → K.ι → Forms X R) (1 ⊗ₜ x : Forms X R)) := (mul_form_inj reg).comp_left.comp_left
  have up := M.right_mem K (g := g + 0 • e.step) (x := 1) (by simp) mem
  rw [add_assoc, ← add_smul, zero_add] at up
  have le := exc_pi_univ_eq_sum (ι := β) (fun _ => M.val K.plain (g + (k + L.ht i) • e.step)) fun _ => (M.val K.plain (g + 0 • e.step)).map (right (1 ⊗ₜ x))
  rw [excess_of_ge₃ up, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1] at le
  replace le := (excess_mono₄ (inf_le_left (b := (on (.self X R)).ker)) le_rfl).trans le.le
  have : (on (.self X R)).ker.comap ((right (1 ⊗ₜ x)).compLeft β) = (on (.self X R)).ker := Submodule.ext fun v => by
    simp [on, funext_iff, Probe.mat_apply, mul_form_comm _ (u _ _), ← Finset.sum_mul, (mul_form_inj (R := R) reg).eq_iff' (zero_mul _)]
  grw [dim, exc, inf_assoc, inf_comm (LinearMap.ker _), realModuleDim_mono (inf_le_right (b := _ ⊓ (on (.self X R)).ker)), ← rows, ← rows, ← map_rows, map_inf_eq_map_inf_comap, this,
    realDim_map_le₂, ← ker (M.val _ (g + 0 • e.step))] at le
  simpa [add_comm] using le

end Model

theorem ThreeBundles.exists_cut (P : ThreeBundles R m s l) (Z : Setup X R n m s) (z : Place X R n) {W : Conds S.Spot R α} {T : Marked.Formula S.Spot R α} [Fintype W] [Fintype T.conds]
    (sub : Prod.map id T.out.mulVec '' W ⊆ T.conds) (ha : 2 * S.width + 5 ≤ a ∧ a + l ≤ s.v) :
    ∃ (A Y : _) (f : A ⟶ sheaf R α ((P.c : ℤ) • (polar X n).deg)) (q : _ ⟶ Y) (M : Model (polar X n) m f m (m + (m + S.width)) (S.width + 3)),
      IsTri f q ∧ Z.σ.Between (-0.1) (π / 6 - 0.1) A ∧ Z.σ.above (-0.1) Y ∧ f ≫ conditions n (Subtype.val : W → _) _ = 0 ∧ ∀ i ≤ l,
        exc (M.val (z.kernel P.mid.K).plain ((a + i) • (polar X n).deg + 0 • e.step)) ((P.mid.marked z (a + i + P.c)).val T) / 20 ≤
          2 * (rdim R (M.val (z.kernel P.src.K).plain (a • (polar X n).deg + 0 • e.step)) - rdim R ((P.src.marked z (a + P.c)).val T)) -
            (rdim R (M.val (z.kernel P.tgt.K).plain (a • (polar X n).deg + 0 • e.step)) - rdim R ((P.tgt.marked z (a + P.c)).val T)) := by
  have := Z.small; have := pi_gt_three; have c : (m : ℤ) ≤ P.c := by have := P.high; omega
  obtain ⟨E, u, t⟩ := IsTri.cocone (conditions n (Subtype.val : T.conds → _) ((P.c : ℤ) • (polar X n).deg))
  have d : Defines s _ T := Z.defines c T t
  obtain ⟨_, w⟩ := conditions_comp (n := n) (c := (P.c : ℤ) • (polar X n).deg) sub
  replace w := (Category.assoc ..).trans ((u ≫= w).trans ((t.zero_assoc _).trans zero_comp))
  generalize u ≫ matrix _ (maps_constant T.out.transpose _) = u at d w
  obtain ⟨A, Y, f, q, t, mid, high, zero, gain⟩ := exists_improve (τ := s.lines R) u (Z.narrow_free c).1.mono
  obtain ⟨M⟩ := nonempty_model (l := S.width + 3) (b := m) Z.good f le_rfl (mod_cast P.far) (Z.vanish mid.2.mono)
  refine ⟨A, Y, f, q, M, t, mid.mono, high.mono, zero _ (Z.narrow _ (Z.regularSaturatedFrom₂.points (by rw [zero_add, ← sub_smul]; exact polar_mem (by omega)) _)).1.mono w, fun i le => ?_⟩
  obtain ⟨_, v, t'⟩ := IsTri.cone u
  have near (i) : 0 + (Layers.one X).ht i ≤ n := n.zero_le
  rw [← (M.gives Z _ z n.zero_le).exc (d.gives P.mid z _) t', ← (M.gives Z _ z n.zero_le).rank, ← (M.gives Z _ z n.zero_le).rank, ← (d.gives _ z a).rank, ← (d.gives _ z a).rank,
    Rig.inj _ Z z near t high.mono, Rig.inj _ Z z near t high.mono, ← RankFn.r_id, ← RankFn.r_id]
  simp only [Rig.rank_eq, ← Finset.sum_sub_distrib, Finset.mul_sum, Fin.sum_univ_succ (n := 0), Fin.sum_univ_zero]
  simp only [RankFn.r_id, RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn]
  simp only [RankFn.comap_r]
  replace gain (i : Fin (l + 1)) := gain (z.lines (.one X) 0 (a + i.1)) (Z.turns z near (abs_le.2 (by omega))) v t'.zero
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ ⟨i, by omega⟩))
  · rw [show a + i + (0 : Fin 1).1 = a + i by simp]; linarith [gain ⟨i, by omega⟩]
  · linarith [(div_nonneg (RankFn.nonneg ..) (by simp)).trans (gain i)]

def Model.smooth {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) {j} (σ : Spread R L k j) (W : Conds S.Spot R α) (K : Kernel X ρ) (a : ℤ) :=
  rows L.N ((K.marked (S.units n) ((a + c) • (polar X n).deg)).sol W) ⊓ (M.val (K.probe L) (a • (polar X n).deg + k • e.step)).comap (σ.all α _)

instance {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) {j} (σ : Spread R L k j) (W) (z : Place X R n) (K) :
    FinDim R (M.smooth σ W (z.kernel K) a) := finDim_inf

theorem Model.close_smooth {f : A ⟶ sheaf R α (c • (polar X n).deg)} {l'} (M : Model (polar X n) m f m (m + (m + S.width)) l') (Z : Setup X R n m s) (G : Rig R s θ l) (z : Place X R n)
    {j δ} (σ : Spread R L k j) {W : Conds S.Spot R α} [Fintype W] (zero : f ≫ conditions n (Subtype.val : W → _) _ = 0) (near : ∀ i, k + L.ht i ≤ n)
    (close : Close δ ((rows L.N ((G.marked z (a + c)).sol W)).map (σ.all α _)) (((z.kernel G.K).markedOn L (S.units n) ((a + c) • (polar X n).deg + k • e.step)).sol W))
    (h : 2 * S.width + 5 ≤ a ∧ a ≤ s.v ∧ m ≤ c := by omega) :
    Close δ ((M.smooth σ W (z.kernel G.K) a).map (σ.all α _)) (M.val ((z.kernel G.K).probe L) (a • (polar X n).deg + k • e.step)) := by
  obtain ⟨E, u, t⟩ := IsTri.cocone (conditions n (Subtype.val : W → _) (c • (polar X n).deg))
  have le := (M.yields (a := a) Z G z near).1.exc (View.yields_sol Z.regularSaturatedFrom₂ (G.le 1) (Setup.room (by omega)) (RankFn.isExact _ t)) (RankFn.isExact _ t)
  rw [zero, RankFn.zero, View.degree, add_right_comm, ← add_smul] at le
  rw [smooth, ← map_inf_eq_map_inf_comap]
  refine ⟨(excess_eq_zero_of_le₂ inf_le_right).trans_le (excess_nonneg₅.trans close.1), excess_inf_le₃.trans ?_⟩
  grw [excess_eq_zero_of_le₂ le_rfl, excess_triangle₅ (((z.kernel G.K).markedOn L (S.units n) ((a + c) • (polar X n).deg + k • e.step)).sol W), close.2, ← le]; simp

theorem Local.mono {J V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {x : Marked R R J V} {y : Marked R R J W} [FinDim R x.top] {s t η η' g}
    (h : Local x y s η g) (l : t ⊆ s) (k : η ≤ η') : Local x y t η' g := ⟨h.1, (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insertNone.monotone l) fun _ _ _ => excess_nonneg₅).trans (h.2.trans k)⟩

theorem Local.val {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {x : Marked R R S.Spot V} {y : Marked R R S.Spot W} [FinDim R x.top] {t η g b}
    (h : Local x y t η g) {T : Marked.Formula S.Spot R α} (k : Bounded T t b) : exc ((x.val T).map (g.compLeft α)) (y.val T) ≤ (b + b) * η := by
  have : 0 ≤ x.loss y t g := Finset.sum_nonneg fun _ _ => excess_nonneg₅
  grw [Marked.val, ← map_comp, show g.compLeft α ∘ₗ x.mat T.out = y.mat T.out ∘ₗ g.compLeft _ from LinearMap.ext fun _ => funext fun _ => (h.1.form _).symm, map_comp, Marked.val,
    excess_map_le₄, h.1.exc_sol_le_card_mul_loss k.1, k.2.1, k.2.2, h.2]

theorem Spread.kosHom_eq {j} (σ : Spread R L k j) {ι} (U V : ℤ → Submodule R _) :
    kosHom (fun j => (((L.inner R).act (op (1 ⊗ₜ (polar X n).val j))).compLeft ι).compLeft α) (U · |>.map (σ.all α ι)) (V · |>.map (σ.all α ι)) a =
      kosHom (axis X α n ι · |>.compLeft _) U V a := kosHom_map (σ.all_inj _) (fun _ v => funext₂ fun a p => σ.inner _ (v · a p)) ..

set_option maxHeartbeats 800000 in
variable (X R) in
theorem eventually_improves : ∀ᶠ m : ℕ in .atTop, ∀ {s l} (P : ThreeBundles (S := S) R m s l) (a : ℤ), a = 2 * S.width + 7 → ∀ (b : ℕ) (t), ∀ ε > 0, ∃ s', ∃ η > 0, ∀ᶠ n : ℕ in .atTop,
    ∀ [NeZero n] (Z : Setup X R n m s) (z : Place X R n) (α : Type) [Fintype α] (W : Conds S.Spot R α) (T : Marked.Formula S.Spot R α), card α ≤ b → W.ncard ≤ b → W.Uses t →
    Prod.map id T.out.mulVec '' W ⊆ T.conds → ∃ (A : _) (f : A ⟶ sheaf R α ((P.c : ℤ) • (polar X n).deg))
      (M : Model (polar X n) m f m (m + (m + S.width)) (S.width + 3)) (L k j : _) (σ : Spread (X := X) R L k j), Nonempty L.N ∧
      letI B K (a : ℤ) := M.val (z.kernel K).plain (a • (polar X n).deg + 0 • e.step)
      letI U K := M.smooth σ W (z.kernel K)
      letI δ := card L.N * (ε * z.vol n)
      (∀ i ≤ l, exc (B P.mid.K (a + i)) ((P.mid.marked z (a + i + P.c)).val T) / 20 ≤
        2 * (rdim R (B P.src.K a) - rdim R ((P.src.marked z (a + P.c)).val T)) - (rdim R (B P.tgt.K a) - rdim R ((P.tgt.marked z (a + P.c)).val T))) ∧
      |rdim R (U P.src.K a) - card L.N * rdim R (B P.src.K a)| ≤ 2 * δ ∧ |rdim R (U P.tgt.K a) - card L.N * rdim R (B P.tgt.K a)| ≤ 2 * δ ∧
      (∀ i, a - 1 ≤ i → i ≤ a + l + S.width → kosHom (axis X α n _) (B P.mid.K) ⊥ i ≤ 0 ∧
        kosHom (axis X α n _ · |>.compLeft _) (U P.mid.K) ⊥ i ≤ 6 * card (Finset (Fin (S.width + 1))) * δ) ∧
      (∀ {β γ : Type} [Fintype β] (u : Matrix β γ (Forms X R)), ∀ i ≤ l,
        rdim R (annihilated u (U P.mid.K (a + i))) ≤ card L.N * (rdim R (annihilated u (B P.mid.K (a + i))) + card β * (ε * z.vol n))) ∧
      (∀ g, Local (P.src.marked z (a + P.c)) (P.tgt.marked z (a + P.c)) s' (η * z.vol n) g → exc ((U P.src.K a).map ((g.compLeft α).compLeft _)) (U P.tgt.K a) ≤ 4 * δ) ∧
      ∀ i ≤ l, ∀ g, Local (P.src.marked z (a + P.c)) (P.mid.marked z (a + i + P.c)) s' (η * z.vol n) g →
        exc ((U P.src.K a).map ((g.compLeft α).compLeft _)) (U P.mid.K (a + i)) ≤ 4 * δ := by
  filter_upwards [eventually_exists_spread_robust X R, eventually_close X R] with m robust close s l P a ha b t ε ε0
  have high := P.high; have wide := P.wide
  have c : (m : ℤ) ≤ P.c := by omega
  obtain ⟨C, C0, mass⟩ := exists_mass_le X R m s P.c
  obtain ⟨B, s₁, s₂, s₃, bB, CB⟩ := (P.src.small.and <| P.tgt.small.and <| P.mid.small.and <| (Filter.eventually_ge_atTop b).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * b * C))).exists
  replace close {θ l} (G : Rig R s θ l) := (Finset.Icc (0 : ℤ) s.v).eventually_all.2 fun a h => close G.K (a + P.c) (by have := G.le 1; simp at h; omega) t b ε ε0
  have facts {θ l} (G : Rig R s θ l) := (close G).and (eventually_dim X m G c b ε0)
  obtain ⟨s', η, η0, robust⟩ := robust s P.c c B 1 ε ε0 (slight_le.and <| (facts P.src).and <| (facts P.tgt).and (facts P.mid))
  obtain ⟨η', η1, small⟩ := exists_pos_mul_lt ε0 (b + b)
  clear facts close
  classical
  refine ⟨s' ∪ t, min η η', by positivity, ?_⟩
  filter_upwards [robust] with n ⟨L, k, j, d, top, ⟨(room : top ≤ n), f₁, f₂, f₃⟩, ht, hj, ne, robust⟩ _ Z z α _ W T few short uses sub
  obtain ⟨σ, robust⟩ := robust 0 one_pos
  replace ht i : k + 0 * d + d + L.ht i ≤ top := by simpa using ht i
  generalize k + 0 * d = k at *
  have ht' i : k + L.ht i ≤ top := by have := ht i; omega
  have near i := (ht' i).trans room
  have := uses.finite.fintype; have := T.finite.fintype; have := z.vol_nonneg (n := n); have := pi_gt_three
  obtain ⟨A, Y, f, q, M, tri, mid, above, zero, gain⟩ := P.exists_cut (a := a) Z z sub (by omega)
  replace mass : Z.σ.mass A ≤ B * vol S n := by
    have x := le_rk mid 0.5 0 fun t _ _ => by have := pi_gt_d2; arches (t - 0) 0
    have := one_le_vol (S := S) (NeZero.pos n)
    grw [← FormsAsCovers.Hall.Angles.dim_rankFn, ← FormsAsCovers.Hall.Angles.rank_of_above tri above, RankFn.le_tgt, FormsAsCovers.Hall.Angles.dim_rankFn, Z.σ.rk_le_mass,
      show Z.σ.mass (sheaf R α _) ≤ _ from mass Z _ (𝟙 _) (fun _ x => ⟨x, rfl⟩) (good_free' Z.regularSaturatedFrom₂.1 (by rw [zero_add, ← sub_smul]; exact polar_mem (by omega))), few] at x
    grw [← CB]; linarith
  let Near {θ l} (G : Rig R s θ l) (a : ℤ) := Close (card L.N * (ε * z.vol n)) ((M.smooth σ W (z.kernel G.K) a).map (σ.all α _))
    (M.val ((z.kernel G.K).probe L) (a • (polar X n).deg + k • e.step))
  have bounded : Bounded (whole uses.finite) t b := ⟨uses, few, short⟩
  have c₁ : Near P.src a := M.close_smooth Z _ z σ zero near (by simpa only [val_whole] using f₁.1 a (by simp; omega) z σ bounded ht' hj)
  have c₂ : Near P.tgt a := M.close_smooth Z _ z σ zero near (by simpa only [val_whole] using f₂.1 a (by simp; omega) z σ bounded ht' hj)
  have c₃ (i) (h : a - 1 ≤ i ∧ i ≤ s.v) : Near P.mid i := M.close_smooth Z _ z σ zero near (by simpa only [val_whole] using f₃.1 i (by simp; omega) z σ bounded ht' hj)
  replace f₁ := f₁.2 Z z M few tri mid above; replace f₂ := f₂.2 Z z M few tri mid above; replace f₃ := f₃.2 Z z M few tri mid above
  have dim {θ l} {G : Rig R s θ l} (h : Near G a) {x} (w : |rdim R (M.val ((z.kernel G.K).probe L) (a • (polar X n).deg + k • e.step)) - x| ≤ card L.N * (ε * z.vol n)) :
      |rdim R (M.smooth σ W (z.kernel G.K) a) - x| ≤ 2 * (card L.N * (ε * z.vol n)) := by
    rw [← realDim_map_eq₂ (g := σ.all α _) fun _ _ => (map_eq_zero_iff _ (σ.all_inj _)).1, two_mul]
    exact (abs_sub_le ..).trans (add_le_add h.dim w)
  have keeps {θ l} (G : Rig R s θ l) (i) (sm : G.Small B) (h : a ≤ i ∧ i ≤ s.v) {x}
      (p : |rdim R (M.val ((z.kernel G.K).probe L) (i • (polar X n).deg + k • e.step)) - x| ≤ card L.N * (ε * z.vol n))
      (q : |rdim R (M.val ((z.kernel G.K).probe L) (i • (polar X n).deg + (k + d) • e.step)) - x| ≤ card L.N * (ε * z.vol n))
      (g) (loc : Local (P.src.marked z (a + P.c)) (G.marked z (i + P.c)) (s' ∪ t) (min η η' * z.vol n) g) :
      exc ((M.smooth σ W (z.kernel P.src.K) a).map ((g.compLeft α).compLeft _)) (M.smooth σ W (z.kernel G.K) i) ≤ 4 * (card L.N * (ε * z.vol n)) := by
    have r := robust Z P.src G z s₁ sm (by omega) (few.trans bB) mass mid.2.mono (loc.mono Finset.subset_union_left (by grw [min_le_left]))
      (M.yields Z _ z near).1 (M.yields Z _ z near).1 (M.yields Z _ z (ht · |>.trans room)).1
    have v := (loc.mono Finset.subset_union_right le_rfl).val bounded
    grw [val_whole, val_whole, min_le_right, ← mul_assoc, small.le] at v
    refine excess_inf_le₃.trans ((add_le_add (b := card L.N * (ε * z.vol n)) ?_ (le_trans ?_ r)).trans (by linarith [abs_le.1 p, abs_le.1 q]))
    · grw [← v, ← excess_pi₂, ← rows, ← map_rows]; exact excess_mono₄ (map_mono inf_le_left) le_rfl
    · rw [← excess_map_eq_excess_comap, ← map_comp]; exact excess_mono₄ (map_mono (inf_le_inf_right _ (pi_mono fun _ _ => inf_le_left))) le_rfl
  have regular {L : Layers X} {k} (near : ∀ i, k + L.ht i ≤ n) (i) (p : a - 1 ≤ i) (q : i ≤ a + l + S.width) {U : ℤ → Submodule R (α → (P.mid.view z L k).Space)}
      (h : ∀ a, i ≤ a → a ≤ i + 2 → (P.mid.view z L k).Yields a f (U a)) :=
    (Z.kosHom_sub (a := i) (δ := 0) P.mid z near tri above (𝟙 _) mid.2.mono (by omega) fun a p q => ⟨h a p q, by rw [Category.id_comp, add_zero]⟩).trans_eq
      (by rw [mul_zero, mul_zero] : _ = (0 : ℝ))
  refine ⟨A, f, M, L, k, j, σ, ne, gain, dim c₁ (f₁ a L k (by omega) ht'), dim c₂ (f₂ a L k (by omega) ht'), fun i p q => ⟨?_, ?_⟩,
    fun u i _ => M.annihilated_le _ σ u inf_le_right (M.leads Z _ z near fun k h => Rig.inj (L := .one X) (k := k) _ Z z (fun _ => h) tri above) fun p => ?_,
    keeps _ a s₂ (by omega) (f₂ a L _ (by omega) ht') (f₂ a L _ (by omega) ht), fun i _ => keeps _ _ s₃ (by omega) (f₃ _ L _ (by omega) ht') (f₃ _ L _ (by omega) ht)⟩
  · rw [← P.mid.kosHom_once (k := 0) z]
    simpa only [Pi.bot_apply, Submodule.map_bot] using! regular (L := .one X) (k := 0) (fun _ => n.zero_le) i p q fun a _ _ => M.gives (a := a) Z _ z n.zero_le
  · rw [← σ.kosHom_eq]
    exact (kosHom_close _ (U' := fun a => M.val ((z.kernel P.mid.K).probe L) (a • (polar X n).deg + k • e.step)) (B' := ⊥) fun a _ _ =>
      ⟨c₃ a (by omega), by constructor <;> simp <;> positivity⟩).trans (add_le_of_nonpos_left (regular near i p q fun a _ _ => (M.yields (a := a) Z _ z near).1))
  have := (abs_le.1 (f₃ (a + i) (.one X) (k + L.ht p) (by omega) fun _ => ht' p)).2
  rw [← (M.yields (L := .one X) (k := k + L.ht p) Z _ z fun _ => near p).1.rank, (M.gives Z _ z (near p)).rank, Fintype.card_unique, Nat.cast_one] at this
  linarith

end GaussianVarieties.Heart
