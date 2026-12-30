import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.HallCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwistChart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Quotient

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (spare)
open Weak (Invariant StrongHallCondition ample Rows)
open Robustness.Values (Bed)
open scoped ENNReal

variable {P K ι : Type} [Limit.Divisors P] [OpField K] [Fintype ι] [DecidableEq ι] {d : ℕ} {X : Model P d} {Y Z : X.Over} {H : (convex P).Convex} {a v : Deg H} {n : ι → Deg H → ℕ}

theorem Rk_split {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (f : V →ₗ[Kᵐᵒᵖ] W) (U) : Rk U ⊥ = Rk (.map f U) ⊥ + Rk (U ⊓ f.ker) ⊥ := by
  rw [Rk.map_bot, ← Rk.self_inf U f.ker, Rk.add_of_le inf_le_left bot_le]

theorem le_map_pi {k l : ι → ℕ} (T : ∀ i, (Fin (k i) → K) →ₗ[Kᵐᵒᵖ] Fin (l i) → K) (P : ∀ i, Submodule Kᵐᵒᵖ (Fin (k i) → K)) {t : ℝ≥0∞} {ω : ι → ℝ≥0∞}
    (each : ∀ i U, Invariant U → U ≤ P i → Rk U ⊥ * t ≤ Rk (U.map (T i)) ⊥ + ω i) (s : Finset ι) (U : Submodule Kᵐᵒᵖ (∀ i, Fin (k i) → K))
    (odd : ∀ g, ∀ v ∈ U, spare g • v ∈ U) (le : ∀ v ∈ U, ∀ i, v i ∈ P i ∧ (i ∉ s → v i = 0)) : Rk U ⊥ * t ≤ Rk (U.map (.piMap T)) ⊥ + ∑ i ∈ s, ω i := by
  induction s using Finset.cons_induction generalizing U with
  | empty => simp [Rk.eq_zero (show U ≤ ⊥ from fun v m => funext fun i => (le v m i).2 (by simp))]
  | cons i s _ ih =>
    rw [Rk_split (.proj i) U, Rk_split (.proj i) (U.map (.piMap T)), Finset.sum_cons, add_mul, add_add_add_comm]
    refine add_le_add ((each i (U.map (.proj i)) (fun g _ ⟨v, m, e⟩ => ⟨_, odd g v m, congrArg (spare g • ·) e⟩) fun _ ⟨v, m, e⟩ => e ▸ (le v m i).1).trans_eq (by
      rw [← Submodule.map_comp, ← Submodule.map_comp]; rfl)) ((ih (U ⊓ (LinearMap.proj i).ker) (fun g v m => ⟨odd g v m.1, (congrArg (spare g • ·) m.2).trans (smul_zero _)⟩)
        fun v m j => ⟨(le v m.1 j).1, fun n => if e : j = i then e ▸ m.2 else (le v m.1 j).2 (by simp [e, n])⟩).trans (add_le_add (Rk.mono_left ?_) le_rfl))
    rintro _ ⟨v, m, rfl⟩; exact ⟨⟨v, m.1, rfl⟩, (congrArg (T i) m.2).trans (map_zero _)⟩

abbrev piRows (R : ∀ i, Rows K (ample H) (n i) Y.all.sec) : Rows K (ample H) (fun a => Fintype.card (Σ i, Fin (n i a))) Y.all.sec :=
  ⟨fun a b s => diagOf (R · |>.act a b s), fun m k => by simp only [(R _).add m k, diagOf_add], fun g m k => by simp only [diagOf_mul, (R _).mul g m k],
    fun s k => Matrix.ext (diagOf_entry (· = 0) rfl fun i => congrFun₂ ((R i).off s k)), Y.all.one_mem_sub⟩

theorem firm_piRows {χ} {R : ∀ i, Rows Z.C (ample H) (n i) Y.all.sec} {ω : ι → ℝ} (odd : ∀ i j k, Lies (.range TestsBoundedBy.odd) ((R i).act a a 1 j k)) (pos : ∀ i, 0 ≤ ω i)
    (k : ∀ i, StrongHallCondition χ (R i) a v (ω i)) : StrongHallCondition χ (piRows R) a v (∑ i, ω i) := by
  refine ⟨fun s m u => by simpa only [Rows.dim, rk_diagOf, ← Finset.sum_add_distrib] using Finset.sum_le_sum fun i _ => (k i).unit s m u,
    (eventually_all.2 (k · |>.large)).mono fun _ k J _ s fixed m Ξ c => ?_⟩
  replace k i := (k i fixed m · c)
  have t0 := norm_nonneg (Free.comb (C := Z.C) (χ.hom <| Y.fn <| s ·) c)
  generalize ‖Free.comb (C := Z.C) (χ.hom <| Y.fn <| s ·) c‖ = t at k t0
  obtain ⟨T, e⟩ : ∃ T : ∀ i, Matrix _ _ Z.C, ∀ i, ∑ j, op (ev (c j)) • (R i).act a (a + v) (s j) = T i := ⟨_, fun _ => rfl⟩
  have sum : ∑ j, op (ev (c j)) • (piRows R).act a (a + v) (s j) = diagOf T := Matrix.ext fun p q => by
    simp only [← e, Matrix.sum_apply, Matrix.smul_apply, diagOf, submatrix_apply, blockDiagonal'_apply]; split <;> simp
  have one i : T i * (R i).act a a 1 = T i := by
    rw [← e, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => .trans (Matrix.ext fun p q => ?_) (congrArg _ ((R i).mul_one (Model.Over.mem_step (m j) a)))
    simp [mul_apply, Finset.sum_mul, mul_assoc, fun r => ((lies_ev (c j)).apart (odd i r q) disjoint_halves).commute.eq]
  have inj {k : ι → ℕ} : Function.Injective (flatten (K := Z.C) (k := k)) := fun v w e => funext₂ fun j r => by simpa only [flatten_apply] using congrFun e ((label k).symm ⟨j, r⟩)
  let U := (Mx.img ((piRows R).act a a 1 * Ξ.map od)).comap flatten
  have img : U.map flatten = _ := Submodule.map_comap_eq_of_surjective (fun v => ⟨fun j r => v ((label _).symm ⟨j, r⟩), funext fun r => congrArg v ((label _).symm_apply_apply r)⟩) _
  have inv : Invariant (Mx.img ((piRows R).act a a 1 * Ξ.map od)) := .img fun i j => (lying Z.C (.range TestsBoundedBy.odd)).sum_mem (t := .univ) fun l _ =>
    Subring.mul_mem _ (diagOf_entry (Lies _) (.of_fixed smul_zero) odd i l) (lies_range_odd_oddEmbedding (Ξ l j))
  have := le_map_pi (Mx.lin <| T ·) (fun i => Mx.img ((R i).act a a 1)) (t := .ofReal t) (ω := (.ofReal <| ω ·)) (fun i W odd le => ?_) .univ U (fun g v => inv g (flatten v)) fun v ⟨w, e⟩ i => ⟨?_, by simp⟩
  · rwa [← Rk.map_eq inj, ← Rk.map_eq inj (U.map _), ← Submodule.map_comp, show flatten ∘ₗ .piMap (Mx.lin <| T ·) = Mx.lin (diagOf T) ∘ₗ flatten from LinearMap.ext (mul_flatten T · |>.symm),
      Submodule.map_comp, img, ← Mx.img_mul, ← Matrix.mul_assoc, show diagOf T * (piRows R).act a a 1 = _ from (diagOf_mul ..).trans ((congrArg diagOf (funext one)).trans sum.symm),
      Submodule.map_bot, Submodule.map_bot, Mx.Rk_img, Mx.Rk_img, ← ENNReal.ofReal_mul' t0, ← ENNReal.ofReal_sum_of_nonneg fun i _ => pos i,
      ← ENNReal.ofReal_add (Mx.rk_nonneg _) (Fintype.sum_nonneg pos), ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) (Fintype.sum_nonneg pos))] at this
  · obtain ⟨Q, q⟩ := Weak.exists_odd_img (Rk.closed_closure _) odd.closure
    have rank {l} (M : Matrix (Fin l) _ Z.C) : Rk (W.map (Mx.lin M)) ⊥ = .ofReal (Mx.rk (M * Q.map od)) := by rw [← Mx.Rk_img, Mx.img_mul, q, Rk.map_bot, Rk.map_bot, Rk.closure_left]
    refine (mul_le_mul_left (Rk.mono_left (show W ≤ W.map (Mx.lin ((R i).act a a 1)) from fun v n => ⟨v, n, by
      obtain ⟨w, rfl⟩ := le n; exact (mulVec_mulVec ..).trans (congrArg (· *ᵥ w) ((R i).mul_one (Y.all.one_mem_sub a)))⟩)) _).trans ?_
    rw [rank, rank, ← ENNReal.ofReal_mul' t0, ← e]; exact (ENNReal.ofReal_le_ofReal (k i Q)).trans ENNReal.ofReal_add_le
  refine ⟨v i, congrFun (inj ((mul_flatten (fun i => (R i).act a a 1) v).symm.trans ?_)) i⟩
  rw [← e, Mx.lin_apply, mulVec_mulVec, ← Matrix.mul_assoc]; exact congrArg (fun M => (M * Ξ.map od) *ᵥ w) ((piRows R).mul_one (Y.all.one_mem_sub a))

abbrev piMod (M : ι → RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ) :=
  .mk' (fun a => .of _ (∀ i, (M i).obj a)) (fun a b x _ => ModuleCat.ofHom (.piMap fun i => ((M i).act a b x).hom))
    (fun a b x y _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)) (fun a _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp [RamanujanBound.GrMod.act_one]))
    fun a b c x y p q r => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congr($(Generic.act_comp (M i) p c _) (v i)))

variable (H) in
structure AmpleRowModule (𝕋 : Summit.Near.EvenSiteBaseChange Y) (χ : Change Y.C Y.Fn 𝕋.base.C 𝕋.base.Fn) where
  {n : Deg H → ℕ}
  R : Rows 𝕋.base.C (ample H) n Y.all.sec
  smul {a b : Deg H} {s : Y.Ring} (g : 𝔖) : s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s
  const (a : Deg H) (c) : R.act a a (Y.const c) = ev (𝕋.change.j (.mk late c)) • R.act a a 1
  firm {a : Deg H} {ω : ℝ} : ample H a → 0 < ω → ∃ δ > (0 : ℝ), ∀ x ∈ Set.Icc (-δ) δ, ∀ θ ∈ Set.Ioc 0 δ, StrongHallCondition χ R (a + x • (convex P).polar H) (θ • (convex P).polar H) ω

namespace AmpleRowModule
variable {𝕋 : Summit.Near.EvenSiteBaseChange Y} {χ : Change Y.C Y.Fn 𝕋.base.C 𝕋.base.Fn} (Γ : ι → AmpleRowModule H 𝕋 χ)

theorem hall {ω : ℝ} (pos : 0 ≤ ω) (k : ∀ i, StrongHallCondition χ (Γ i).R a v ω) : Robustness.Values.Hall (piRows (Γ · |>.R)) a v (Fintype.card ι * ω) := by
  simpa using (firm_piRows (fun i j k => by
    simpa using Weak.lies_of_spare Set.countable_empty fun g _ => congrFun₂ (((Γ i).smul g (Y.all.one_mem_sub a)).symm.trans (congrArg _ (smul_one g))) j k) (fun _ => pos) k).hall

theorem hall_mono {G n} {R : Rows K G n Y.all.sec} {ω ω'} (k : Robustness.Values.Hall (H := H) R a v ω) (l : ω ≤ ω') : Robustness.Values.Hall R a v ω' :=
  ⟨fun s m u => (k.unit s m u).trans (by gcongr), k.large.mono fun _ k _ _ _ f Ξ _ _ _ m p z => (k f Ξ m p z).imp fun _ => .imp_right (·.trans (by gcongr))⟩

abbrev sum : Bed H 𝕋 where
  R := piRows (Γ · |>.R)
  smul g m := (congrArg diagOf (funext (Γ · |>.smul g m))).trans (diagOf_map _ (smul_zero (spare g))).symm
  const a c := (congrArg diagOf (funext (Γ · |>.const a c))).trans (diagOf_map _ (mul_zero _)).symm
  hall a g ω p := by
    obtain ⟨ε, z, lt⟩ := exists_pos_mul_lt p (Fintype.card ι)
    choose δ pos k using fun i => (Γ i).firm g z
    obtain ⟨γ, l, q⟩ := ((eventually_all.2 fun i => Eventually.mono (Ioc_mem_nhdsGT (pos i)) fun _ => And.right).and self_mem_nhdsWithin).exists
    exact ⟨γ, q, fun x m θ n => hall_mono (hall Γ z.le fun i => k i x (Set.Icc_subset_Icc (neg_le_neg (l i)) (l i) m) θ ⟨n.1, n.2.trans (l i)⟩) lt.le⟩

theorem of {M : ι → RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {f : ∀ i a, (M i).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin ((Γ i).n a) → 𝕋.base.C} (k : ∀ i, (Γ i).R.IsRowMatrixModel (M i) (f i)) :
    (sum Γ).R.IsRowMatrixModel (piMod M) fun a => flatten ∘ₗ .piMap (f · a) := by
  refine ⟨fun {a} g => { ker := le_zero_iff.1 ?_, fix := fun v => (mul_flatten ..).trans (congrArg flatten (funext fun i => ((k i).shows g).fix (v i))), dense := le_zero_iff.1 ?_ },
    fun p q m v => by rw [RamanujanBound.GrMod.mk'_act (Tests.Filtration.of_mem ..)]; exact (mul_flatten ..).trans (congrArg flatten (funext fun i => (k i).comm p q m (v i)))⟩
  · refine (Rk.mono ?_ Submodule.pi_univ_bot.le).trans ((Rk.pi (fun i => (f i a).ker) fun _ => ⊥).trans (Finset.sum_eq_zero fun i _ => ((k i).shows g).ker)).le
    exact fun v e i _ => funext fun r => (flatten_apply (fun i => f i a (v i)) i r).symm.trans (congrFun e _)
  refine (Rk.mono ?_ ?_).trans ((Rk.map_le flatten ..).trans ((Rk.pi (fun i => Mx.img ((Γ i).R.act a a 1)) fun i => (f i a).range).trans (Finset.sum_eq_zero fun i _ => ((k i).shows g).dense)).le)
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, fun i _ => ⟨fun r => v ((label _).symm ⟨i, r⟩), rfl⟩, (mul_flatten (fun i => (Γ i).R.act a a 1) _).symm.trans
      (congrArg _ (funext fun r => congrArg v ((label _).symm_apply_apply r)))⟩
  rintro _ ⟨v, m, rfl⟩
  choose w e using fun i => m i trivial
  exact ⟨w, congrArg flatten (funext e)⟩

end AmpleRowModule

end FormsAsCovers.Summit.Prime.Strong
