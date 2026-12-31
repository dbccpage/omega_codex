import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Tests.Filtration
open scoped ENNReal

variable {B : Ground} {P K ι : Type} [Limit.Divisors P] [OpField K] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b u : Deg H} {ε : ℝ≥0∞}

local notation "𝐡" => Tests.Space.polar H

theorem exists_finset_inf {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [IsLat K V] {N : ι → Submodule Kᵐᵒᵖ V} (sat : ∀ i, Saturated (N i)) (p : 0 < ε) : ∃ s : Finset ι, Rk (s.inf N) (⨅ i, N i) ≤ ε := by
  classical
  have fin (U : Submodule Kᵐᵒᵖ V) : Rk U ⊥ ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top ‹IsLat K V›.fg_top ⊥) (Rk.mono_left le_top)
  have key {ε : ℝ≥0∞} (p : ε ≠ 0) : ∃ s : Finset ι, ∀ t : Finset ι, Rk (s.inf N) (t.inf N) ≤ ε :=
    (iInf_lt_iff.1 (ENNReal.lt_add_right (a := ⨅ s : Finset ι, Rk (s.inf N) ⊥) (ne_top_of_le_ne_top (fin _) (iInf_le _ ∅)) p)).imp fun s l t =>
      ENNReal.le_of_add_le_add_right (fin (s.inf N ⊓ t.inf N)) (by
        rw [← Rk.self_inf, Rk.add_of_le inf_le_left bot_le, add_comm, ← Finset.inf_union]; exact l.le.trans (add_le_add (iInf_le _ _) le_rfl))
  choose s k using fun n : ℕ => key (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  refine (key p.ne').imp fun t l => (Rk.anti_right (le_iInf fun i => sat i (le_zero_iff.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => ?_)))).trans
    ((QuaternionForms.Global.rk_iInf (Y := fun n => ((Finset.range n).sup s).inf N) (fun _ => by rw [Finset.inf_eq_iInf]; exact .iInf fun i => .iInf fun _ => sat i)
      (fun _ _ l => Finset.inf_mono (Finset.sup_mono (Finset.range_mono l))) _).trans (iSup_le fun _ => l _))
  exact (Rk.mono (iInf_le_of_le (n + 1) (Finset.inf_mono (Finset.le_sup (Finset.self_mem_range_succ n)))) (by simp)).trans (k n {i})

theorem Rk_socle [Fintype ι] {n : Deg H → ℕ} (C : Weak.Cone K Y n) (p : Limit.IsConvex a.1) (q : Limit.IsConvex b.1) {x : ι → _} (m : ∀ j, x j ∈ Y.all.deg H (b - a)) :
    Rk (⨅ j, (C.module.act a b (x j)).hom.ker) ⊥ = .ofReal (Mx.rk (C.act a a 1) - Mx.rk (.of fun l : ι × _ => C.act a b (Y.all.value (x l.1)) l.2)) := by
  let M : Matrix _ _ K := .of fun l : ι × _ => C.act a b (Y.all.value (x l.1)) l.2
  have ker : ⨅ j, (C.module.act a b (x j)).hom.ker = (Mx.lin M ∘ₗ C.val p).ker := Submodule.ext fun v => (Submodule.mem_iInf _).trans <|
    .trans (forall_congr' fun j => by rw [C.act_eq (m j)]; exact (map_eq_zero_iff _ (C.val_injective q)).symm.trans ((C.val_step p q (value_mem (m j)) v).congr_left.trans funext_iff))
      (funext_iff.trans Prod.forall).symm
  have one : M * C.act a a 1 = M := Matrix.ext fun l => congrFun₂ ((C.mul p p q (Y.all.one_mem_sub a) (value_mem (m l.1))).trans (congrArg _ (mul_one _))) l.2
  rw [ENNReal.ofReal_sub _ (Mx.rk_nonneg _)]
  refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
  rw [ker, ← Mx.Rk_img M, ← Mx.Rk_img, ← C.range_val p, Rk.range_left (f := C.val p), Submodule.comap_bot, LinearMap.ker_eq_bot.2 (C.val_injective p), add_comm]
  nth_rw 1 [← one]
  rw [Mx.img_mul, ← C.range_val p, ← LinearMap.range_comp, Rk.range_left]; exact Rk.add_of_le le_top bot_le

namespace Inner
variable (R : Inner Y H A)

abbrev genericCone : Weak.Cone (Op A.L) Y R.n :=
  ⟨fun a b s => R.act a b fun _ => s, fun p q k l => R.add ⟨p, q, fun _ => k⟩ ⟨p, q, fun _ => l⟩, fun p q r k l => R.mul ⟨p, q, fun _ => k⟩ ⟨q, r, fun _ => l⟩⟩

variable {R} (h : B.SplitsAt tripleUltrafilter) (reg : R.genericCone.IsRegular) (c : B.Cell tripleUltrafilter)
include reg

theorem tendsto_socle [Fintype ι] (p : Limit.IsConvex a.1) (q : Limit.IsConvex b.1) {x : ι → _} (k : ∀ j, x j ∈ Y.all.deg H (b - a)) (z : (Y.all.axes H).NoZero (.range x)) :
    Tendsto (fun m => ParametrisedFamilies.gauge _ (⨅ j, ((R.module h c m).act a b (x j)).hom.ker) ⊥) (hyperfilter ℕ) (𝓝 0) := by
  have zero := Rk_socle R.genericCone p q k
  rw [← LinearMap.ker_pi, LinearMap.ker_eq_bot.2 (injective_of_noZero (fun n => reg.good (Summit.Near.ray_convex p n)) k z), Rk.eq_zero le_rfl] at zero
  refine zero ▸ (ENNReal.tendsto_ofReal ((h.tendsto_mat c (M := .of fun l : ι × _ => R.genericCone.act a b (Y.all.value (x l.1)) l.2)
    fun l => R.isLocal ⟨p, q, fun _ => value_mem (k l.1)⟩ l.2).const_sub _)).congr fun m => ?_
  rw [gauge_eq, Rk_socle _ p q k, ← (R.cone h c m).reach_eq p p (Y.all.one_mem_sub a), reach_one, R.dim_module h c m p, ← Weak.Action.rk_map R.hide (c.mat m _)]; rfl

theorem isWeak [Algebra ℚ (Op A.L)] (m) [Algebra ℚ (Op (c.Λ m).L)] (thick : R.IsThick) (p : R.Poles h) {κ : Robustness.Ranks.Kind (Y.all.deg H)} (cv : Limit.IsConvex u.1)
    (units : κ.U = {x | ∃ (g : Deg H) (s : Y.Ring), s ∈ Y.all.sec g ∧ IsUnit s ∧ Y.all.of g s = x}) (pole : ∀ z ∈ κ.unit, ∃ s, p.Mem z.g s ∧ Y.all.value z.x = s)
    (kill : ∀ {a : Deg H}, Limit.IsConvex a.1 → ∀ z ∈ κ.kill, Limit.IsConvex (a + z.g).1 → (R.module h c m).act a (a + z.g) z.x = 0) :
    Generic.IsWeak (Y.all.rich H) κ u (R.module h c m) :=
  have lat {a : Deg H} (p : Limit.IsConvex a.1) : IsLat (Op (c.Λ m).L) ((R.module h c m).obj a) :=
    have : IsLat (Op (c.Λ m).L) ((R.cone h c m).val p).range := .of_fg ((R.cone h c m).range_val p ▸ Mx.fg_img _)
    .of_equiv (LinearEquiv.ofInjective _ ((R.cone h c m).val_injective p))
  have fin {a : Deg H} (p : Limit.IsConvex a.1) : RamanujanBound.elen ((R.module h c m).obj a) ≠ ∞ := (Rk.map_eq ((R.cone h c m).val_injective p) ⊤ ⊥).symm.trans_ne (Rk.ne_top _ _)
  { finite := fin
    solid := fun p z => have := lat p; le_bot_iff.1 (saturated_bot ((gauge_eq ..).symm.trans z))
    compact := fun _ _ _ p q z => by have := lat p; simp only [gauge_eq]; exact exists_finset_inf (fun i => have := lat (q i); saturated_bot.comap _) z
    unit := by
      rintro a _ - z n rfl
      obtain ⟨s, k, e⟩ := pole z n
      rw [(R.cone h c m).act_eq (by rw [add_sub_cancel_left]; exact z.mem)]; simp only [e]; exact Poles.bijective c m k a
    kill := kill
    central := fun {θ} z => let ⟨s, k, n⟩ := Y.exists_central (Limit.Divisors.smul_mem z.le cv)
      ⟨⟨Y.all.of (θ • u) s, Subring.mem_center_iff.2 fun x => DirectSum.Decomposition.inductionOn (Y.all.deg H) (motive := (Commute · _)) (.zero_left _)
        (fun {g} x => by obtain ⟨t, m, e⟩ := exists_of x.2; rw [← e, commute_iff_eq, ← of_mul (g' := θ • u) m k rfl, ← of_mul (g := θ • u) k m (add_comm ..), Subring.mem_center_iff.1 s.2])
        (fun _ _ => .add_left) x⟩, units.ge ⟨θ • u, _, k, n, rfl⟩, of_mem ..⟩
    thick := fun {a ε} (p : Limit.IsConvex a.1) z => by
      obtain ⟨e, -, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 z
      replace pos := div_pos (ENNReal.ofReal_pos.1 pos) three_pos
      obtain ⟨γ, k, z⟩ := ((thick c a _ pos).and self_mem_nhdsWithin).exists
      obtain ⟨δ, o, chi⟩ := exists_chi_near (Y.all.cox H).toAmple ⟨_, GradedComplexes.fin_of_good (g := a) fun n => ⟨reg.good (Summit.Near.ray_convex p n), reg.finite _⟩⟩ a pos
      filter_upwards [eventually_slight u o, eventually_slight u z, self_mem_nhdsWithin] with θ x y (l : 0 < θ) s i mem
      have q : Limit.IsConvex (a + θ • u).1 := Limit.Divisors.add_mem p (Limit.Divisors.smul_mem l.le cv); have up := isConvex_add p (le_of_lt z) rfl
      have unit : IsUnit (Y.all.value s) := by obtain ⟨_, _, k, u, rfl⟩ := units.le i; rwa [value_of k]
      obtain ⟨s, n, rfl⟩ := exists_of mem
      have near := le_of_abs_le (chi _ x.1 x.2)
      rw [value_of n] at unit
      rw [GradedComplexes.chi_of_good (reg.good p), GradedComplexes.chi_of_good (reg.good q), ← dim, ← dim, ← reach_one, ← reach_one, Weak.Cone.reach_eq _ p p (Y.all.one_mem_sub _),
        Weak.Cone.reach_eq _ q q (Y.all.one_mem_sub _)] at near
      obtain ⟨t, v, w⟩ := Y.exists_central y.2
      replace v : t.1 ∈ Y.all.sec ↑(a + γ • 𝐡 - (a + θ • u)) := by rwa [add_sub_add_left_eq_sub]
      have J : Joins a (a + γ • 𝐡) fun _ => t.1 * s := ⟨p, up, fun _ => Y.all.mul_mem_sub (mem_step n a) v⟩
      specialize k m _ _ _ (.inl rfl) rfl J ((w.mul unit).map (Y.seq.comp (Pi.constRingHom ..)))
      rw [Robustness.Hodge.kernelCokernelLength₂, gauge_eq, gauge_eq, show Y.all.of (θ • u) s = Y.all.of (a + θ • u - a) s by rw [add_sub_cancel_left]]
      refine le_trans ((ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.2 ⟨Rk_row_ne_top (fin p) _ _, Rk_row_ne_top (fin q) _ _⟩) (by linarith)).2 (ENNReal.toReal_add_le.trans ?_)) le.le
      rw [ker_eq (fin p), coker_eq (fin q)]
      linarith [show Mx.rk (R.act (a + θ • u) (a + θ • u) 1) - Mx.rk (R.act a a 1) ≤ _ from near, R.dim_module h c m p, R.dim_module h c m q, R.dim_module h c m up, R.reach_module h c m J,
        reach_le_right (a := a) (s := t.1 * s) (fin up), reach_mul_le (fin p) (mem_step n a) v] }

end Inner

end FormsAsCovers.Summit.Prime
