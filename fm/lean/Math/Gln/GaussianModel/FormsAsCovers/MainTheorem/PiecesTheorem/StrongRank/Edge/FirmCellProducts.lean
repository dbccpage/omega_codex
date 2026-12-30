import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.NegligibleDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.BracketTestApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingPoles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open GaussianFoundations.Laurent QuaternionForms Filter Topology Summit.Prime.Strong
open Transport.Frame (gauge_eq)
open Tests.Filtration (of_mem)
open scoped ENNReal

variable {B : Ground} {P : Type} [Grand.Limit.Divisors P] {d N : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} (O : CellChoice f c) {a e : Deg H}

local notation "𝐡" => Tests.Space.polar H

variable (R) in
def Spans : Prop := ∀ (c : B.Cell tripleUltrafilter) (m) ⦃a g b : Deg H⦄, Nef g → Nef (a - d • g) → a + g = b → ∃ z : Fin (d + 1) → 𝕐.Ring, (∀ j, z j ∈ 𝕐.all.sec g) ∧
  ∃ w : _ → Matrix (Fin (R.n a)) (Fin (R.n a) × Fin (d + 1)) (Op (c.Λ m).L), Mx.rk (R.on c m b b 1) ≤ Mx.rk (∑ j, R.on c m a b (fun _ => z j) * w j)

theorem spans_of {𝓑} (k : R.IsLean 𝓑) : Spans R := fun c m _ g _ p q e => let ⟨z, divides, _⟩ := Prime.exists_rooted (Y := 𝕐) p
  ⟨(z ·), divides.mem, k.onto c m (δ := d • g) divides q p e (q.add (p.times d)).of⟩

theorem Spans.twist (k : Spans R) (cv : Nef e) : Spans (R.twist cv) := fun c m a _ _ p q eq => k c m (a := a + e) p (q.add cv).of (by rw [← eq]; module)

variable (R h) in
abbrev placed (m) := ((R.cone h c m).map (O.φ m)).module

theorem len_cone {K : Type} [OpField K] {n} (C : Weak.Cone K 𝕐 n) (p : Nef a) : Rk (⊤ : Submodule Kᵐᵒᵖ (C.module.obj a)) ⊥ = .ofReal (Mx.rk (C.act a a 1)) := by
  rw [← Rk.map_eq (C.val_injective p), Submodule.map_top, Submodule.map_bot, C.range_val, Mx.Rk_img]

variable (R c) in
theorem rk_one (h : B.SplitsAt tripleUltrafilter) (m) (p : Nef a) : Mx.rk (R.on c m a a 1) = R.length a := (Weak.Action.rk_map R.hide _).symm.trans
  ((ENNReal.toReal_ofReal (Mx.rk_nonneg _)).symm.trans ((congrArg ENNReal.toReal (len_cone (R.cone h c m) p)).symm.trans (R.dim_module h c m p)))

theorem len_placed (m) (p : Nef a) : Rk (⊤ : Submodule (O.𝕋 m).base.Cᵐᵒᵖ ((placed R h O m).obj a)) ⊥ = .ofReal (R.length a) := (len_cone _ p).trans <|
  congrArg ENNReal.ofReal ((Weak.Action.rk_map (O.φ m) ((R.cone h c m).act a a 1)).trans ((Weak.Action.rk_map R.hide (R.on c m a a 1)).trans (rk_one R c h m p)))

theorem img_le {K : Type} [OpField K] {n s} (C : Weak.Cone K 𝕐 n) (p : Nef a) (q : Nef e) (mem : s ∈ 𝕐.all.sec e) :
    Mx.img (C.act a (a + e) s) ≤ (C.module.act a (a + e) (𝕐.all.of e s)).hom.range.map (C.val (p.add q)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, eq⟩ := (C.range_val p).ge ⟨x, rfl⟩
  refine ⟨_, ⟨v, rfl⟩, (val_act C p (p.add q) (by rw [add_sub_cancel_left]; exact of_mem ..) v).trans ?_⟩
  rw [Tests.Filtration.value_of mem, eq]
  exact (Matrix.mulVec_mulVec ..).trans (congrArg (Matrix.mulVec · _) ((C.mul p p (p.add q) (𝕐.all.one_mem_sub a) (Model.Over.mem_step mem a)).trans (congrArg _ (mul_one s))))

theorem Spans.isLean (k : Spans R) (m) : IsLean (placed R h O m) := fun a g p q => by
  obtain ⟨z, mem, w, le⟩ := k c m p q rfl
  replace q : Nef a := (q.add (p.times d)).of
  let C := (R.cone h c m).map (O.φ m); let ψ := (O.φ m).comp R.hide
  refine ⟨(𝕐.all.of g <| z ·), fun _ => of_mem .., le_zero_iff.1 (ENNReal.le_of_add_le_add_right (C.ne_top (q.add p) (⨆ j, (C.module.act a _ (𝕐.all.of g (z j))).hom.range) ⊥) ?_)⟩
  grw [Rk.add_of_le le_top bot_le, len_placed O m (q.add p), ← rk_one R c h m (q.add p), le, zero_add, ← Weak.Action.rk_map ψ, ← Rk.map_eq (C.val_injective (q.add p)), Submodule.map_bot, ← Mx.Rk_img]
  refine Rk.mono_left ?_
  rintro _ ⟨x, rfl⟩
  rw [show (∑ j, R.on c m a (a + g) (fun _ => z j) * w j).map ψ = ∑ j, C.act a (a + g) (z j) * (w j).map ψ from (map_sum ψ.toAddMonoidHom.mapMatrix ..).trans (Finset.sum_congr rfl fun _ _ => Matrix.map_mul (f := ψ))]
  refine Set.mem_of_eq_of_mem (Matrix.sum_mulVec ..) (Submodule.sum_mem _ fun j _ => ?_)
  exact Submodule.map_mono (le_iSup _ j) (img_le C q p (mem j) ⟨((w j).map ψ).mulVec x, Matrix.mulVec_mulVec x (C.act a (a + g) (z j)) ((w j).map ψ)⟩)

variable (k : R.IsReady h f Θ)
include k

set_option maxHeartbeats 800000 in
theorem isFirm (spans : Spans R) : IsFirm Θ.Φ (placed R h O) Θ.D.𝒰 := by
  obtain ⟨⟨π, suit⟩, _, source⟩ := And.intro k.suit k.sound
  have pole (m) : IsPole (placed R h O m) Θ.Φ := ⟨Θ.form.cen, Θ.cvx, Θ.form.mem, fun _ _ p => ((O.weak (k.weak c) rfl).weak m).unit p Θ.form (.inl rfl)⟩
  rw [Θ.on.filter]
  refine ⟨⟨(source h).big, Θ.cvx, suit.pole.2⟩, spans.isLean O, (⟨pole ·⟩), fun {a ε} am pos => ?_, fun {a} v p => ?_⟩
  · obtain ⟨ω, -, ω0, less⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos pos.ne')
    obtain ⟨δ, δ0, (round : Nef (a - δ • 𝐡))⟩ := show Transport.IsAmple (𝕐.all.rich H) a from am
    rw [ENNReal.ofReal_pos] at ω0
    obtain ⟨t, (t0 : 0 < t), deep⟩ := (eventually_mem_nhdsWithin.and (suit.deep (h := δ • 𝐡) c ((Transport.IsAmple.polar (A := 𝕐.all.rich H)).smul δ0) round le_rfl 1 ω0)).exists
    filter_upwards [suit.thick c a ω ω0, Ioc_mem_nhdsGT (mul_pos t0 δ0)] with θ thick ⟨θ0, small⟩ j s mem unit
    filter_upwards [Nat.hyperfilter_le_atTop (deep.and ((tendsto_natCast_atTop_atTop.const_mul_atTop t0).eventually_ge_atTop j))] with m ⟨deep, late⟩
    have ca : Nef a := Weak.isConvex_of_ample am; have cb := ca.add (Nef.smul (a := 𝐡) H.2 θ); have cΦ : Nef Θ.Φ := Θ.cvx
    have ker {a g : Deg H} {s} (ca : Nef a) (cv : Nef g) (i : s ∈ 𝕐.all.sec g) : Rk ((placed R h O m).act a (a + g) (𝕐.all.of g s)).hom.ker ⊥ = .ofReal (R.length a - Mx.rk (R.on c m a (a + g) fun _ => s)) := by
      have := (Weak.Cone.ker_map (R.cone h c m) (O.φ m) ca (ca.add cv) (of_mem _ s)).trans (Yoneda.Sites.module_ker h c m ⟨ca, ca.add cv, fun _ => Model.Over.mem_step i _⟩)
      rwa [add_sub_cancel_left] at this
    have le : (θ • 𝐡 + j • Θ.Φ).1 ≤ (t • (δ • 𝐡 + (1 * (m + 1)) • Θ.Φ)).1 := by
      simp only [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      exact add_le_add (smul_le_smul_of_nonneg_right small (source h).big.nonneg) (smul_le_smul_of_nonneg_right (late.trans (by gcongr; omega)) suit.pole.2)
    specialize deep _ rfl s (𝕐.sec_le le mem) unit
    rw [one_smul, show δ • 𝐡 + (1 * (m + 1)) • Θ.Φ + (a - δ • 𝐡) = a + (1 * (m + 1)) • Θ.Φ by module] at deep
    have first : Rk ((placed R h O m).act a (a + (θ • 𝐡 + j • Θ.Φ)) (𝕐.all.of (θ • 𝐡 + j • Θ.Φ) s)).hom.ker ⊥ ≤ ε / 2 := by
      have p := (pole m).nsmul (1 * (m + 1))
      grw [← less, ← sub_le_iff_le_add'.2 deep, ← ker (ca.add (cΦ.times _)) (((Nef.smul (a := 𝐡) H.2 δ).add (cΦ.times _)).smul t) (𝕐.sec_le le mem), ← Rk.map_eq (p.bij ca rfl).1]
      generalize t • (δ • 𝐡 + (1 * (m + 1)) • Θ.Φ) = u, θ • 𝐡 + j • Θ.Φ = g at le mem
      refine Rk.mono (Submodule.map_le_iff_le_comap.2 ?_) bot_le
      rw [← LinearMap.ker_comp, ← act_mul p.mem rfl, Subring.mem_center_iff.1 p.s.2, show 𝕐.all.of u s = _ from (congrArg _ (one_mul s).symm).trans
        (Tests.Filtration.of_mul (g := u - g) (𝕐.all.one (sub_nonneg.2 le)) mem (sub_add_cancel ..)), ← mul_assoc, act_mul (of_mem g s) rfl]
      exact LinearMap.ker_le_ker_comp ..
    specialize thick m a _ 1 (.inl rfl) rfl ⟨ca, cb, fun _ => Model.Over.mem_step (𝕐.all.one ((source h).big.smul θ0).nonneg) _⟩ (by rw [map_one]; exact isUnit_one)
    have few : Mx.rk (R.on c m a (a + θ • 𝐡) 1) ≤ R.length a := by
      have := R.on_mul h c m (Yoneda.Sites.joins_one 𝕐 ca ca le_rfl) (Yoneda.Sites.joins_one 𝕐 ca cb (le_add_of_nonneg_right ((source h).big.smul θ0).nonneg))
      rw [mul_one] at this; rw [← rk_one R c h m ca, ← this]; exact Mx.rk_mul_le_right ..
    refine ⟨first.trans ENNReal.half_le_self, ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := R.length a)) ?_⟩
    have sum := balance (U := (⊥ : Generic.Part (placed R h O m))) (a := a) (of_mem (θ • 𝐡 + j • Θ.Φ) s) rfl
    have same := ((pole m).nsmul j).length_obj_eq_of_isPole cb (add_assoc ..)
    simp only [Generic.elen_eq_top_bot, gauge_eq] at same
    erw [cokernelRank, sup_bot_eq, same, len_placed O m ca, len_placed O m cb] at sum
    grw [sum, show kern _ _ _ _ _ ≤ _ from first, show R.length (a + θ • 𝐡) ≤ ω + R.length a by linarith only [thick, few], ENNReal.ofReal_add_le, less, ← add_assoc, ENNReal.add_halves]
  obtain ⟨j, -, far⟩ := (tendsto_natCast_atTop_atTop.eventually (Transport.IsAmple.eventually (A := 𝕐.all.rich H) (h := Θ.𝔹.h) Θ.ample.1 v)).exists
  have q := p.add (Inner.Folding.Term.nef Θ j); have deg (i) := SetLike.pow_mem_graded j (Θ.𝔹.mem i)
  refine ⟨j • Θ.𝔹.h, _, by rwa [Nat.cast_smul_eq_nsmul] at far, deg, ?_⟩
  rw [← add_sub_cancel_left a (j • Θ.𝔹.h)] at deg
  exact (Inner.tendsto_socle h suit.regular c p q deg (Θ.zero j)).congr fun m => (gauge_eq ..).trans ((R.cone h c m).socle_map (O.φ m) p q deg).symm

theorem uniform (cv : Nef e) (pos : 0 ≤ e.1) (K) : Robustness.Values.IsUniform Θ.D.𝒰 (Θ.D.h + fun _ => e) K (Inner.bed O h k.sound) := by
  obtain ⟨_, R', _, π, s, S, len⟩ := k.source
  have am := (Weak.ample H).add Θ.ample.1 cv
  have eq (m) : (Θ.D.h + fun _ => e : ℕ → Deg H) m = Θ.𝔹.h + e + (N * Θ.β * (m + 1)) • Θ.Φ := by rw [Pi.add_apply, Θ.on.degree, mul_assoc, add_right_comm]
  obtain ⟨V, l⟩ := s.bounded (g := 0) (Weak.isConvex_of_ample am) .zero K
  refine S.isUniform (V := V) O h (fun m => ⟨(Weak.ample H).add (Θ.D.ample m) cv, Θ.ample.2.imp fun _ => .imp_right fun l =>
      eq m ▸ le_add_of_le_of_nonneg (le_add_of_le_of_nonneg l pos) (nsmul_nonneg s.pole.2 _)⟩)
    (.of_forall fun m x i => by have := l (N * Θ.β * (m + 1)) x ⟨one_half_pos.le.trans i.1, i.2⟩; rw [len]; rwa [add_zero, ← eq] at this)
    fun ω p => (s.uniform (g := 0) O.V.cell am .zero K (N * Θ.β) p).mono fun θ k => ?_
  rw [Θ.on.filter]; filter_upwards [Nat.hyperfilter_le_atTop k] with m k x i
  have := k x i _ (eq m); rw [len, len]; rwa [add_zero] at this

end FormsAsCovers.Summit.Prime.Rays.Edge
