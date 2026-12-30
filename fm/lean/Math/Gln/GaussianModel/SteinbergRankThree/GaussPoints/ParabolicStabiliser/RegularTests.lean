import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.FibreCellsPackings
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} (𝓢 : Setting 𝓜 x)

variable (x) in
def shift : G →* x.pairs := x.shift.comp G.toGt

theorem continuous_shift : Continuous (shift x) := .subtype_mk (continuous_const.prodMk continuous_subtype_val) _

abbrev Test := {t : 𝓢.F.Sub Unit × 𝓢.F.Sub Unit // 𝓢.Regular t.1 ∧ ∃ Y, 𝓢.const Y = t.2}

def shares : Set (Test 𝓢 → ℝ) := Set.Icc 0 1 ∩ {z | LipschitzWith 2 z}

def Share : Type := shares 𝓢

instance : TopologicalSpace (Share 𝓢) := inferInstanceAs (TopologicalSpace (shares 𝓢))

instance : T2Space (Share 𝓢) := inferInstanceAs (T2Space (shares 𝓢))

instance : CompactSpace (Share 𝓢) := isCompact_iff_compactSpace.1 (isCompact_Icc.inter_right (isClosed_setOfPred_lipschitzWith 2))

variable {𝓢} {y y' : CMPoint} {φ : x.pairs} {A A' : 𝓢.F.Sub Unit}

def Test.act (φ : x.pairs) (t : Test 𝓢) : Test 𝓢 := ⟨(𝓢.act φ t.1.1, 𝓢.act φ t.1.2), t.2.1.act φ,
  let ⟨_, e⟩ := t.2.2; let ⟨_, j⟩ := (Place.mem_pairs.1 φ.2).2; ⟨_, e ▸ (𝓢.act_const j _).symm⟩⟩

def Test.eval (t : Test 𝓢) : C(Share 𝓢, ℝ) := ⟨fun z => z.1 t, (continuous_apply t).comp continuous_subtype_val⟩

@[ext] theorem Share.ext {z w : Share 𝓢} (h : ∀ t : Test 𝓢, t.eval z = t.eval w) : z = w := Subtype.ext (funext h)

instance : MulAction x.pairs (Share 𝓢) where
  smul φ z := ⟨fun t => z.1 (t.act φ), ⟨fun t => z.2.1.1 (t.act φ), fun t => z.2.1.2 (t.act φ)⟩, .of_dist_le_mul fun a b =>
    (z.2.2.dist_le_mul ..).trans (by simp [Subtype.dist_eq, Prod.dist_eq, Test.act])⟩
  one_smul z := Share.ext fun t => congrArg z.1 (by simp [Test.act, Action.one_apply])
  mul_smul _ _ z := Share.ext fun t => congrArg z.1 (by simp [Test.act, Action.mul_apply])

theorem Test.eval_smul (t : Test 𝓢) (φ : x.pairs) (z) : t.eval (φ • z) = (t.act φ).eval z := rfl

instance : ContinuousSMul x.pairs (Share 𝓢) := by
  have a := continuous_prod_of_continuous_lipschitzWith (fun a : Test 𝓢 × Share 𝓢 => a.1.eval a.2) 2 (fun t => t.eval.continuous) fun z => z.2.2
  have b (t : Test 𝓢) : Continuous (t.act ·) := .subtype_mk ((𝓢.act.continuous _).prodMk (𝓢.act.continuous _)) _
  exact ⟨continuous_induced_rng.2 (continuous_pi fun t => (a.comp ((b t).prodMap continuous_id) :))⟩

instance : MulAction G (Share 𝓢) := .compHom _ (shift x)

instance : ContinuousSMul G (Share 𝓢) := MulAction.continuousSMul_compHom continuous_shift

theorem shift_smul (g : G) (z : Share 𝓢) : shift x g • z = g • z := rfl

def Share.of (z : 𝓢.B.Pt) : Share 𝓢 :=
  ⟨fun t => exc (z.x t.1.2) (z.x t.1.1), ⟨fun _ => exc_nonneg .., fun _ => (excess_le_rk₂ ..).trans (rk_le_one _)⟩, .of_le_add_mul _ fun a b => by
    have h := (z.x.excess_spec_le a.1.2 b.1.2).trans ((excess_le_dist₂ ..).trans (show _ ≤ dist a b from le_max_right ..))
    have k := (z.x.excess_spec_le b.1.1 a.1.1).trans ((excess_le_dist₂ ..).trans (dist_comm a b ▸ show _ ≤ dist b a from le_max_left ..))
    push_cast; linarith [excess_triangle₄ (z.x a.1.2) (z.x b.1.2) (z.x a.1.1), excess_triangle₄ (z.x b.1.2) (z.x b.1.1) (z.x a.1.1)]⟩

theorem Test.eval_of (t : Test 𝓢) (z) : t.eval (.of z) = z.type (t.1.1, 𝓢.B.c t.1.2) :=
  congrArg (exc · _) (z.const (𝓢.const_eq.ge (by simpa using t.2.2)))

theorem Test.eval_smul_of (t : Test 𝓢) (g : G) (z) : t.eval (g • .of z) = 𝓢.ρ.onType (G.toGt g) z.type (t.1.1, 𝓢.B.c t.1.2) :=
  (t.eval_smul (shift x g) _).trans (t.eval_of (z.move 𝓢.ρ (G.toGt g)))

instance : Zero (Share 𝓢) := ⟨0, ⟨le_rfl, zero_le_one⟩, LipschitzWith.const' 0⟩

variable (𝓢) in
open Classical in
def share (y : CMPoint) : Share 𝓢 := if x.Fixes y then .of (𝓢.cm y).toPt else 0

theorem share_eq (f : x.Fixes y) : share 𝓢 y = .of (𝓢.cm y).toPt := ite_eq_left f

theorem Test.eval_share (t : Test 𝓢) (f : x.Fixes y) : t.eval (share 𝓢 y) = (𝓢.cm y).type (t.1.1, 𝓢.B.c t.1.2) := by rw [share_eq f, eval_of]; rfl

theorem share_moves (m : W.Moves φ.1 y y') : φ • share 𝓢 y' = share 𝓢 y := Share.ext fun t => by
  rw [t.eval_smul]
  by_cases f : x.Fixes y
  · obtain ⟨Y, e⟩ := t.2.2
    obtain ⟨_, j⟩ := (Place.mem_pairs.1 φ.2).2
    have := t.2.1.type_moves f m j Y
    rw [← 𝓢.c_const, ← 𝓢.c_const, ← 𝓢.act_const j, e] at this
    rwa [Test.eval_share _ f, Test.eval_share _ (f.moves m)]
  · rw [share, share, ite_eq_right f, ite_eq_right fun h : x.Fixes y' => f (h.moves (φ := φ⁻¹) m.inv)]; rfl

theorem share_smul (g : G) (y) : share 𝓢 (G.toGt g • y) = g • share 𝓢 y := (share_moves (φ := shift x g) (Weil.moves_one (G.toGt g) y)).symm

theorem fixes_smul (f : x.Fixes y) (g : Gt) : x.Fixes (g • y) := f.moves (φ := (x.shift g)⁻¹) (Weil.moves_one g y).inv

theorem tendsto_share {l : Filter CMPoint} {ζ : 𝓢.B.Pt} (f : ∀ᶠ y in l, x.Fixes y) (t : Tendsto (fun y => (𝓢.cm y).type) l (𝓝 ζ.type)) :
    Tendsto (share 𝓢) l (𝓝 (.of ζ)) :=
  tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun e => by
    change Tendsto (fun y => e.eval (share 𝓢 y)) l (𝓝 (e.eval (.of ζ)))
    rw [e.eval_of]; exact (tendsto_pi_nhds.1 t _).congr' (f.mono fun _ f => (e.eval_share f).symm)

omit [Datum] in
theorem excess_eq_excess_ker_add {F : Lin} [Tensor F] (X Y : F.Sub Unit) :
    exc X Y = exc (Lin.Sub.ker (.fst + .snd)) (X.prod Y) + (rk X - rk (ker (.fst + .snd) : F.Sub (Unit ⊕ Unit))) := by
  have a : rk (X.prod Y ⊓ ker (.fst + .snd)) + rk ((X.prod Y).map (.fst + .snd)) = rk (X.prod Y) := Ranked.rank_exact ..
  rw [← Lin.Sub.sup_eq_map, rk_prod, inf_comm] at a
  rw [excess_eq_rank_sub_rank_inf₂ (Lin.Sub.ker _), exc]; linarith

omit [Datum] in
theorem rk_ker_sum (F : Lin) [Tensor F] : rk (ker (.fst + .snd) : F.Sub (Unit ⊕ Unit)) = 1 := by
  have := excess_eq_excess_ker_add (⊤ : F.Sub Unit) ⊤
  rw [excess_eq_zero₂.2 le_top, excess_eq_zero₂.2 (by simp [Lin.Sub.prod])] at this
  simp at this; linarith

theorem exists_excess_eq (a : 𝓢.Regular A) (b : 𝓢.Regular A') :
    ∃ D : C(Share 𝓢, ℝ), ∀ z : 𝓢.B.Pt, exc (z.x A) (z.x A') = D (.of z) := by
  obtain ⟨S, s, on⟩ := exists_on (A.prod A')
  obtain ⟨Φ, p, o⟩ : ∃ Φ : x.L.Sub ((Unit ⊕ Unit) ⊕ Unit), IsPacking Φ ∧ On Sᶜ Φ ∧ IsPacking (red (𝓢.incl Φ)) := by
    obtain ⟨Φ, p, c⟩ := exists_packing_red x.L (Unit ⊕ Unit)
    obtain ⟨g, -, o⟩ := exists_perm_off s (Class.top (On (L := x.L) _) (ι := Unit)) Φ
    exact ⟨_, p.perm g, o, by rw [← 𝓢.scales.res_red, red.map_perm]; exact (c.perm g).hom 𝓢.scales.res.toHom⟩
  have o' := 𝓢.const.on o.1
  have i : Indep (A.prod A') (𝓢.const Φ) := by sites
  let t : Test 𝓢 := ⟨(pack (𝓢.const Φ) (A.prod A'), 𝓢.const (pack Φ (ker (.fst + .snd)))), fun y f => by
    obtain ⟨Y, a⟩ := a y f
    obtain ⟨Y', b⟩ := b y f
    refine ⟨pack Φ (Y.prod Y'), fun Ω _ _ e ξ c k => ?_⟩
    have h : ξ (𝓢.const Φ) = e Φ := c.1 Φ
    rw [point_pack ξ (p.hom 𝓢.const.toHom) (h ▸ p.hom e.toHom) i, h, Lax.map_prod, a Ω e ξ c k, b Ω e ξ c k, Hom.map_pack, Lax.map_prod], _, rfl⟩
  refine ⟨2 * t.eval + .const _ (rk A - 1), fun z => ?_⟩
  have q : IsPacking (z.x (𝓢.const Φ)) := by rw [z.const (𝓢.const_eq.ge (by simp)), 𝓢.c_const]; exact o.2.hom z.j.toHom
  change _ = 2 * exc (z.x (𝓢.const (pack Φ _))) (z.x (pack _ _)) + (rk A - _)
  have k : On S (ker (.fst + .snd) : 𝓢.F.Sub (Unit ⊕ Unit)) := by in_class
  have e : z.x (ker (.fst + .snd) : 𝓢.F.Sub (Unit ⊕ Unit)) = Lin.Sub.ker (.fst + .snd) :=
    eq_of_le_of_rk_le ((z.x.comap_le _ _).trans_eq (congrArg _ z.x.map_bot)) (by rw [z.x.rk_eq, rk_ker_sum, rk_ker_sum])
  have on := z.x.on on
  have k := z.x.on k
  have o' := z.x.on o'
  rw [Hom.map_pack, show 𝓢.const (Lin.Sub.ker (.fst + .snd) : x.L.Sub (Unit ⊕ Unit)) = Lin.Sub.ker (.fst + .snd) by simp,
    point_pack z.x (p.hom 𝓢.const.toHom) q i, point_pack z.x (p.hom 𝓢.const.toHom) q (by sites), q.excess_pack_eq_div_card (by sites) (by sites), e,
    Lax.map_prod, excess_eq_excess_ker_add, rk_ker_sum, z.x.rk_eq]
  simp; ring

end SteinbergRankThree.Gauss.Parabolic
