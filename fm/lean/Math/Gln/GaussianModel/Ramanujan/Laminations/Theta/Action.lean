import Gln.GaussianModel.Ramanujan.Laminations.Theta.Atlas
import Gln.GaussianModel.Ramanujan.Laminations.Theta.SymbolAction
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Saturated
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Multiples
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Limit
import Gln.GaussianModel.Ramanujan.Laminations.Defs

noncomputable section

namespace RamanujanBound.Variety.Covering

open CategoryTheory GrMod Theta Filter Topology LeafTransversalData TensorProduct

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type}
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Map Y X} {D : LenCat K} {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p}

@[simps] def ColChart.e (c : C.ColChart 𝒞 f D) (B : 𝒞) : c.M ⟶ c.M := ⟨fun b => (c.S.obj b).e B, fun a b x => ((c.S.act a b x).comm B).symm⟩

omit [PerfectField k] [Algebra k K] [CharP k p] in
theorem _root_.RamanujanBound.Variety.Frames.theta_act {I : Ideal X.A} (F : X.Frames p I) (f : Map Y X) {D' : ℕ → LenCat K}
    (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹) {M : Y.Sheaf D} {ι : Type*} (s : Finset ι) (c : ι → K) (y : ι → Y.A) {a b : Y.G}
    (h : ∀ d, ∑ i ∈ s, c i • M.act (a + d) (b + d) (y i) = 0) : ∑ i ∈ s, c i • ((F.theta f T).obj M).act a b (y i) = 0 := by
  have : ∑ i ∈ s, c i • (F.family f T M).act a b (y i) = 0 := BddFamily.hom_ext fun n => by
    refine ((BddFamily.eval _ _ n).map_sum ..).trans ?_
    change ∑ i ∈ s, c i • (F.term f T M 0 n).act a b (y i) = 0
    refine System.hom_ext fun v => ?_
    simpa [Preadditive.sum_comp, Preadditive.comp_sum, -RootFrames.system_d] using
      System.π _ (M.map (T n).toFunctor) a v ≫= (T n).toFunctor.congr_map (h ((F.level n 0).system f).d)
  have := (NullSerreQuotient.Q _).congr_map this
  simp only [Functor.map_sum, Functor.map_smul, Functor.map_zero] at this
  exact this

namespace Lamination

variable (L : C.Lamination 𝒞 𝔽) (hD : D.Over 𝔽) (n : ℕ)

def sym := (L.symbols ((algebraMap k K).comp (iterateFrobeniusEquiv k p n).symm.toRingHom) D hD).some

def cats : LenCat K := (L.sym hD n).D'.rescale _ (inv_pos.2 (Frames.card_pos (p := p) n X.dim))

def rescale : LenFunctor K (L.sym hD n).D' (L.cats hD n) (((p : ℝ) ^ n) ^ X.dim)⁻¹ := LenCat.toRescale ..

def scale : LenFunctor K D (L.cats hD n) (((p : ℝ) ^ n) ^ X.dim)⁻¹ := (L.sym hD n).T.comp (L.rescale hD n) (one_mul _)

def op (W : Coloured 𝒞 D) : (L.sym hD n).R →+ ((L.scale hD n).obj W.obj ⟶ (L.scale hD n).obj W.obj) :=
  ((L.rescale hD n).toFunctor.mapAddHom.comp ((L.sym hD n).ρ W).toAddMonoidHom :)

theorem op_smul (W r) (c : k) : L.op hD n W (c ^ p ^ n • r) = algebraMap k K c • L.op hD n W r :=
  .trans ((L.rescale hD n).toFunctor.congr_map ((map_smulₛₗ ((L.sym hD n).ρ W) ..).trans
    (congrArg (algebraMap k K · • _) ((iterateFrobeniusEquiv k p n).symm_apply_apply c)))) ((L.rescale hD n).toFunctor.map_smul ..)

theorem op_col (W B) : L.op hD n W ((L.sym hD n).col B) = (L.scale hD n).map (W.e B) := (L.rescale hD n).toFunctor.congr_map ((L.sym hD n).ρ_col W B)

theorem op_map {γ : Γ} {W W' : Coloured 𝒞 D} {u} (h : W.IsMap γ W' u) (r) :
    L.op hD n W r ≫ (L.scale hD n).map u = (L.scale hD n).map u ≫ L.op hD n W' ((L.sym hD n).move γ r) :=
  ((L.rescale hD n).map_comp ..).symm.trans (((L.rescale hD n).toFunctor.congr_map ((L.sym hD n).natural r h)).trans ((L.rescale hD n).map_comp ..))

attribute [irreducible] sym cats rescale scale op

variable (c : C.ColChart 𝒞 f D) {c' : C.ColChart 𝒞 f D}

def endo (r : (L.sym hD n).R) : c.M.map (L.scale hD n).toFunctor ⟶ c.M.map (L.scale hD n).toFunctor where
  app b := L.op hD n (c.S.obj b) r
  comm a b x := .trans (congrArg _ (by simpa using L.op_map hD n (Coloured.Hom.isMap (𝟙 (c.S.obj b))) r))
    (L.op_map hD n (Coloured.Hom.isMap (c.S.act a b x)) r).symm

variable [IsNoetherianRing Y.A]

abbrev chart : RootChart (L.cats hD n) f (L.sym hD n).R C p n where
  P := c.P
  M := c.M.map (L.scale hD n).toFunctor
  carries := ⟨saturated_mod c.saturated _ _, fun m h =>
    smul_element_eq_zero (fun a b => ((L.scale hD n).toFunctor.congr_map (c.kills a b _ h)).trans (Functor.map_zero ..)) m⟩
  α.ρ := .mk' (fun r => (L.endo hD n c r).el.hom) fun r s => by rw [← modMap_add]; congr 2; exact hom_ext fun _ => map_add ..
  α.ρ_mem r := (L.endo hD n c r).el.map_mem
  α.ρ_smul a r m := by
    induction m using mod_induction with
    | add _ _ a b => simp only [map_add, smul_add, a, b]
    | of b w =>
      simp only [AddMonoidHom.mk'_apply, modMap_of]
      rw [← of_act _ _ (a := b) (b := b) (by simpa using f.map_mem (SetLike.algebraMap_mem_graded X.deg a)), ← ModuleCat.comp_apply, ← Functor.map_comp]
      congr 4
      change L.op hD n _ _ = L.op hD n _ r ≫ (L.scale hD n).map (c.S.act b b _).f
      simp [op_smul, c.scalar, -algebraMap_smul]
  comm _ r m := (modMap_op _ _ (L.endo hD n c r) m).symm

variable {c} in
theorem isMap {u} (h : c.IsMap c' u) : (L.chart hD n c).IsMap (L.sym hD n).σ (L.chart hD n c') ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map u) := by
  obtain ⟨γ, t, j, h⟩ := h
  refine ⟨γ, _, t, j, fun r m => ?_, (L.sym hD n).σ_shift γ⟩
  have : L.endo hD n c r ≫ (mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map u = (mapCoefficientsFunctor _ _).map u ≫ L.endo hD n c' _ := hom_ext fun b => L.op_map hD n (h b) r
  have := congr(modMap (FreydMitchellEmbedding _) $this)
  rw [modMap_comp, modMap_comp] at this
  exact congr($this m)

variable [X.Projective] {M N : Y.Sheaf D} (𝔄 : C.Atlas 𝒞 f M) {𝔅 : C.Atlas 𝒞 f N}

theorem exists_ops : ∃ O : RootOps f (p ^ n) (M.map (L.scale hD n).toFunctor) L.U (L.c.deg - L.deg),
    ∀ c j, 𝔄.Knows c j → O.Obeys (L.sym hD n).σ (L.chart hD n c) ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map j) := by
  refine (exists_rootOps (L.sym hD n).σ_mem (fun i => L.chart hD n (𝔄.chart i)) (fun i => (mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (𝔄.j i)) (𝔄.inj _)
    fun b m d h => 𝔄.lift _ b m d fun i i' u a e => h i i' _ (L.isMap hD n a) (by rw [← Functor.map_comp, e])).imp fun O o c j h => ?_
  have add (c : C.ColChart 𝒞 f D) (j j' : M ⟶ c.M) (u) (φ : roots f (p ^ n) (M.map (L.scale hD n).toFunctor)) (z : X.A) :
      letI v (j : M ⟶ c.M) := (L.chart hD n c).α.value c.P (push ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map j) φ).1 (z • (L.sym hD n).σ u)
      v (j + j') = v j + v j' := by
    refine .trans ?_ ((L.chart hD n c).α.add_value (IsSum.linear (Subtype.prop _)) (L.chart hD n c).carries (IsSum.linear (Subtype.prop _))
      ((Patch.has_of_mem ((L.sym hD n).σ_mem u)).smul z))
    beta_reduce; rw [Functor.map_add]; congr 1; ext x; exact congr($(modMap_add ..) _)
  induction h with
  | chart i => exact o i
  | comp _ h o => rw [Functor.map_comp]; exact o.comp (L.sym hD n).σ_mem (L.isMap hD n h)
  | @zero c =>
    refine fun u φ z => .trans ?_ (left_eq_add.1 (add_zero (0 : M ⟶ c.M) ▸ add c 0 0 u φ z :)).symm
    rw [Functor.map_zero]; exact congr($(modMap_zero ..) _)
  | add _ _ a b => exact fun u φ z => .trans (by rw [Functor.map_add]; exact congr($(modMap_add ..) _)) (congr($(a u φ z) + $(b u φ z)).trans (add ..).symm)

theorem value_colour {B : 𝒞} {t : X.A} {v} (h : t • L.e B - C.toGerms v ∈ C.vanish _ c.P.T (c.P.J.map (X.frobenius p n).ring)) {φ}
    (r : f.RootLinear (p ^ n) φ) (x : X.A) : (L.chart hD n c).α.value c.P φ (x • (L.sym hD n).σ.liftBaseChange X.A v) =
      ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (c.e B)).el (φ (L.c.val * t * x)) := by
  have fr : c.P.Frac p n ((L.sym hD n).σ.liftBaseChange X.A v) 1 (t • L.c.val ⊗ₜ (L.sym hD n).col B) := by
    have := neg_mem (bind_mem_vanish ((L.sym hD n).σ.liftBaseChange X.A) h)
    rw [map_sub, map_smul, bind_toGerms, (L.sym hD n).σ_e, neg_sub, ← map_smul] at this
    rwa [Patch.Frac, one_pow, one_smul]
  have := (L.chart hD n c).α.smul_value r (L.chart hD n c).carries (fun y => ⟨1, y.ideal.one_notMem, _, fr.smul x⟩) (fr.smul x)
  rw [map_one, one_smul, smul_tmul', smul_tmul', RootAction.word_tmul _ r] at this
  have e : L.endo hD n c ((L.sym hD n).col B) = (mapCoefficientsFunctor _ _).map (c.e B) := hom_ext fun _ => L.op_col ..
  rw [this, ← e, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm t]; rfl

variable [X.Integral] (F : X.Frames p C.I)

abbrev levels : Levels f L.U (L.c.deg - L.deg) p fun n => L.cats hD n where
  level n := (L.exists_ops hD n 𝔄).choose.level (F.level n) (saturated_mod 𝔄.saturated _ _)
  bdd g b := ⟨_, F.len_term f (L.scale hD) M g b⟩
  iso t b u ht h := by
    obtain ⟨W, lim, H⟩ := F.polarises.exists_complement ht
    have pow := tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
    have lim := (lim.comp pow).mul_const (len (M.obj (b + f.deg F.a)) +
      Module.finrank k (X.deg (F.a + F.a)) * len (M.obj (b + f.deg (F.a + F.a + F.a))))
    rw [zero_mul] at lim
    refine (squeeze_zero' (.of_forall fun _ => isoError_nonneg _) ?_ lim).mono_left Nat.hyperfilter_le_atTop
    filter_upwards [F.eventually t.deg, pow.eventually ((F.polarises.nsmul three_ne_zero).eventually_torsion X.O (-t.deg))] with n e z
    have a := (F.zero n).1
    refine (RootFrames.isoError_root (saturated_mod 𝔄.saturated _ _) (F.level n 0) (F.level n t.deg) (e.1.trans a.symm) (W (p ^ n)) (a ▸ (H _).1)
      (a ▸ (H _).2) (fun y m e => z y (by convert m using 2; rw [a]; module) ((Ideal.IsPrime.mem_or_mem_of_mul_eq_zero inferInstance e).resolve_left ht))
      (u n) fun w x => congr(($(h n w)).1 x)).trans_eq ?_
    rw [a, len_obj (L.scale hD n).toFunctor, len_obj (L.scale hD n).toFunctor]; simp; ring

def action : (words L.U (L.c.deg - L.deg) p).Action f ((F.theta f (L.scale hD)).obj M) := (L.levels hD 𝔄 F).action

variable {𝔄} in
theorem action_map {u : M ⟶ N} (h : 𝔄.IsHom 𝔅 u) (x m) :
    ((F.theta f (L.scale hD)).map u).el ((L.action hD 𝔄 F).ρ x m) = (L.action hD 𝔅 F).ρ x (((F.theta f (L.scale hD)).map u).el m) := by
  refine Levels.action_map (L := L.levels hD 𝔄 F) (L' := L.levels hD 𝔅 F) (φ := F.termMap f (L.scale hD) u 0) (fun n => ?_) x m
  refine RootOps.isHom _ _ _ _ _ _ fun v φ => roots_ext fun z => sub_eq_zero.1 (𝔅.inj _ _ fun i => ?_)
  have := (L.exists_ops hD n 𝔄).choose_spec _ _ (h i) v φ z
  rw [Functor.map_comp, Hom.el, modMap_comp] at this
  rw [map_sub, sub_eq_zero]
  refine this.trans (.trans ?_ ((L.exists_ops hD n 𝔅).choose_spec _ _ (.chart i) v _ z).symm)
  congr 1; ext x; exact congr($(modMap_comp ..) _)

theorem word_colour {B : 𝒞} {t : X.A} {v} (h : t • L.e B - C.toGerms v ∈ C.vanish _ c.P.T (c.P.J.map (X.frobenius p n).ring))
    (φ : roots f (p ^ n) (c.M.map (L.scale hD n).toFunctor)) :
    ((L.levels hD c.atlas F).level n).word v φ = root (L.c.val * t) (push ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (c.e B)) φ) := by
  refine roots_ext fun x => .trans ?_ (L.value_colour hD n c h (IsSum.linear φ.2) x)
  have O := (L.exists_ops hD n c.atlas).choose_spec c (𝟙 _) (.chart (𝔄 := c.atlas) ())
  rw [CategoryTheory.Functor.map_id] at O
  have E := O.word (L.sym hD n).σ_mem (F.level n) (saturated_mod c.atlas.saturated _ _) v φ x
  rwa [Hom.el, modMap_id, show push (𝟙 _) φ = φ from roots_ext (by simp)] at E

end Lamination

end RamanujanBound.Variety.Covering
