import Gln.Motives.AbelianVarieties.Model.EmbeddedSystem
import Gln.Motives.AbelianVarieties.Model.Pushforward
import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.System.In
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Model MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd isEmb_smul)
open FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees (ht_emb)

variable {S : System} {W : Lin} [GaussianFoundations.World W] [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {G : ModelOverPrimes.Sites D}
  (I : S.In W) (ω : ModelOverPrimes.Site G) (Δ : ℝ) {Ω Ω' : Type}

def shares (Ω : Type) : Shares (S.L Ω) where
  ν p := ω.share Δ (rename I.sub p)
  mono b := (ω.shares Δ).mono fun M _ f m => by simpa [Function.comp_def] using b M _ (m.comp I.sub.monotone)
  add _ _ := (ω.shares Δ).add _ _
  var X := ((ω.shares Δ).var _).trans ((I.embed Ω).rk_eq X)

abbrev red : GaussianFoundations.Flag.Map (S.L Ω) (I.shares ω Δ Ω).Lat := (I.shares ω Δ Ω).sub

theorem len_eval (p : Formula (S.L Ω)) : GaussianFoundations.rk (p.eval (I.red ω Δ)) = ω.share Δ (rename I.sub p) :=
  Shares.len_eval _ p

theorem exists_embed (Ω) : ∃ e : GaussianFoundations.Flag.Map (I.shares ω Δ Ω).Lat (ω.Red Δ), GaussianFoundations.Flag.Map.IsEmb e ∧
    ∀ X, e (I.red ω Δ X) = ω.red Δ (I.sub X) :=
  let g := (ω.red Δ).comp (I.sub (Ω := Ω))
  Shares.exists_lift _ (g := fun X => ω.red Δ (I.sub X)) g.monotone g.top fun p => by rw [← eval_rename I.sub, ModelOverPrimes.Site.len_eval_red]; rfl

abbrev spaces : Spaces where
  L Ω := (I.shares ω Δ Ω).Lat
  map e := Shares.lift _ fun X => I.red ω Δ (S.map e X)
  inl Ω' := Shares.lift _ fun X => I.red ω Δ (S.inl Ω' X)
  chart q c := GaussianFoundations.Flag.map (S.chart q c) (I.red ω Δ)

def neutralSublattice₂ (Ω : Type) : CompleteSublattice (S.L Ω) :=
  have e := I.embed Ω
  let N := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.neutralSublattice W
  .ofClosed (I.sub ⁻¹' N) (by rw [Set.mem_preimage, I.sub.bot]; exact N.bot_mem) (by rw [Set.mem_preimage, I.sub.top]; exact N.top_mem)
    (fun _ _ a b => by rw [Set.mem_preimage, e.sup]; exact N.sup_mem a b)
    (fun _ _ a b => by rw [Set.mem_preimage, e.inf]; exact N.inf_mem a b) (N.isClosed.preimage I.sub.continuous)

theorem mem_neutrals {X : S.L Ω} : X ∈ I.neutralSublattice₂ Ω ↔ extendedHeight (I.sub X) = 0 := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.mem_neutrals

def Real (f : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω')) : Prop := GaussianFoundations.Flag.Map.IsEmb f ∧ ∃ φ, IsEmb φ ∧ ∀ X, I.sub (f X) = φ (I.sub X)

variable {I} in
theorem Real.ht {f : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω')} (h : I.Real f) (X) : extendedHeight (I.sub (f X)) = extendedHeight (I.sub X) := by
  obtain ⟨-, φ, a, e⟩ := h
  rw [e, ht_emb a]

section
variable [Finite Ω] [Nonempty Ω]

theorem real_map (e : Ω ≃ Ω') : I.Real (S.mapM e) := ⟨S.embed_map e, (I.iso e).elim fun f h => ⟨_, isEmb_smul f, h.2⟩⟩

variable (Ω Ω') [Finite Ω'] [Nonempty Ω']

theorem real_inl : I.Real (S.inlFlagMap₃ (Ω := Ω) Ω') :=
  ⟨S.embed_inl Ω Ω', let ⟨_, _, p, h, _⟩ := I.prod Ω Ω'; ⟨_, p.left, h⟩⟩

theorem real_inr : I.Real (S.inrFlagMap₃ (Ω := Ω') Ω) :=
  ⟨(GaussianFoundations.Flag.Map.IsEmb.comp (S.embed_map (.prodComm Ω' Ω)) (S.embed_inl Ω' Ω) :), let ⟨_, _, p, _, h⟩ := I.prod Ω Ω'; ⟨_, p.right, h⟩⟩

end

variable [Layers G]

theorem red_inf {X Y : S.L Ω} (x : X ∈ I.neutralSublattice₂ Ω) (y : Y ∈ I.neutralSublattice₂ Ω) :
    I.red ω Δ (X ⊓ Y) = I.red ω Δ X ⊓ I.red ω Δ Y := by
  have g := (I.shares ω Δ Ω).grade
  refine ((I.red ω Δ).inf_le X Y).eq_of_not_lt fun l => (GaussianFoundations.rk_strictMono l).ne' ?_
  refine (I.len_eval ω Δ (.inf (.var X) (.var Y))).trans ((Layers.neutral ω Δ (I.mem_neutrals.1 x) (I.mem_neutrals.1 y)).trans ?_)
  rw [g.rk_eq, ← (I.embed Ω).inf, (I.embed Ω).rk_eq]

theorem embed_red (Ω) : GaussianFoundations.Flag.Map.IsEmb ((I.red ω Δ).comp (valMap (I.neutralSublattice₂ Ω))) :=
  ⟨GaussianFoundations.Flag.Map.IsSpec.comp (Shares.grade _) (embed_val _).toIsSpec, fun X Y => I.red_inf ω Δ X.2 Y.2⟩

theorem flag_map_add_reduction {x y : S.Flag Ω} (a : ∀ t, x t ∈ I.neutralSublattice₂ Ω) (b : ∀ t, y t ∈ I.neutralSublattice₂ Ω) :
    GaussianFoundations.Flag.map (x + y) (I.red ω Δ) = (GaussianFoundations.Flag.map x (I.red ω Δ) + GaussianFoundations.Flag.map y (I.red ω Δ)) := by
  rw [← up_down _ a, ← up_down _ b, ← (embed_val _).map_add]
  simp only [GaussianFoundations.Flag.map_map]
  exact (I.embed_red ω Δ Ω).map_add _ _

variable {I} in
theorem Real.lift {f : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω')} (h : I.Real f) :
    (∃ k : GaussianFoundations.Flag.Map (I.shares ω Δ Ω).Lat (I.shares ω Δ Ω').Lat, k.IsEmb ∧ ⇑k = (I.shares ω Δ Ω).lift fun X => I.red ω Δ (f X)) ∧
      ∀ X, (I.shares ω Δ Ω).lift (fun X => I.red ω Δ (f X)) (I.red ω Δ X) = I.red ω Δ (f X) := by
  obtain ⟨-, φ, a, e⟩ := h
  refine Shares.lift_spec _ (g := fun X => I.red ω Δ (f X)) ((I.red ω Δ).comp f).monotone ((I.red ω Δ).comp f).top fun p => ?_
  rw [← eval_rename f, len_eval, rename_rename]
  simp only [e]
  rw [← rename_rename I.sub φ]
  exact Layers.emb ω Δ _ a

section
variable [Finite Ω] [Nonempty Ω]

def mapM (e : Ω ≃ Ω') : GaussianFoundations.Flag.Map (I.shares ω Δ Ω).Lat (I.shares ω Δ Ω').Lat :=
  ((I.real_map e).lift ω Δ).1.choose.copy ((I.spaces ω Δ).map e) ((I.real_map e).lift ω Δ).1.choose_spec.2
theorem coe_mapM (e : Ω ≃ Ω') : ⇑(I.mapM ω Δ e) = (I.spaces ω Δ).map e := rfl
theorem embed_map (e : Ω ≃ Ω') : (I.mapM ω Δ e).IsEmb := by
  rw [mapM, GaussianFoundations.Flag.Map.copy_eq]; exact ((I.real_map e).lift ω Δ).1.choose_spec.1
theorem map_red (e : Ω ≃ Ω') (X) : (I.spaces ω Δ).map e (I.red ω Δ X) = I.red ω Δ (S.map e X) := ((I.real_map e).lift ω Δ).2 X

variable [Finite Ω'] [Nonempty Ω']

section
variable (Ω Ω')
def inlFlagMap₂ : GaussianFoundations.Flag.Map (I.shares ω Δ Ω).Lat (I.shares ω Δ (Ω × Ω')).Lat :=
  ((I.real_inl Ω Ω').lift ω Δ).1.choose.copy ((I.spaces ω Δ).inl Ω') ((I.real_inl Ω Ω').lift ω Δ).1.choose_spec.2
def inrFlagMap₂ : GaussianFoundations.Flag.Map (I.shares ω Δ Ω').Lat (I.shares ω Δ (Ω × Ω')).Lat :=
  ((I.mapM ω Δ (.prodComm Ω' Ω)).comp (I.inlFlagMap₂ ω Δ Ω' Ω)).copy ((I.spaces ω Δ).inr Ω) rfl
theorem coe_inlFlagMap₂ : ⇑(I.inlFlagMap₂ ω Δ Ω Ω') = (I.spaces ω Δ).inl Ω' := rfl
theorem coe_inrFlagMap₂ : ⇑(I.inrFlagMap₂ ω Δ Ω Ω') = (I.spaces ω Δ).inr Ω := rfl
theorem embed_inl : (I.inlFlagMap₂ ω Δ Ω Ω').IsEmb := by
  rw [inlFlagMap₂, GaussianFoundations.Flag.Map.copy_eq]; exact ((I.real_inl Ω Ω').lift ω Δ).1.choose_spec.1
theorem embed_inr : (I.inrFlagMap₂ ω Δ Ω Ω').IsEmb := by
  rw [inrFlagMap₂, GaussianFoundations.Flag.Map.copy_eq]; exact (I.embed_map ω Δ (.prodComm Ω' Ω)).comp (I.embed_inl ω Δ Ω' Ω)
end

theorem inl_red (X : S.L Ω) : (I.spaces ω Δ).inl Ω' (I.red ω Δ X) = I.red ω Δ (S.inl Ω' X) := ((I.real_inl Ω Ω').lift ω Δ).2 X
theorem inr_red (Y : S.L Ω') : (I.spaces ω Δ).inr Ω (I.red ω Δ Y) = I.red ω Δ (S.inr Ω Y) := by
  rw [Spaces.inr, inl_red, map_red]; rfl

theorem len_inl_inf_inr {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)}
    (a : ∀ X : S.L Ω, I.sub (S.inl Ω' X) = φ (I.sub X)) (b : ∀ Y : S.L Ω', I.sub (S.inr Ω Y) = ψ (I.sub Y)) (p q : Formula _) :
    GaussianFoundations.rk ((I.spaces ω Δ).inl Ω' (p.eval (I.red ω Δ)) ⊓ (I.spaces ω Δ).inr Ω (q.eval (I.red ω Δ))) =
      ω.share Δ (.inf (rename φ (rename I.sub p)) (rename ψ (rename I.sub q))) := by
  have l := I.embed_inl ω Δ Ω Ω'
  have r := I.embed_inr ω Δ Ω Ω'
  rw [map_eval ((I.spaces ω Δ).inl Ω') l.inf l.sup, map_eval ((I.spaces ω Δ).inr Ω) r.inf r.sup, funext (I.inl_red ω Δ), funext (I.inr_red ω Δ)]
  simpa [Formula.eval, rename, a, b] using I.len_eval ω Δ (.inf (rename (S.inl Ω') p) (rename (S.inr Ω) q))

end

omit [Layers G] in
theorem map_map_red {f : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω')} {g : GaussianFoundations.Flag.Map (I.shares ω Δ Ω).Lat (I.shares ω Δ Ω').Lat} (hf : GaussianFoundations.Flag.Map.IsEmb f) (hg : GaussianFoundations.Flag.Map.IsEmb g)
    (e : ∀ X, g (I.red ω Δ X) = I.red ω Δ (f X)) (y) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y (I.red ω Δ)) g = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y f) (I.red ω Δ) :=
  GaussianFoundations.Flag.ext fun _ => e _

def system : System where
  toSpaces := I.spaces ω Δ
  total_eq Ω := (I.shares ω Δ Ω).grade.rk_top.trans (S.total_eq Ω)
  exists_map e := ⟨_, I.embed_map ω Δ e, rfl⟩
  map_refl := Shares.ext _ (I.embed_map ω Δ (.refl _)) GaussianFoundations.Flag.Map.IsEmb.id fun X => by rw [coe_mapM, map_red, S.map_refl]; rfl
  map_trans e f := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty
    exact Shares.ext _ (I.embed_map ω Δ (e.trans f)) (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_map ω Δ f) (I.embed_map ω Δ e)) fun X => by
      rw [GaussianFoundations.Flag.Map.comp_apply, coe_mapM, coe_mapM, coe_mapM, map_red, map_red, map_red, S.map_trans]
  exists_inl Ω Ω' _ _ _ _ := ⟨_, I.embed_inl ω Δ Ω Ω', rfl⟩
  map_inl e f := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty; have := Finite.of_equiv _ f; have := f.symm.nonempty
    exact Shares.ext _ (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_map ω Δ (e.prodCongr f)) (I.embed_inl ω Δ _ _)) (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_inl ω Δ _ _) (I.embed_map ω Δ e))
      fun X => by rw [GaussianFoundations.Flag.Map.comp_apply, GaussianFoundations.Flag.Map.comp_apply, coe_mapM, coe_mapM, coe_inlFlagMap₂, coe_inlFlagMap₂, inl_red, map_red, map_red, inl_red, S.map_inl]
  assoc := Shares.ext _ (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_map ω Δ (.prodAssoc _ _ _)) (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_inl ω Δ _ _) (I.embed_inl ω Δ _ _)))
    (I.embed_inl ω Δ _ _) fun X => by rw [GaussianFoundations.Flag.Map.comp_apply, GaussianFoundations.Flag.Map.comp_apply, coe_mapM, coe_inlFlagMap₂, coe_inlFlagMap₂, coe_inlFlagMap₂, inl_red, inl_red, map_red, inl_red, S.assoc]
  unit := Shares.ext _ (GaussianFoundations.Flag.Map.IsEmb.comp (I.embed_map ω Δ (.prodPUnit _)) (I.embed_inl ω Δ _ _)) GaussianFoundations.Flag.Map.IsEmb.id fun X => by
    rw [GaussianFoundations.Flag.Map.comp_apply, coe_mapM, coe_inlFlagMap₂, inl_red, map_red, S.unit]; rfl
  events {Ω ι} _ _ _ q h := by
    obtain ⟨ev, l, hom, c⟩ := S.events h
    have : IsProbabilityMeasure (gauss q) := by unfold gauss; infer_instance
    have m {A} := ev_mem (I.neutralSublattice₂ Ω) (A := A) l hom fun a t => c a t ▸ I.mem_neutrals.2 (I.clear a t h)
    have g := (I.shares ω Δ Ω).grade
    refine ⟨fun A => I.red ω Δ (ev A), fun A a => (g.rk_eq _).trans (l A a), fun A B a b => ⟨?_, ?_⟩,
      fun a t => congrArg (I.red ω Δ) (c a t)⟩
    · exact (congrArg _ (hom A B a b).1).trans ((I.embed_red ω Δ Ω).sup ⟨_, m a⟩ ⟨_, m b⟩)
    · exact (congrArg _ (hom A B a b).2).trans (I.red_inf ω Δ (m a) (m b))
  chart_congr h h' e := congrArg (GaussianFoundations.Flag.map · (I.red ω Δ)) (S.chart_congr h h' e)
  dist_read {Ω} _ _ q q' h h' := le_trans ((I.shares ω Δ Ω).grade.dist_map_le _ _) (S.dist_read h h')
  move_chart e q c h := (flagImage_eq_map _ (I.mapM ω Δ e)).trans <| (I.map_map_red ω Δ (S.embed_map e) (I.embed_map ω Δ e) (I.map_red ω Δ e) _).trans
    (congrArg (GaussianFoundations.Flag.map · (I.red ω Δ)) ((S.move_eq e _).symm.trans (S.move_chart e c h)))
  oplus_chart {Ω Ω' _ _} _ _ _ _ _ _ q q' c c' h h' := by
    have l := I.real_inl Ω Ω'
    have r := I.real_inr Ω Ω'
    refine (congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
      ((flagImage_eq_map _ (I.inlFlagMap₂ ω Δ Ω Ω')).trans (I.map_map_red ω Δ l.1 (I.embed_inl ω Δ Ω Ω') (I.inl_red ω Δ) _))
      ((flagImage_eq_map _ (I.inrFlagMap₂ ω Δ Ω Ω')).trans (I.map_map_red ω Δ r.1 (I.embed_inr ω Δ Ω Ω') (I.inr_red ω Δ) _))).trans
      ((I.flag_map_add_reduction ω Δ (fun t => ?_) fun t => ?_).symm.trans (congrArg (GaussianFoundations.Flag.map · (I.red ω Δ)) ((S.oplus_eq_map _ _).symm.trans (S.oplus_chart c c' h h'))))
    · rw [GaussianFoundations.Flag.map_apply, mem_neutrals, l.ht]; exact I.clear c t h
    · rw [GaussianFoundations.Flag.map_apply, mem_neutrals, r.ht]; exact I.clear c' t h'

def hom : S.Hom (I.system ω Δ) where
  sub := I.red ω Δ
  exists_sub _ _ _ := ⟨_, Shares.grade _, rfl⟩
  sub_map e X := (I.map_red ω Δ e X).symm
  sub_inl X := (I.inl_red ω Δ X).symm
  indep {Ω Ω'} _ _ _ _ X Y := by
    obtain ⟨φ, ψ, h, a, b⟩ := I.prod Ω Ω'
    have := (I.inrFlagMap₂ ω Δ Ω Ω').continuous
    refine (I.shares ω Δ Ω').dense.induction_on
      (p := fun Y => GaussianFoundations.rk ((I.spaces ω Δ).inl Ω' (I.red ω Δ X) ⊓ (I.spaces ω Δ).inr Ω Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y) Y
      (isClosed_eq (continuous_const.inf this).len (by fun_prop)) fun q => ?_
    rw [len_eval]
    exact (I.len_inl_inf_inr ω Δ a b (.var X) q).trans ((Layers.indep ω Δ _ _ h).trans (by rw [(I.embed Ω).rk_eq]))
  push_chart _ _ := flagImage_eq_map _ (I.red ω Δ)

theorem exact_zero (le : Δ ≤ 0) : (I.spaces ω Δ).Exact := fun {Ω Ω'} _ _ _ _ X Y => by
  obtain ⟨φ, ψ, h, a, b⟩ := I.prod Ω Ω'
  have l := (I.inlFlagMap₂ ω Δ Ω Ω').continuous
  have r := (I.inrFlagMap₂ ω Δ Ω Ω').continuous
  refine ((I.shares ω Δ Ω).dense.prodMap (I.shares ω Δ Ω').dense).induction_on
    (p := fun Z => GaussianFoundations.rk ((I.spaces ω Δ).inl Ω' Z.1 ⊓ (I.spaces ω Δ).inr Ω Z.2) = GaussianFoundations.rk Z.1 * GaussianFoundations.rk Z.2) (X, Y)
    (isClosed_eq (l.fst'.inf r.snd').len (by fun_prop)) fun ⟨p, q⟩ => ?_
  exact (I.len_inl_inf_inr ω Δ a b p q).trans ((Layers.exact_zero ω _ _ h le).trans
    (congrArg₂ (· * ·) (I.len_eval ω Δ p) (I.len_eval ω Δ q)).symm)

omit [Layers G] in
include I in
theorem exact : S.Exact := fun {Ω Ω'} _ _ _ _ X Y => by
  obtain ⟨φ, ψ, h, a, b⟩ := I.prod Ω Ω'
  have e {Ω} (X : S.L Ω) : GaussianFoundations.rk X = GaussianFoundations.rk (I.sub X) := ((I.embed Ω).rk_eq X).symm
  rw [e X, e Y, e, (I.embed _).inf, a, b, (FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.indep h).len_inf]

end ShtukaTheory.System.In
