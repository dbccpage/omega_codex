import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductOverField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound MulOpposite
open Transport.Frame (rowsOf irreg)

variable {G B S K J ι : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [OpField K]
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a : G} {𝒮 : Sites 𝒜}

variable (γ : 𝔖)

abbrev again : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) ⥤ GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) := GrMod.mapCoefficientsFunctor _ (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 K γ⁻¹).op)

variable (M) in
def before (a) : ((again γ).obj M).obj a ≃+ M.obj a := .refl _

theorem Rk_again {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (e : V ≃+ W) {U T : Submodule Kᵐᵒᵖ V} {U' T' : Submodule Kᵐᵒᵖ W}
    (smul : ∀ (c : K) v, e (op c • v) = op (γ⁻¹ • c) • e v := by exact fun _ _ => rfl) (u : ∀ x, e x ∈ U' ↔ x ∈ U := by exact fun _ => .rfl)
    (v : ∀ x, e x ∈ T' ↔ x ∈ T := by exact fun _ => .rfl) : Rk U T = Rk U' T' := (Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 K γ⁻¹) e smul u v).symm

variable (u : J → B) (c : J → K)

variable (M a) in
def OnField : Prop := ∃ (n : ℕ) (ι : M.obj a →ₗ[Kᵐᵒᵖ] Fin n → K), Summit.Model.IsEven (fun j => M.act a a (u j)) c ι

theorem onField_again : OnField ((again γ).obj M) a u c ↔
    ∃ (α : Type) (_ : Fintype α) (ι : M.obj a →ₗ[Kᵐᵒᵖ] α → K), Rk ι.ker ⊥ = 0 ∧ ∀ k v j, ι (M.act a a (u k) v) j = γ⁻¹ • ev (c k) * ι v j := by
  have act s v : before M γ a (((again γ).obj M).act a a s v) = M.act a a s (before M γ a v) := rfl
  have smul (c : K) v : before M γ a (op c • v) = op (γ⁻¹ • c) • before M γ a v := rfl
  revert act smul
  generalize before M γ a = e; revert e
  generalize (again γ).obj M = N
  refine fun e act smul => ⟨fun ⟨n, ι, z, h⟩ => ?_, fun ⟨α, _, ι, z, h⟩ => ?_⟩
  · refine ⟨Fin n, inferInstance, ⟨⟨fun v => γ⁻¹ • ι (e.symm v), by simp⟩, op_surjective.forall.2 <| (MulAction.surjective γ⁻¹).forall.2 fun c => e.surjective.forall.2 fun v => ?_⟩,
      (Rk_again γ e smul (by simp [smul_eq_zero_iff_eq]) (by simp)).symm.trans z, fun k => e.surjective.forall.2 fun v j => ?_⟩
    · dsimp only; rw [← smul, e.symm_apply_apply]; ext; simp
    · simpa [← act] using congrArg (γ⁻¹ • · j) (h k v)
  · have i := (Fintype.equivFin α).symm
    exact ⟨_, ⟨⟨fun v j => γ • ι (e v) (i j), by simp [Pi.add_def]⟩, op_surjective.forall.2 fun c v => funext fun j => by simp [smul]⟩,
      (Rk_again γ e smul (by simp [funext_iff, i.surjective.forall, smul_eq_zero_iff_eq]) (by simp)).trans z, fun c v => funext fun j => by simp [act, h]⟩

theorem elength_regroup : elen (((again γ).obj M).obj a) = elen (M.obj a) := Rk_again γ (before M γ a)

theorem off_again (f : M ⟶ N) : Rk (((again γ).map f).app a).hom.ker ⊥ = Rk (f.app a).hom.ker ⊥ ∧ Rk ⊤ (((again γ).map f).app a).hom.range = Rk ⊤ (f.app a).hom.range :=
  ⟨Rk_again γ (before ..), Rk_again γ (before ..)⟩

variable (𝔸) in
theorem areLayers (onto : Function.Surjective c) (even : ∀ j, ∃ k, 𝒮.map (u j) = u k ∧ γ • ev (c k) = ev (c j) ∧ u j ∈ 𝒜 0) :
    AreLayers 𝔸 𝒮.toMoves fun k M a => OnField ((again (γ ^ k)).obj M) a u c where
  sub f z := fun ⟨n, _, h⟩ => ⟨n, _, h.sub ((off_again _ f).1.trans z) fun j v => congr($(((again _).map f).comm _ _ (u j)) v)⟩
  quot {k _ N a} f z := fun ⟨n, _, h⟩ => ⟨n, h.quot onto (ρ' := fun j => (((again (γ ^ k)).obj N).act a a (u j)).hom) ((off_again _ f).2.trans z)
    fun j v => congr($(((again _).map f).comm _ _ (u j)) v)⟩
  sum {_ M N a} := by
    repeat rw [onField_again]
    rintro ⟨α, _, i, y, e⟩ ⟨β, _, j, z, f⟩
    let p := ((biprod.fst : M ⊞ N ⟶ _).app a).hom; let q := ((biprod.snd : M ⊞ N ⟶ _).app a).hom
    have inj : Function.Injective (p.prod q) := Function.LeftInverse.injective (g := fun v => (biprod.inl : _ ⟶ M ⊞ N).app a v.1 + (biprod.inr : _ ⟶ M ⊞ N).app a v.2)
      fun v => congr(($(biprod.total (X := M) (Y := N))).app a v)
    refine ⟨α ⊕ β, inferInstance, .pi (Sum.elim (.proj · ∘ₗ i ∘ₗ p) (.proj · ∘ₗ j ∘ₗ q)), le_zero_iff.1 ?_, fun c v => Sum.rec
      (fun k => (congrArg (i · k) congr($((biprod.fst : M ⊞ N ⟶ _).comm a a (u c)) v)).trans (e c _ k))
      fun k => (congrArg (j · k) congr($((biprod.snd : M ⊞ N ⟶ _).comm a a (u c)) v)).trans (f c _ k)⟩
    refine ((Rk.comap_le (p.prod q) (i.ker.prod j.ker) (.prod ⊥ ⊥)).trans (by rw [Rk.prod, y, z, add_zero])).trans' (Rk.mono ?_ ?_)
    exacts [fun v m => ⟨funext fun k => congrFun m (.inl k), funext fun k => congrFun m (.inr k)⟩, (congrArg _ Submodule.prod_bot).trans_le (LinearMap.ker_eq_bot.2 inj).le]
  copies {k M a g} n := by
    repeat rw [onField_again]
    rintro ⟨α, _, i, z, e⟩
    refine ⟨Fin n × α, inferInstance, .pi fun p => .proj p.2 ∘ₗ i ∘ₗ .proj (φ := fun _ => M.obj (a + g)) p.1,
      le_zero_iff.1 ((Rk.mono_left (X' := .pi .univ fun _ => i.ker) fun v m l _ => funext fun k => congrFun m (l, k)).trans (by simp [gauge_pi, z])), fun t v p => ?_⟩
    obtain ⟨l, x, y, m⟩ := even t
    refine congr(i ($((𝒮.res_act (𝔸 := 𝔸) (c := a) (d := a) g M (by simpa using m)).trans (congrArg _ x)) (v p.1)) p.2).trans ((e ..).trans (congrArg (· * _) ?_))
    rw [pow_succ', mul_inv_rev, mul_smul, inv_smul_eq_iff.2 y.symm]

theorem exists_again {M : ι → GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (T : Rel M) : ∃ U : Rel ((again γ).obj <| M ·), (∀ i a, projectionDefect Rk i (U a) = projectionDefect Rk i (T a)) ∧ ratio U = ratio T ∧
    (𝒮.Keeps T → 𝒮.Keeps U) :=
  let e a := AddEquiv.piCongrRight fun i => before (M i) γ a
  ⟨fun a => ⟨(T a).toAddSubmonoid.comap (e a), fun c _ m => (T a).smul_mem (op (γ⁻¹ • c.unop)) m⟩, fun i a => congrArg₂ _ (Rk_again γ (before (M i) γ a)) (Rk_again γ (e a)),
    by ext c; exact Rk_again γ (e c), fun k a c _ m => k a c m⟩

def againTw (E : 𝔸.Mod Kᵐᵒᵖ) (g) (e : N ≅ (again γ).obj (rowsOf E)) : N.twist g ≅ (again γ).obj (rowsOf ((FormsAsCovers.Shear.tw _ _ g).obj E)) :=
  (GrMod.twistF _ _ g).mapIso e ≪≫ (Transport.Frame.rowModuleFunctor _ _ ⋙ again γ).mapIso (Rate.Fast.rows_tw 0 g E).some.symm

def smoothRows (F : List (Factor 𝒮.toMoves)) (E : 𝔸.Mod Kᵐᵒᵖ) : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) := (again (γ ^ F.length)).obj (rowsOf (smooth F E))

theorem Plan.regroup [Module ℝ G] [Fintype ι] {p : Plan} {h e ω F} {Q : ι → 𝔸.Mod Kᵐᵒᵖ} {T : Rel (rowsOf <| Q ·)} :
    (∃ V : Rel (rowsOf <| smooth F <| Q ·), p.Follows h e ω T V ∧ 𝒮.Keeps V) → ∃ V : Rel (smoothRows (𝒮 := 𝒮) γ F <| Q ·), p.Follows h e ω T V ∧ 𝒮.Keeps V
  | ⟨V, f, k⟩ => (exists_again (𝒮 := 𝒮) _ V).imp fun _ ⟨a, b, c⟩ => ⟨⟨fun m n l => by erw [b]; exact f.1 m n l, fun l i => (a i _).trans_le (f.2 l i)⟩, c k⟩

variable {γ u c} in
theorem AreLayers.exists_over (h : AreLayers 𝔸 𝒮.toMoves fun k M a => OnField ((again (γ ^ k)).obj M) a u c) {A E Q : 𝔸.Mod Kᵐᵒᵖ} (t : IsExt A E Q) (F : List (Factor 𝒮.toMoves)) :
    ∃ (M : _) (f : M ⟶ smoothRows γ F Q), (∀ a, off Rk (f.app a).hom ≤ .ofReal (irreg (smooth F A) a)) ∧
      ∀ a, (∀ l : List _, l.Sublist F → irreg E (a + (l.map (·.g)).sum) = 0 ∧ OnField (rowsOf E) (a + (l.map (·.g)).sum) u c) → OnField M a u c := by
  obtain ⟨f, le⟩ := exists_onto (isExt_smooth t F)
  refine ⟨_, (again _).map (image.ι f), fun a => le_trans ?_ (le a), fun a k => h.quot (factorThruImage f)
    (Rk.eq_zero (ModuleCat.range_eq_top_of_epi ((GrMod.eval _ _ a).map (factorThruImage f))).ge) (h.regular E F fun l s => (k l s).imp_right fun ⟨_, i, z, e⟩ =>
      (onField_again ..).2 ⟨_, inferInstance, i, z, fun c v j => by simpa using congrFun (e c v) j⟩)⟩
  refine (congrArg₂ _ (off_again _ (image.ι f)).1 (off_again _ (image.ι f)).2).trans_le ?_
  rw [show ((image.ι f).app a).hom.ker = ⊥ from ModuleCat.ker_eq_bot_of_mono ((GrMod.eval _ _ a).map (image.ι f)), Rk.self, zero_add]
  exact Rk.anti_right fun _ ⟨v, e⟩ => ⟨_, congr($(image.fac f).app a v).trans e⟩

section
variable {P A α β : Type} [Ring A] [Fintype α] [Fintype β] {Y : Tests.Space P} {F : Tests.Filtration Y r A} {H : Y.Convex} {M N : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  (a : α → Y.under H) (b : β → Y.under H) (x : β → α → F.Alg H)
open Summit.Model (block blockRank)

theorem block_apply (v) : block M a b x v = fun j => ∑ i, M.act (a i) (b j) (x j i) (v i) := by ext; simp [block]

theorem blockRank_again : blockRank ((again γ).obj M) a b x = blockRank M a b x :=
  congrArg ENNReal.toReal (Rk_again γ (.piCongrRight fun j => before M γ (b j)) (u := fun _ => by simp only [LinearMap.mem_range, block_apply]; rfl))

theorem blockRank_iso (e : M ≅ N) : blockRank N a b x = blockRank M a b x := by
  have key {M N : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (e : M ≅ N) : Rk (block N a b x).range ⊥ ≤ Rk (block M a b x).range ⊥ := by
    refine (Rk.map_le (.piMap fun j => (e.hom.app (b j)).hom) ..).trans' (Rk.mono ?_ (by simp))
    rintro _ ⟨v, rfl⟩
    refine ⟨_, ⟨fun i => e.inv.app _ (v i), rfl⟩, funext fun j => ?_⟩
    simp [block]
    exact Finset.sum_congr rfl fun i _ => congr($(e.hom.comm (a i) (b j) (x j i)) (e.inv.app _ (v i))).trans (congrArg (N.act _ _ _) congr($(e.inv_hom_id).app _ (v i)))
  exact congrArg _ ((key e).antisymm (key e.symm))

theorem blockRank_tw (E : (F.axes H).Mod Kᵐᵒᵖ) (g) : blockRank (rowsOf E) (a · + g) (b · + g) x = blockRank (rowsOf ((FormsAsCovers.Shear.tw _ _ g).obj E)) a b x :=
  blockRank_iso (N := (rowsOf E).twist g) a b x ((Transport.Frame.rowModuleFunctor _ _).mapIso (Rate.Fast.rows_tw 0 g E).some)
end

end FormsAsCovers.Summit.Robustness.Exact
