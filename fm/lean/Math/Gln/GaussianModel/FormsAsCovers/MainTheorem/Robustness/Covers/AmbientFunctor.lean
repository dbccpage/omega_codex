import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Ultrapower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model Model.Over Tests.Filtration MulOpposite
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {K F V : Type} [OpField K] [OpField F] [AddCommGroup V] [Module Kᵐᵒᵖ V] (ρ : F →+* Module.End Kᵐᵒᵖ V)

theorem Power.exists_terms (f : I → Module.End Kᵐᵒᵖ V) : ∃ g : Module.End (Next K)ᵐᵒᵖ (Power K V), ∀ v, g (mk K v) = mk K fun q => f q (v q) :=
  exists_factor _ ((mk K).comp (AddMonoidHom.piMap (f · |>.toAddMonoidHom))) mk_surjective (fun v z => mk_eq_zero.2 (squeeze (mk_eq_zero.1 z) fun q => by
    simpa [Submodule.map_span] using Rk.map_le (f q) (Kᵐᵒᵖ ∙ v q) ⊥)) smul_mk fun _ _ => (smul_mk ..).trans (congrArg (mk K) (funext fun q => ((f q).map_smul ..).symm))

structure Wide where
  U : Type
  [group : AddCommGroup U]
  [module : Module (Next K)ᵐᵒᵖ U]
  π : Power K V →ₗ[(Next K)ᵐᵒᵖ] U
  act : Next F →+* Module.End (Next K)ᵐᵒᵖ U
  eq (a : I → F) (v : I → V) : act (mk₃ a) (π (.mk K v)) = π (.mk K fun q => ρ (a q) (v q))
  closed : Saturated (⊥ : Submodule (Next K)ᵐᵒᵖ U)
  ker : ∃ Z, Rk π.ker Z = 0 ∧ ∀ v, Power.mk K v ∈ Z → ∃ y : I → F, mk₃ y = 0 ∧ Tendsto (fun q => Rk (Kᵐᵒᵖ ∙ v q) (ρ (y q)).range) tripleUltrafilter (𝓝 0)

attribute [instance] Wide.group Wide.module

theorem nonempty_wide : Nonempty (Wide ρ) := by
  choose g e using fun a : I → F => Power.exists_terms (ρ <| a ·)
  have mul (a b) : g (a * b) = g a * g b := Power.hom_ext (by simp [e])
  have add (a b) : g (a + b) = g a + g b := Power.hom_ext fun _ => by simp only [LinearMap.add_apply, e, ← map_add]; congr 1; ext; simp
  let Z := ⨆ y : {y : I → F // mk₃ y = 0}, (g y).range
  have stable (a) : Rk.closure Z ≤ (Rk.closure Z).comap (g a) := (Rk.closure_mono (iSup_le fun y => Submodule.map_le_iff_le_comap.1
    (le_iSup_of_le ⟨a * y, by simp [y.2]⟩ (by rw [mul, ← LinearMap.range_comp]; rfl)))).trans (Rk.closure_comap ..).le
  let ψ : (I → F) →+* Module.End _ (_ ⧸ Rk.closure Z) := .mk' ⟨⟨fun a => Submodule.mapQ _ _ (g a) (stable a), by ext; simp [show g 1 = 1 from Power.hom_ext (by simp [e])]⟩,
    fun _ _ => by ext; simp [mul]⟩ fun _ _ => by ext; simp [add]
  have le : RingHom.ker (mk₃ (R := F)) ≤ RingHom.ker ψ := fun y z => Submodule.linearMap_qext _ <| LinearMap.ext fun v =>
    (Submodule.Quotient.mk_eq_zero _).2 (Rk.le_closure _ (Submodule.mem_iSup_of_mem ⟨y, z⟩ ⟨v, rfl⟩))
  refine ⟨_, (Rk.closure Z).mkQ, mk₃.liftOfSurjective mk₃_surjective ⟨ψ, le⟩, fun a v => by rw [RingHom.liftOfSurjective_comp_apply, ← e]; rfl, fun A z => ?_,
    Z, by rw [Submodule.ker_mkQ, Rk.closure_self], fun v m => ?_⟩
  · rw [← Submodule.comap_le_comap_iff_of_surjective (Submodule.mkQ_surjective _), Submodule.comap_bot, Submodule.ker_mkQ]
    exact Rk.closed_closure Z (by simpa [z] using Rk.comap_le (Rk.closure Z).mkQ A ⊥)
  obtain ⟨y, w, k⟩ := (@Submodule.mem_iSup_of_directed _ _ _ _ _ _ ⟨⟨0, map_zero _⟩⟩ _ (fun a b : {y : I → F // mk₃ y = 0} => by
    choose y x w l using fun q => exists_gcd (a.1 q) (b.1 q)
    have le {c} (e : y * c = c) : (g c).range ≤ (g y).range := by rw [← e, mul]; exact LinearMap.range_comp_le_range ..
    exact ⟨⟨y, by simpa [a.2, b.2] using le_of_tendsto_of_tendsto' (tendsto_mk₃ y) ((tendsto_mk₃ a.1).add (tendsto_mk₃ b.1)) l⟩, le (funext x), le (funext w)⟩) _).1 m
  obtain ⟨w, rfl⟩ := Power.mk_surjective w
  rw [e, eq_comm, ← sub_eq_zero, ← map_sub, Power.mk_eq_zero] at k
  refine ⟨y, y.2, squeeze k fun q => le_trans ?_ (Rk.anti_right (bot_le (a := (ρ (y.1 q)).range)))⟩
  refine le_trans (Rk.mono_left ?_) ((Rk.sup_le_add (Kᵐᵒᵖ ∙ (v q - ρ (y.1 q) (w q))) (ρ (y.1 q)).range (ρ (y.1 q)).range).trans (by rw [Rk.self, add_zero]; rfl))
  exact (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, LinearMap.mem_range_self _ (w q), sub_add_cancel ..⟩)
end

open Free (act act_act act_lim)
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b : Deg H}
  (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (L : Flat fun _ => M)
include big thick

theorem comm_of_seq {W : Deg H → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module Y.flat.Cᵐᵒᵖ (W a)] (A : ∀ a b, Y.flat.Fn → W a →ₗ[Y.flat.Cᵐᵒᵖ] W b)
    (f : ∀ a, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] W a) (closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ (W b)))
    (mul : ∀ {c s t}, s ∈ Y.wideSec ↑(a - c) → t ∈ Y.wideSec ↑(b - a) → ∀ w, A a b t (A c a s w) = A c b (t * s) w)
    (comm : ∀ {a b : Deg H} {s : I → Y.Ring}, (∀ q, s q ∈ Y.all.sec ↑(b - a)) → Y.seq s ∈ Y.wideSec ↑(b - a) →
      ∀ v, A a b (Y.seq s) (f a (L.lim a v)) = f b (L.lim b fun q => Over.mul M a b (s q) (v q))) {s} (m : s ∈ Y.wideSec ↑(b - a)) (w) : f b (act L a b s w) = A a b s (f a w) := by
  let g := f b ∘ₗ act L a b s - A a b s ∘ₗ f a
  refine sub_eq_zero.1 (closed.comap g (X := ⊤) (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_)) (Submodule.mem_top (x := w)))
  obtain ⟨θ, p, small⟩ := thick a ε z
  obtain ⟨τ, den, β, fat, e⟩ := exists_den big m
  have fix {D β} (h : Y.NearSection₂ H D β) : ∃ γ, Y.seq γ = Y.seq β ∧ ∀ q, γ q ∈ Y.all.sec (D + θ • H.1) := by
    obtain ⟨δ, k⟩ := Eventually.exists h
    refine ⟨fun q => if δ.1 q ≤ θ then β q else 0, mk₃_eq_iff.2 (tendsto_nhds_of_eventually_eq ((δ.2.2.eventually_le_const p).mono fun _ l => by simp [l])), fun q => ?_⟩
    dsimp only; split
    exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (k q), zero_mem _]
  obtain ⟨τ', x, mτ⟩ := fix den.fat
  obtain ⟨β', y, mβ⟩ := fix fat
  have eq : (a - lower a θ).1 = 0 + θ • H.1 := by rw [sub_lower, sub_self]; rfl
  have wide : Y.seq τ' ∈ Y.wideSec ↑(a - lower a θ) :=
    x ▸ eq ▸ wideSec_mono (le_add_of_nonneg_right (big.smul p).nonneg) (den.fat.mem big (Divisors.unit_mem (zero_mem _)))
  rw [← eq] at mτ; rw [← sub_lower] at mβ; rw [← x, ← y] at e
  have sub : (act L (lower a θ) a (Y.seq τ')).range ≤ g.ker := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := L.lim_surjective v
    have k : Y.seq β' ∈ Y.wideSec ↑(b - lower a θ) := e ▸ sub_add_sub_cancel b a (lower a θ) ▸ mul_mem_wideSec m wide
    refine sub_eq_zero.2 (?_ : f b (act L a b s _) = A a b s (f a _))
    rw [act_act L wide m, e, act_lim L mβ k, ← comm mβ k, act_lim L mτ wide, ← comm mτ wide, mul wide m, e]
  have rank : dim L.mod a - ε ≤ (Rk (act L (lower a θ) a (Y.seq τ')).range ⊥).toReal := by
    refine (ge_of_tendsto (L.tendsto_reach mτ) ?_).trans (L.limit.of_module.reach wide).ge
    filter_upwards [small, (tendsto_mk₃ (Y.fn <| τ' ·)).eventually_const_le ((sub_lt_self 1 p).trans_le (isUnit_iff_rank.1 (x ▸ den.unit)).ge)] with q l u
    have := l θ ⟨p, le_rfl⟩ _ (by simpa using! mτ q) u
    rw [loss_eq (L.finite q _) (L.finite q _), tendsto_nhds_unique tendsto_const_nhds (L.tendsto_dim a)] at this
    linarith [reach_le_left (b := a) (s := τ' q) (L.finite q (lower a θ))]
  have := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (act L (lower a θ) a (Y.seq τ')).range)) bot_le)
  rw [ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)] at this
  change _ = dim L.mod a at this
  exact (Rk.anti_right sub).trans ((ENNReal.toReal_le_toReal (Rk.ne_top _ _) (by simp)).1 (by simp only [zero_add, ENNReal.coe_toReal]; linarith))

theorem exists_flat_hom (L' : Flat fun _ => N) (f : M ⟶ N) : ∃ g : L.mod ⟶ L'.mod, ∀ a v, g.app a (L.lim a v) = L'.lim a fun q => f.app a (v q) := by
  choose g e using fun a => Power.exists_factor (K := Y.C) (V := M.obj a) (L.lim a) ((L'.lim a).comp ((f.app a).hom.toAddMonoidHom.compLeft I)) L.lim_surjective
    (fun v z => L'.lim_eq_zero.2 (squeeze (L.lim_eq_zero.1 z) fun q => by simpa [Submodule.map_span] using! Rk.map_le (f.app a).hom (_ ∙ v q) ⊥))
    (fun _ _ => (L.lim_smul ..).symm) fun c v => (L'.lim_smul c _).symm.trans (congrArg (L'.lim a) (funext fun _ => ((f.app a).hom.map_smul ..).symm))
  replace e (a v) : g a (L.lim a v) = L'.lim a fun q => f.app a (v q) := e a v
  let u : L.wide ⟶ L'.wide := GrMod.homMk (fun a => ModuleCat.ofHom (g a)) fun a b x m => by
    obtain ⟨s, k, rfl⟩ := exists_of m
    exact ModuleCat.hom_ext (LinearMap.ext (comm_of_seq big thick L (act L') g saturated_bot (act_act L') (fun m k v => by
      rw [e, e, act_lim L' m k]; exact congrArg _ (funext fun q => congr($(f.comm ..) (v q)).symm)) k))
  exact ⟨⟨u.app, fun _ _ _ => u.comm ..⟩, e⟩

end FormsAsCovers.Summit.Robustness.Covers
