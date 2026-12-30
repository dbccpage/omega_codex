import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Sheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Matrix
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ
variable {K V W U α : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [AddCommGroup U] [Module Kᵐᵒᵖ U]

variable (K) in
abbrev Next := UltraPower (UltraPower (UltraPower K late) late) late

theorem squeeze {f g : I → ENNReal} (h : Tendsto g tripleUltrafilter (𝓝 0)) (l : ∀ q, f q ≤ g q) : Tendsto f tripleUltrafilter (𝓝 0) := tendsto_nhds_bot_mono' h l

variable (K V) in
def null : Submodule (I → Kᵐᵒᵖ) (I → V) where
  carrier := {v | Tendsto (fun q => Rk (Kᵐᵒᵖ ∙ v q) ⊥) tripleUltrafilter (𝓝 0)}
  zero_mem' := by simp
  add_mem' a b := squeeze (by simpa using a.add b) fun _ => (Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2
    (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)))).trans (Rk.sup_le_add ..)
  smul_mem' c _ a := squeeze a fun q => Rk.mono_left (Submodule.span_singleton_smul_le _ (c q) _)

variable (K V) in
def Power : Type := (I → V) ⧸ null K V

instance : AddCommGroup (Power K V) := inferInstanceAs (AddCommGroup (_ ⧸ _))

namespace Power

variable (K) in
def mk : (I → V) →+ Power K V := (null K V).mkQ.toAddMonoidHom

theorem mk_surjective : Function.Surjective (mk K (V := V)) := Submodule.mkQ_surjective _
theorem mk_eq_zero {v : I → V} : mk K v = 0 ↔ Tendsto (fun q => Rk (Kᵐᵒᵖ ∙ v q) ⊥) tripleUltrafilter (𝓝 0) := Submodule.Quotient.mk_eq_zero _

variable (K V) in
theorem exists_module : ∃ _ : Module (Next K)ᵐᵒᵖ (Power K V), ∀ (c : I → K) (v : I → V), op (mk₃ c) • mk K v = mk K fun q => op (c q) • v q := by
  let ρ : (I → K)ᵐᵒᵖ →+* AddMonoid.End (Power K V) := (Module.toAddMonoidEnd _ (_ ⧸ null K V)).comp (RingEquiv.piMulOpposite fun _ : I => K).toRingHom
  have onto : Function.Surjective (mk₃ (R := K)).op := op_surjective.comp (mk₃_surjective.comp unop_surjective)
  have le : RingHom.ker (mk₃ (R := K)).op ≤ RingHom.ker ρ := fun c z => AddMonoidHom.ext <| mk_surjective.forall.2 fun v =>
    (mk_eq_zero (v := fun q => op (c.unop q) • v q)).2 (squeeze (by simpa [show mk₃ c.unop = 0 from op_injective z] using ENNReal.tendsto_ofReal (tendsto_mk₃ c.unop))
      fun q => (Rk_smul_le ..).trans_eq (ofReal_norm _))
  exact ⟨.compHom _ (RingHom.liftOfSurjective _ onto ⟨ρ, le⟩), fun c v => DFunLike.congr_fun (RingHom.liftOfSurjective_comp_apply _ onto ⟨ρ, le⟩ (op c)) (mk K v)⟩

instance : Module (Next K)ᵐᵒᵖ (Power K V) := (exists_module K V).choose

theorem smul_mk (c : I → K) (v : I → V) : op (mk₃ c) • mk K v = mk K fun q => op (c q) • v q := (exists_module K V).choose_spec c v

theorem exists_factor {M N : Type} [AddCommGroup M] [Module (Next K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Next K)ᵐᵒᵖ N] (p : (I → V) →+ M) (f : (I → V) →+ N)
    (onto : Function.Surjective p) (ker : ∀ v, p v = 0 → f v = 0) (a : ∀ (c : I → K) v, op (mk₃ c) • p v = p fun q => op (c q) • v q)
    (b : ∀ (c : I → K) v, op (mk₃ c) • f v = f fun q => op (c q) • v q) : ∃ g : M →ₗ[(Next K)ᵐᵒᵖ] N, ∀ v, g (p v) = f v := by
  obtain ⟨g, e⟩ : ∃ g : M →+ N, ∀ v, g (p v) = f v := ⟨p.liftOfSurjective onto ⟨f, ker⟩, p.liftOfRightInverse_comp_apply _ _ _⟩
  exact ⟨⟨g, op_surjective.forall.2 (mk₃_surjective.forall.2 fun c => onto.forall.2 fun v => by simp [a, b, e])⟩, e⟩

theorem exists_map (f : V →ₗ[Kᵐᵒᵖ] W) : ∃ g : Power K V →ₗ[(Next K)ᵐᵒᵖ] Power K W, ∀ v, g (mk K v) = mk K (f <| v ·) :=
  exists_factor _ ((mk K).comp (f.toAddMonoidHom.compLeft _)) mk_surjective (fun v z => mk_eq_zero.2 (squeeze (mk_eq_zero.1 z) fun q => by
    simpa [Submodule.map_span] using Rk.map_le f (Kᵐᵒᵖ ∙ v q) ⊥)) smul_mk fun _ _ => (smul_mk ..).trans (congrArg (mk K) (funext fun _ => (f.map_smul ..).symm))

def map (f : V →ₗ[Kᵐᵒᵖ] W) : Power K V →ₗ[(Next K)ᵐᵒᵖ] Power K W := (exists_map f).choose

@[simp] theorem map_mk (f : V →ₗ[Kᵐᵒᵖ] W) (v) : map f (mk K v) = mk K (f <| v ·) := (exists_map f).choose_spec v

theorem hom_ext {f g : Power K V →ₗ[(Next K)ᵐᵒᵖ] Power K W} (h : ∀ v, f (mk K v) = g (mk K v)) : f = g := LinearMap.ext (mk_surjective.forall.2 h)

theorem map_comp (f : V →ₗ[Kᵐᵒᵖ] W) (g : W →ₗ[Kᵐᵒᵖ] U) : map (g ∘ₗ f) = map g ∘ₗ map f := hom_ext (by simp)
theorem map_id : map (.id : V →ₗ[Kᵐᵒᵖ] V) = .id := hom_ext (by simp)
theorem map_add (f g : V →ₗ[Kᵐᵒᵖ] W) : map (f + g) = map f + map g := hom_ext fun _ => by simp [← _root_.map_add, Pi.add_def]

@[simps!] def onEnd : Module.End Kᵐᵒᵖ V →+* Module.End (Next K)ᵐᵒᵖ (Power K V) := .mk' ⟨⟨map, map_id⟩, fun f g => map_comp g f⟩ map_add

def lim (A : Submodule Kᵐᵒᵖ V) : Submodule (Next K)ᵐᵒᵖ (Power K V) := (map A.subtype).range

variable {A B : Submodule Kᵐᵒᵖ V}

theorem mem_lim {x} : x ∈ lim A ↔ ∃ v, (∀ q, v q ∈ A) ∧ mk K v = x :=
  mk_surjective.exists.trans ⟨fun ⟨v, e⟩ => ⟨(v ·), (v · |>.2), (map_mk ..).symm.trans e⟩, fun ⟨v, m, e⟩ => ⟨fun q => ⟨v q, m q⟩, (map_mk ..).trans e⟩⟩

theorem mk_mem {v} (m : ∀ q, v q ∈ A) : mk K v ∈ lim A := mem_lim.2 ⟨v, m, rfl⟩

theorem lim_le {C} (h : ∀ v, (∀ q, v q ∈ A) → mk K v ∈ C) : lim A ≤ C := fun _ m => let ⟨v, i, e⟩ := mem_lim.1 m; e ▸ h v i

@[gcongr] theorem lim_mono (l : A ≤ B) : lim A ≤ lim B := lim_le fun _ m => mk_mem (l <| m ·)

@[simp] theorem lim_bot : lim (⊥ : Submodule Kᵐᵒᵖ V) = ⊥ := bot_unique (lim_le fun v m => (congrArg (mk K) (funext m : v = 0)).trans (map_zero _))
@[simp] theorem lim_top : lim (⊤ : Submodule Kᵐᵒᵖ V) = ⊤ := Submodule.eq_top_iff'.2 (mk_surjective.forall.2 fun _ => mk_mem fun _ => trivial)

theorem lim_map (f : V →ₗ[Kᵐᵒᵖ] W) : lim (A.map f) = (lim A).map (map f) := le_antisymm (lim_le fun w m => by
  choose v i e using m; exact ⟨_, mk_mem i, by simp [e]⟩) (Submodule.map_le_iff_le_comap.2 (lim_le fun v m => by
  simpa using mk_mem (A := A.map f) (Submodule.mem_map_of_mem <| m ·)))

theorem lim_sup : lim (A ⊔ B) = lim A ⊔ lim B := le_antisymm (lim_le fun w m => by
  choose a i b j e using fun q => Submodule.mem_sup.1 (m q)
  exact Submodule.mem_sup.2 ⟨_, mk_mem i, _, mk_mem j, by simp [← _root_.map_add, Pi.add_def, e]⟩) (sup_le (lim_mono le_sup_left) (lim_mono le_sup_right))

theorem lim_span [Fintype α] (v : α → V) : lim (span Kᵐᵒᵖ (.range v)) = span _ (.range fun a => mk K fun _ => v a) := by
  refine le_antisymm (lim_le fun w m => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => mk_mem fun _ => Submodule.subset_span ⟨a, rfl⟩))
  choose c e using fun q => (Submodule.mem_span_range_iff_exists_fun _).1 (m q)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun a => op (mk₃ (c · a |>.unop)), by simp [smul_mk, ← map_sum, Finset.sum_fn, e]⟩

theorem Rk_map_span [Fintype α] {n} (ι : V →ₗ[Kᵐᵒᵖ] Fin n → K) (v : α → V) : Rk ((span Kᵐᵒᵖ (.range v)).map ι) ⊥ = .ofReal (Mx.rk (.of fun j i => ι (v i) j)) := by
  rw [← Mx.Rk_img, Submodule.map_span, ← Set.range_comp]
  congr 1; ext x
  rw [Submodule.mem_span_range_iff_exists_fun, op_surjective.comp_left.exists, Mx.mem_img]
  exact exists_congr fun c => Eq.congr_left (by ext; simp [mulVec, dotProduct])

theorem Rk_lim_bot (fg : A.FG) : Rk (lim A) ⊥ = Rk A ⊥ := by
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt (Rk_ne_top fg ⊥)
  obtain ⟨ι, z⟩ := Summit.Model.exists_embedding ((Rk.top_bot_subtype A).trans_le l.le)
  choose f e using fun j => (Global.Charts.baer (k := K)).extension_property A.subtype A.injective_subtype (.proj j ∘ₗ ι)
  have eq : Rk (A.map (.pi f)) ⊥ = Rk A ⊥ := by
    rw [← Rk.top_bot_subtype A, ← Rk.range_add_ker ι, z, add_zero, ← show .pi f ∘ₗ A.subtype = ι from LinearMap.ext fun v => funext fun j => congr($(e j) v),
      LinearMap.range_comp, A.range_subtype]
  obtain ⟨g, k⟩ := exists_factor (N := Fin n → Next K) (mk K) (.mk' (fun v j => mk₃ (f j <| v ·)) fun _ _ => by ext; simp [← RingHom.map_add, Pi.add_def]) mk_surjective
    (fun v z => funext fun j => norm_le_zero_iff.1 <| ENNReal.ofReal_eq_zero.1 <| tendsto_nhds_unique (ENNReal.tendsto_ofReal (tendsto_mk₃ _)) <|
      squeeze (mk_eq_zero.1 z) fun q => by
        have := (Rk.map_le (f j) (Kᵐᵒᵖ ∙ v q) ⊥)
        rw [Submodule.map_span, Set.image_singleton, Submodule.map_bot] at this
        exact (QuaternionForms.Rk_img _).ge.trans this) smul_mk fun _ _ => by ext; simp [← map_mul, Pi.mul_def]
  obtain ⟨m, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  let ψ := (mk₃ (R := K)).comp (Pi.constRingHom ..)
  rw [lim_span]
  refine le_antisymm ?_ (le_trans ?_ (Rk.map_le g _ _))
  · simpa only [← Set.range_comp] using! Rk_image_le ψ ((mk K).comp (Pi.constAddMonoidHom I V)) (fun _ _ => (smul_mk ..).symm) (.range v) (Y := ⊥) (Y' := ⊥) (by simp)
  rw [Submodule.map_bot, ← eq, Rk_map_span, Rk_map_span]
  simp only [k]
  exact ENNReal.ofReal_le_ofReal (Mx.rk_map (φ := ψ) (norm_hom ψ) _).ge

theorem Rk_lim (a : A.FG) (b : B.FG) : Rk (lim A) (lim B) = Rk A B := by
  have := Rk_lim_bot (b.sup a)
  rw [lim_sup, Rk.sup_left, Rk.sup_left, Rk_lim_bot b, sup_bot_eq, sup_bot_eq] at this
  exact (ENNReal.add_right_inj (Rk_ne_top b ⊥)).1 this

end Power
end FormsAsCovers.Summit.Robustness.Covers
