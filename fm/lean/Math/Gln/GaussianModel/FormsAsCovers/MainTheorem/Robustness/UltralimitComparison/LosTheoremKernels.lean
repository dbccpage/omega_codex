import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.DefinableSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.Laurent Topology Submodule
open Grand.Variety (late)
open scoped ENNReal
variable {I Ω F M M' : Type} {R : I → Type} [∀ q, Ring (R q)] (T : Limit R) (V : I → Type) {V' : I → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)]
  [∀ q, AddCommGroup (V' q)] [∀ q, Module (R q) (V' q)] [AddCommGroup M] [Module (∀ q, R q) M] [AddCommGroup M'] [Module (∀ q, R q) M'] [OpField F]

variable (M) in
structure Shadow where
  far : T.Space V →ₗ[∀ q, R q] M
  top (q : I) : Submodule (R q) (V q)
  finite : T.len top (fun _ => ⊥) ≠ ∞
  even : T.G (T.lim top ⊓ far.ker) ⊥ = 0

variable {T V}

theorem Limit.len_bot (T : Limit R) (U : ∀ q, Submodule (R q) (V q)) : T.G (T.lim U) ⊥ = T.len U fun _ => ⊥ := by rw [← T.len_lim, T.lim_bot]

theorem Action.range_le (α : Action F V T) {q a b} : a ∣ b → (α.act q b).range ≤ (α.act q a).range := by rintro ⟨c, rfl⟩; rw [map_mul]; exact LinearMap.range_comp_le_range ..

theorem Action.exists_share (α : Action F V T) {U : ∀ q, Submodule (R q) (V q)} (fin : T.len U (fun _ => ⊥) ≠ ∞) :
    ∃ y : I → F, Filter.Tendsto (‖y ·‖) T.𝒰 (𝓝 0) ∧ T.len U (fun q => (α.act q (y q)).range) ≤ T.G (T.lim U) α.shares := by
  rw [← T.len_bot] at fin
  have : Nonempty {z : I → F // Filter.Tendsto (‖z ·‖) T.𝒰 (𝓝 0)} := ⟨0, by simp⟩
  obtain ⟨y, spec⟩ := exists_diagonal (W := fun _ => F) (ι := Set.Ioi (0 : ℚ)) (α.tendsto.mono_right Nat.hyperfilter_le_atTop)
    (Q := fun ε q y => ‖y‖ ≤ ε.1 ∧ T.ℓ q (U q) (α.act q y).range ≤ T.G (T.lim U) α.shares + .ofReal ε.1) fun t => by
    obtain ⟨η, p, le⟩ := (t.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    obtain ⟨z, lt⟩ := iInf_lt_iff.1 ((T.G.iSup_right (X := T.lim U) (Y := fun z : {z : I → F // Filter.Tendsto (‖z ·‖) T.𝒰 (𝓝 0)} => T.lim fun q => (α.act q (z.1 q)).range)
      (fun a b => by
        choose y x w l using fun m => Grand.Variety.exists_gcd (a.1 m) (b.1 m)
        exact ⟨⟨y, squeeze_zero (fun _ => norm_nonneg _) l (by simpa using a.2.add b.2)⟩, T.lim_mono (α.range_le <| Dvd.intro _ <| x ·), T.lim_mono (α.range_le <| Dvd.intro _ <| w ·)⟩)
      (i := this.some) (T.G.ne_top_of_le fin le_rfl bot_le)).ge.trans_lt (ENNReal.lt_add_right (T.G.ne_top_of_le fin le_rfl bot_le) (ENNReal.ofReal_pos.2 p).ne'))
    rw [T.len_lim] at lt
    filter_upwards [(tendsto_ultralimit₂ ..).eventually_le_const lt, z.2.eventually_le_const p] with q a b
    exact ⟨_, fun i m => ⟨b.trans (le i m), a.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le i m)))⟩⟩
  exact ⟨y, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (norm_nonneg _), fun _ p => let ⟨ε, p, l⟩ := exists_pos_rat_lt p; (spec ⟨ε, p⟩).mono fun _ k => k.1.trans_lt l⟩,
    ENNReal.le_of_forall_pos_le_add fun δ p _ => let ⟨ε, p, l⟩ := exists_pos_rat_lt (NNReal.coe_pos.2 p)
      ultralimit_le ((spec ⟨ε, p⟩).mono fun _ k => k.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_coe.2 l.le)))⟩

namespace Shadow
variable (S : Shadow M T V) (S' : Shadow M' T V')

variable (Ω) in
abbrev pi [Fintype Ω] : Shadow (Ω → M) T (Ω → V ·) where
  far := S.far.compLeft Ω ∘ₗ T.cols
  top q := .pi .univ fun _ => S.top q
  finite := by simp only [Limit.len, ← fun q => pi_univ_bot (R := R q) (φ := fun _ : Ω => V q), QuaternionForms.Gauge.pi, ultralimit_sum]; exact ENNReal.sum_ne_top.2 fun _ _ => S.finite
  even := by
    rw [← T.G.map_eq T.cols_injective, Submodule.map_bot, ← pi_univ_bot]
    refine bot_unique ((T.G.mono_left ?_).trans ((T.G.pi ..).trans (Finset.sum_eq_zero fun _ _ => S.even)).le)
    rintro _ ⟨ξ, ⟨m, k⟩, rfl⟩ ω i; exact ⟨(T.cols_pi _).le ⟨ξ, m, rfl⟩ ω i, congrFun k ω⟩

abbrev prod : Shadow (M × M') T fun q => V q × V' q where
  far := (S.far ∘ₗ T.map fun _ => .fst ..).prod (S'.far ∘ₗ T.map fun _ => .snd ..)
  top q := (S.top q).prod (S'.top q)
  finite := by simp only [Limit.len, ← fun q => prod_bot (R := R q) (M := V q) (M' := V' q), QuaternionForms.Gauge.prod, ultralimit_add₂]; exact ENNReal.add_ne_top.2 ⟨S.finite, S'.finite⟩
  even := by
    rw [← T.G.map_eq (f := (T.map fun q => .fst _ (V q) (V' q)).prod (T.map fun _ => .snd ..)) (Function.LeftInverse.injective
      (g := (T.map fun q => .inl _ (V q) (V' q)).coprod (T.map fun _ => .inr ..)) (T.cls_surjective.forall.2 fun x => (map_add T.cls ..).symm.trans (congrArg _ (funext (by simp))))),
      Submodule.map_bot, ← prod_bot]
    refine bot_unique ((T.G.mono_left ?_).trans ((T.G.prod ..).trans ((congrArg₂ (· + ·) S.even S'.even).trans (add_zero 0))).le)
    rintro _ ⟨_, ⟨⟨x, m, rfl⟩, k⟩, rfl⟩; exact ⟨⟨⟨_, (m · |>.1), rfl⟩, congrArg Prod.fst k⟩, ⟨_, (m · |>.2), rfl⟩, congrArg Prod.snd k⟩

structure IsUltralimitOf (U : ∀ q, Submodule (R q) (V q)) (X : Submodule (∀ q, R q) M) : Prop where
  near : T.len U S.top = 0
  same : Same T.G X ((T.lim U).map S.far)

structure Maps (g : ∀ q, V q →ₗ[R q] V' q) (φ : M →ₗ[∀ q, R q] M') : Prop where
  near : T.len (fun q => (S.top q).map (g q)) S'.top = 0
  eq : ∀ ξ ∈ T.G.closure (T.lim S.top), φ (S.far ξ) = S'.far (T.map g ξ)

theorem fst : (S.prod S').Maps S (fun _ => .fst ..) (.fst ..) := ⟨T.len_of_le fun _ => map_le_iff_le_comap.2 fun _ => And.left, fun _ _ => rfl⟩
theorem snd : (S.prod S').Maps S' (fun _ => .snd ..) (.snd ..) := ⟨T.len_of_le fun _ => map_le_iff_le_comap.2 fun _ => And.right, fun _ _ => rfl⟩

namespace IsUltralimitOf
variable {S S'} {U W : ∀ q, Submodule (R q) (V q)} {X Y : Submodule (∀ q, R q) M} {g : ∀ q, V q →ₗ[R q] V' q} {φ : M →ₗ[∀ q, R q] M'} (h : S.IsUltralimitOf U X)
include h

theorem len (k : S.IsUltralimitOf W Y) : T.G X Y = T.len U W :=
  (h.same.eq k.same).trans ((map_eq_of_ker T.G _ ((T.len_lim ..).trans h.near) ((T.len_lim ..).trans k.near) S.even).trans (T.len_lim U W))

theorem finite (W) : T.len U W ≠ ∞ := ne_top_of_le_ne_top S.finite ((ultralimit_mono₂ fun q => ((T.ℓ q).anti_right bot_le).trans ((T.ℓ q).triangle _ (S.top q) _)).trans
  (ultralimit_add₂.trans ((congrArg (· + _) h.near).trans (zero_add _))).le)

theorem congr (s : Same T.G Y X) : S.IsUltralimitOf U Y := ⟨h.near, s.trans h.same⟩

variable (Ω) in
theorem pi [Fintype Ω] : (S.pi Ω).IsUltralimitOf (fun q => .pi .univ fun _ => U q) (.pi .univ fun _ => X) :=
  ⟨by simp only [Limit.len, QuaternionForms.Gauge.pi, ultralimit_sum]; exact Finset.sum_eq_zero fun _ _ => h.near,
    by rw [map_comp, T.cols_pi, map_pi]; exact ⟨by simp [h.same.1], by simp [h.same.2]⟩⟩

theorem prod {U' X'} (k : S'.IsUltralimitOf U' X') : (S.prod S').IsUltralimitOf (fun q => (U q).prod (U' q)) (X.prod X') := by
  refine ⟨null_le h.near k.near fun q => ((T.ℓ q).prod ..).le, .trans (B := ((T.lim U).map S.far).prod ((T.lim U').map S'.far))
    ⟨by rw [T.G.prod, h.same.1, k.same.1, add_zero], by rw [T.G.prod, h.same.2, k.same.2, add_zero]⟩ (.of_eq (le_antisymm ?_ ?_))⟩
  · rintro ⟨_, _⟩ ⟨⟨_, ⟨x, a, rfl⟩, rfl⟩, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨_, ⟨fun q => (x q, y q), fun q => ⟨a q, b q⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨⟨_, ⟨_, (m · |>.1), rfl⟩, rfl⟩, _, ⟨_, (m · |>.2), rfl⟩, rfl⟩

theorem of_same (s : Same T.G (T.lim U) (T.lim W)) : S.IsUltralimitOf W X :=
  ⟨(T.len_lim ..).symm.trans (T.G.zero_trans s.2 ((T.len_lim ..).trans h.near)), h.same.trans (s.map _)⟩

theorem sup (k : S.IsUltralimitOf W Y) : S.IsUltralimitOf (fun q => U q ⊔ W q) (X ⊔ Y) :=
  ⟨null_le h.near k.near fun q => (T.ℓ q).sup_le_add .., by rw [T.lim_sup, Submodule.map_sup]; exact h.same.sup k.same⟩

theorem map (k : S.Maps S' g φ) : S'.IsUltralimitOf (fun q => (U q).map (g q)) (X.map φ) :=
  ⟨null_le h.near k.near fun q => ((T.ℓ q).triangle ..).trans (add_le_add ((T.ℓ q).map_le ..) le_rfl), (h.same.map φ).trans <| .of_eq <| by
    rw [T.lim_map, ← map_comp, ← map_comp]
    exact SetLike.coe_injective (Set.image_congr fun ξ m => k.eq ξ (T.G.le_closure_iff.2 ((T.len_lim ..).trans h.near) m))⟩

theorem of_le (l : ∀ q, W q ≤ U q) (le : Y ≤ X) (sub : T.G ((T.lim W).map S.far) Y = 0) (big : T.len U W ≤ T.G X Y) : S.IsUltralimitOf W Y := by
  have k : S.IsUltralimitOf W _ := ⟨bot_unique ((ultralimit_mono₂ fun q => (T.ℓ q).mono_left (l q)).trans h.near.le), .of_eq rfl⟩
  have same : Same T.G (Y ⊓ (T.lim W).map S.far) ((T.lim W).map S.far) := ⟨T.G.eq_zero inf_le_right, by rwa [inf_comm, T.G.self_inf]⟩
  have := T.G.add_of_le le (inf_le_left (b := (T.lim W).map S.far))
  rw [T.G.self_inf, h.len (k.congr same)] at this
  exact ⟨k.near, bot_unique ((ENNReal.add_le_add_iff_left (h.finite W)).1 ((add_le_add big le_rfl).trans (this.trans (add_zero _).symm).le)), sub⟩

theorem inf_comap {U' X'} (k : S.Maps S' g φ) (h' : S'.IsUltralimitOf U' X') : S.IsUltralimitOf (fun q => U q ⊓ (U' q).comap (g q)) (X ⊓ X'.comap φ) := by
  have a : S.IsUltralimitOf (fun q => U q ⊓ (U' q).comap (g q)) _ := ⟨bot_unique ((ultralimit_mono₂ fun q => (T.ℓ q).mono_left inf_le_left).trans h.near.le), .of_eq rfl⟩
  refine h.of_le (fun _ => inf_le_left) inf_le_left (bot_unique ((T.G.mono_left (inf_idem _).ge).trans ((T.G.inf_inf ..).trans ?_))) ?_
  · rw [a.len h, ← T.G.map_left, (a.map k).len h', T.len_of_le fun _ => inf_le_left, T.len_of_le fun _ => map_le_iff_le_comap.2 inf_le_right]; simp
  rw [T.G.self_inf, ← T.G.map_left, (h.map k).len h']; simp only [Limit.len, QuaternionForms.Gauge.self_inf, QuaternionForms.Gauge.map_left, le_refl]

theorem exists_ker (α : Action F V' T) {φ : M →ₗ[∀ q, R q] α.Far} (eq : φ ∘ₗ S.far = α.far ∘ₗ T.map g) : ∃ y : I → F, Filter.Tendsto (‖y ·‖) T.𝒰 (𝓝 0) ∧
    ∀ z : I → F, Filter.Tendsto (‖z ·‖) T.𝒰 (𝓝 0) → (∀ q, T.ℓ q ((U q).map (g q)) (α.act q (z q)).range ≤ T.ℓ q ((U q).map (g q)) (α.act q (y q)).range) →
      S.IsUltralimitOf (fun q => U q ⊓ (α.act q (z q)).range.comap (g q)) (X ⊓ φ.ker) := by
  have fin := ne_top_of_le_ne_top (h.finite fun _ => ⊥) (ultralimit_mono₂ fun q => (T.ℓ q).map_le (g q) (U q) ⊥)
  simp only [Submodule.map_bot] at fin
  obtain ⟨y, null, le⟩ := α.exists_share fin
  refine ⟨y, null, fun z null dvd => h.of_le (fun _ => inf_le_left) inf_le_left ?_ ?_⟩
  · rw [(Same.of_eq rfl).eq (h.same.inf (.of_eq rfl))]
    refine T.G.eq_zero (le_inf (map_mono (T.lim_mono fun _ => inf_le_left)) ?_)
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact (DFunLike.congr_fun eq _).trans (α.ker_far.ge (mem_iSup_of_mem ⟨z, null⟩ ⟨_, (m · |>.2), rfl⟩))
  rw [T.G.self_inf, h.same.eq (.of_eq rfl), T.G.map_left, ← LinearMap.ker_comp, eq, LinearMap.ker_comp, ← T.G.map_left, ← T.lim_map, α.ker_far]
  exact le_trans (ultralimit_mono₂ fun q => by rw [QuaternionForms.Gauge.self_inf, ← QuaternionForms.Gauge.map_left]; exact dvd q) le
end IsUltralimitOf
end Shadow
end FormsAsCovers.Summit.Robustness.Bridge
