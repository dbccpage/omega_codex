import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.TranslationsTwists
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FittingLemma
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.OneFactor
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ExactFormula

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule FormsAsCovers.Blur.True Image
open Grand.Variety (ev od)
open scoped ENNReal NNReal
variable {Λ : Type} [Ring Λ] {G : Gauge Λ} {m : ℝ≥0}

theorem SubquotientModule₂.Thick.even {R : Type} [Sections R] {Y : Space R} {𝓡 𝓐 : Graded ℚ R} {N : SubquotientModule₂ ℚ R Λ} {𝒢} (h : N.Thick 𝓐 G Y 𝒢 m) (le : 𝓡 ≤ sections R)
    (sub : ∀ a, ∀ s ∈ 𝓡.sec a, ev s ∈ 𝓐.sec a) : (N.along id ev).Thick 𝓡 G Y 𝒢 m := ⟨h.pull (Graded.maps_hom ev (sub _ _)), fun Ω _ Gen Rel t k => by
  have := Fintype.ofFinite Ω
  have eq (F : Set (ℚ × (Ω → R))) : (N.along id ev).span F t = N.span (mapColumns ev F) t := by rw [SubquotientModule₂.span, SubquotientModule₂.span, mapColumns, iSup_image]; rfl
  rw [eq, eq]
  refine (h.le _ ?_).trans (congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => ?_)).le
  · rw [mapColumns, mapColumns, ← Set.image_union]; exact Set.forall_mem_image.2 fun p i ω => sub _ _ (k p i ω)
  generalize t - g = t
  have key (F : Set (ℚ × (Ω → R))) : Y.G (spanOf (fun t : ℚ => Y.Γ t) (mapColumns ev F) t) ⊥ = Y.G (spanOf (fun t : ℚ => Y.Γ t) F t) ⊥ := by
    rw [spanOf_map, spanOf, iSup_subtype', len_iSup, len_iSup (ι := F)]
    refine iSup_congr fun S => ?_
    obtain ⟨θ, e⟩ := exists_exchange TestsBoundedBy.even (Set.countable_range fun p : S × Ω => p.1.1.1.2 p.2)
    refine .trans ?_ (Y.G.map_eq (f := DistribSMul.toLinearMap Y.Λ (Ω → Y.Amb) θ.1.1) (θ.isUnit.map (consts R).subtype).smul_bijective.1 ..)
    rw [Submodule.map_bot, Submodule.map_iSup]
    refine congrArg (Y.G · _) (iSup_congr fun p => ?_)
    conv_lhs => rw [← (Y.im_mul_unit 1 θ _).trans (Y.times_one _), one_mul]
    exact (map_comp ..).symm.trans (.trans (congrArg (map · _) (LinearMap.ext fun ξ => funext fun ω =>
      (mul_smul ..).symm.trans ((congrArg (· • ξ) (e _ ⟨(p, ω), rfl⟩).symm).trans (mul_smul ..)))) (map_comp ..))
  have fin : Y.G (spanOf (fun t : ℚ => Y.Γ t) Rel t) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := Y.G (.pi .univ fun _ : Ω => Y.Γ t) (.pi .univ fun _ => ⊥)) (by rw [Gauge.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => Y.finite _) (Y.G.mono ?_ (by simp))
    exact iSup₂_le fun p i => map_le_iff_le_comap.2 fun ξ x ω _ => by simpa using Y.smul_mem (le _ (k p (.inr i) ω)) x
  have := key (Rel ∪ Gen)
  rw [mapColumns, Set.image_union, spanOf, spanOf, iSup_union, iSup_union, Gauge.sup_left, Gauge.sup_left, sup_bot_eq, sup_bot_eq] at this
  exact (ENNReal.add_right_inj fin).1 ((congrArg (· + _) (key Rel).symm).trans this)⟩

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν : ℝ} {τ : ℚ} {𝓡 𝓐 : Graded ℚ X.Lim} {π : ℚ → ℚ → X.Lim → consts X.Lim}

theorem IsModel.thick_free (h : IsModel X ν τ 𝓐 π) {W : Type} [AddCommGroup W] [Module Λ W] (ρ : consts X.Lim →+* Module.End Λ W)
    (l : .ofReal (ν / X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) : (SubquotientModule₂.free ρ π).Thick 𝓐 G X.geometry.toSpace {0} m := by
  refine ⟨⟨h.isRep.map ρ, SubquotientModule₂.stable_top, SubquotientModule₂.stable_bot⟩, fun Ω _ Gen Rel t k => ?_⟩
  obtain le | lt := le_or_gt t τ
  · refine (G.anti_right le_sup_left).trans ?_
    grw [h.len G (fun e => by simp [e, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos h.comes.pos X.tower.v_pos)).ne'] at l) ρ k le, l, Finset.sum_singleton, sub_zero]
  refine (G.eq_zero (iSup₂_le fun p i => map_le_iff_le_comap.2 fun ξ _ => mem_sup_right fun ω _ => ?_)).trans_le bot_le
  simp [h.zero (Graded.mem_sub (p := (p.1, p.2 ω)) (k p (.inl i) ω) t) (.inr lt)]

theorem IsModel.stable_relations (h : IsModel X ν τ 𝓐 π) {k} (P : Presentation X.Lim Λ k) (sub : P.needs 𝓡 ⊆ 𝓐.all) : (P.sheaf π).Stable 𝓡 (P.relations π) := fun a b s m =>
  show P.relations π a ≤ (P.relations π b).comap _ from iSup_le fun r => iSup₂_le fun c l => map_le_iff_le_comap.2 fun w x => by
    obtain ⟨T, -, lies⟩ := h.lies
    have i : ev s ∈ 𝓐.sec (b - a) := sub (.inl ⟨(_, s), m, rfl⟩)
    have i' : ev s ∈ 𝓐.sec (b - P.deg r - (a - P.deg r)) := by simpa
    have j (l) := Graded.mem_sub (sub (.inr ⟨(r, l), rfl⟩))
    refine mem_iSup_of_mem r (mem_iSup_of_mem (π (a - P.deg r) (b - P.deg r) (ev s) * c) (mem_iSup_of_mem (lies_mul ((lies i' (Grand.Variety.lies_ev s)).mono ?_) l) ⟨w, x, ?_⟩))
    · rintro _ (⟨_, ⟨u, rfl⟩, rfl⟩ | ⟨u, -, rfl⟩) ⟨v, e⟩
      exacts [even_ne_odd _ _ (TestsBoundedBy.even.injective e).symm, even_ne_odd _ _ e]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, ← mul_assoc]
    exact Finset.sum_congr rfl fun l _ => by rw [← h.isRep.mul (j l b) i', ← h.isRep.mul i (j l a), (Grand.Variety.commute_evenEmbedding_oddEmbedding ..).eq]

theorem IsModel.thick_row (h : IsModel X ν τ 𝓐 π) {N : SubquotientModule₂ ℚ X.Lim Λ} (o : N.Over 𝓡) (const : ∀ c ∈ consts X.Lim, c ∈ 𝓡.sec 0) {T} {Ψ : ℚ → ℚ → X.Lim → X.Lim}
    (e : ∀ a b, ∀ s ∈ 𝓐.sec (b - a), Ψ a b s = π a b s) (l : .ofReal (ν / X.tower.v) * N.len G T ≤ m) : (N.pull (fun _ => T) Ψ).Thick 𝓐 G X.geometry.toSpace {0} m := by
  have mem (c : consts X.Lim) : c.1 ∈ 𝓡.sec (T - T) := sub_self T ▸ const _ c.2
  let q := (N.bot T).mkQ
  let W := (N.part T).map q
  let act (c : consts X.Lim) : Module.End Λ W := (mapQ _ (N.bot T) (N.act T T c) (o.bot (mem c))).restrict (by
    rintro _ ⟨ξ, x, rfl⟩; exact ⟨_, o.mem_part (mem c) (o.part_le x), rfl⟩)
  have ext {f g : Module.End Λ W} (h : ∀ ξ (x : ξ ∈ N.part T), (f ⟨_, ξ, x, rfl⟩).1 = (g ⟨_, ξ, x, rfl⟩).1) : f = g := by ext ⟨_, ξ, x, rfl⟩; exact h ξ x
  let ρ : consts X.Lim →+* Module.End Λ W := .mk' ⟨⟨act, ext (g := LinearMap.id) fun ξ x => by exact congrArg q (o.eq_of_part x)⟩, fun a b => ext (f := act (a * b)) (g := act a ∘ₗ act b) fun ξ _ => by exact congrArg q (o.act_act (mem a) (mem b) ξ).symm⟩
    fun a b => ext fun ξ _ => congr(q ($(o.add (mem a) (mem b)) ξ))
  have thick := h.thick_free (G := G) (m := m) ρ (by rwa [G.top_bot_subtype, G.map_bot, ker_mkQ])
  have rep := h.isRep
  refine ⟨o.pull ⟨⟨fun x y => by rw [e _ _ _ x, e _ _ _ y, e _ _ _ (add_mem x y), rep.add x y]; rfl,
    fun x y => by rw [e _ _ _ x, e _ _ _ y, e _ _ _ (Graded.mul_mem' x y), rep.mul x y]; rfl⟩, fun x => e _ _ _ x ▸ mem _⟩, fun Ω _ Gen Rel t k => le_of_eq_of_le ?_ (thick.le t k)⟩
  have eq {F} (sub : F ⊆ Gen ∪ Rel) : ((N.pull (fun _ => T) Ψ).span F t).map (q.compLeft Ω) = ((SubquotientModule₂.free ρ π).span F t).map (W.subtype.compLeft Ω) := by
    simp only [SubquotientModule₂.span, Submodule.map_iSup]
    refine iSup_congr fun p => iSup_congr fun i => ?_
    simp only [fun ω => e _ _ _ (Graded.mem_sub (p := (p.1, p.2 ω)) (k p (sub i) ω) t)]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨_, _, ⟨ξ, x, rfl⟩, rfl⟩, trivial, rfl⟩, funext fun _ => congrArg q (o.act_one (mem _) ξ)⟩
    rintro _ ⟨_, ⟨⟨_, ξ, x, rfl⟩, -, rfl⟩, rfl⟩; exact ⟨_, ⟨ξ, o.part_le x, rfl⟩, rfl⟩
  have ker : (.pi .univ fun _ => N.bot T) = (q.compLeft Ω).ker := by ext; simp [funext_iff, q]
  refine (congrArg (G _ <| _ ⊔ ·) ker).trans ?_
  rw [← G.map_map, eq Set.subset_union_left, eq Set.subset_union_right, G.map_eq (f := W.subtype.compLeft Ω) W.injective_subtype.comp_left]; simp

theorem SubquotientModule₂.Thick.quots {R : Type} [Sections R] {Y : Space R} {𝓡 : Graded ℚ R} {N : SubquotientModule₂ ℚ R Λ} {𝒢 k} {J : Fin k → _} (h : N.Thick 𝓡 G Y 𝒢 m)
    (j : ∀ i, N.Stable 𝓡 (J i)) : (N.quots J).Thick 𝓡 G Y 𝒢 (k * m) := ⟨h.toOver.quots j, fun Ω _ Gen Rel t mem => by
  let F (i : Fin k) := (LinearMap.single Λ (fun _ => N.V) i).compLeft Ω
  have eq (X) : (N.quots J).span X t = ⨆ i, (N.span X t).map (F i) := by
    have this (x : Ω → Module.End Λ N.V) (i) : (.pi fun ω => (x ω).compLeft (Fin k)) ∘ₗ .single Λ (fun _ => N.V) i = F i ∘ₗ .pi x :=
      LinearMap.ext fun ξ => funext₂ fun ω => Pi.apply_single (fun _ => x ω) (by simp) i ξ
    simp only [SubquotientModule₂.span, ← iSup_map_single, Submodule.map_iSup, ← map_comp, this, iSup_subtype']; exact iSup_comm
  rw [eq, eq]
  refine (G.iSup_le_sum ..).trans ((Finset.sum_le_sum fun i _ => (G.anti_right ?_).trans ((G.map_le (F i) ..).trans (h.le t mem))).trans (by simp [mul_assoc]))
  rw [Submodule.map_sup]
  refine sup_le_sup (le_iSup (fun i => (N.span Rel t).map (F i)) i) (map_le_iff_le_comap.2 fun ξ x ω o l _ => mem_sup_left ?_)
  obtain rfl | ne := eq_or_ne l i
  · simpa [F] using x ω o
  simp [F, ne]⟩

end FormsAsCovers.Blur.ModuleRanks
