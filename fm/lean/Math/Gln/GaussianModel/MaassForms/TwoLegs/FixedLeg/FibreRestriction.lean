import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.TwoLegFunctions
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Motives.Ramps.Means

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Rules
open GaussianFoundations.Fibres (corank sec)

variable {L Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {Z : Flow} {ι : Type} [Finite ι] {T : Set Site} {r e ε : ℝ}

def Fills (T : Set Site) (r e : ℝ) (S : Ω.Sub ι) : Prop := ∀ Y, On T Y → r * corank Y - e ≤ exc S Y

open Nullstellensatz GaussianFoundations.Flag Motives.RampLaws in
theorem exists_best [Complete Ω] (S : Ω.Sub ι) (T : Set Site) (r : ℝ) : ∃ E, On T E ∧ ∀ {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') Y,
    On T Y → rk (j S ⊓ Y) - r * rk Y ≤ rk (S ⊓ E) - r * rk E := by
  refine ⟨_, shadow_on (Shadow.lawSupportedIn_ind S) T r, fun j Y o => ?_⟩
  have s := isShadow_shadow (Shadow.lawSupportedIn_ind (j S)) T
  have step : shadow T (ind (j S)) r = j (shadow T (ind S) r) := by simpa using congr($(shadow_img (Shadow.lawSupportedIn_ind S) j T) r)
  have a := s.le o; have b := s.eq r
  have d := meanOn_sub_le (y := shadow T (ind (j S))) (z := 0) (c := r) (bot_le (a := Y))
  rw [meanOn_apply_eq_mul_rk_add_excess (y := shadow _ _), step] at b
  simp only [meanOn_ind, meanOn_bot, meanOn_zero, rk_bot, ← Hom.map_inf, Emb.rk_eq] at a b d
  linarith

theorem fills_iff [Complete Ω] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') {S : Ω.Sub ι} : Fills T r e (j S) ↔ Fills T r e S := by
  refine ⟨fun h Y o => by simpa [corank] using h _ (j.on o), fun h Y o => ?_⟩
  obtain ⟨E, on, best⟩ := exists_best S T r
  specialize h E on
  rw [corank, excess_eq_rank_sub_rank_inf₂] at h ⊢
  rw [Emb.rk_eq]; linarith [best j Y o]

theorem exists_cancelled [Complete Ω] [Complete Ω'] {F : SubField Ω} {D : Ω.Sub Unit} (m : F D) (T : Set Site) (r : ℝ) : ∃ E, F E ∧
    ∀ (σ : PartialFieldEmb F Ω') X Q, On T X → On Tᶜ Q → rk Q = r → dist (σ E) X * (1 - r) ≤ 2 * dist (σ D) (X ⊔ Q) := by
  obtain ⟨D, rfl⟩ := F.exists_incl m
  obtain ⟨E, on, best⟩ := exists_best D T ((1 + r) / 2)
  refine ⟨_, F.incl_mem E, ?_⟩
  rintro σ X Q x q rfl
  specialize best σ.toSitedFieldEmbedding X x
  rw [← σ.toSitedFieldEmbedding.rk_eq (D ⊓ E), ← σ.toSitedFieldEmbedding.rk_eq E, Hom.map_inf] at best
  replace on := σ.toSitedFieldEmbedding.on on
  simp only [← σ.toFEmb_apply]
  generalize σ.toSitedFieldEmbedding D = D, σ.toSitedFieldEmbedding E = E at *
  have a : exc E (X ⊔ Q) = exc E X * (1 - rk Q) := by
    simpa [exc, ← sup_sup_distrib_right, sup_assoc] using excess_sup_pow₂ (On.indep_compl on q) (On.indep_compl x q)
  have b := excess_triangle₄ E D (X ⊔ Q); have d := excess_mono₃ (le_sup_left (a := X) (b := Q)) (le_refl D)
  rw [excess_eq_rank_sub_rank_inf₂ E D, inf_comm] at b; rw [excess_eq_rank_sub_rank_inf₂ X D, inf_comm] at d
  rw [dist_eq_two_mul_excess E, dist_eq_excess_add_excess]; linarith

theorem Fills.map [Complete Ω] [Complete Ω'] {F : SubField Ω} {S : Ω.Sub ι} (h : Fills T r e S) (σ : PartialFieldEmb F Ω') (m : F S) : Fills T r e (σ S) := by
  obtain ⟨S, rfl⟩ := F.exists_incl m
  exact (fills_iff σ.toSitedFieldEmbedding).2 ((fills_iff _).1 h)

variable [World L] [Sheaves L] [Places L] {c : Curve L Z} {y : c.Point} {S X X' : L.Sub ι}

theorem exists_pure (fine : y.Fine) : ∃ (Ω : Lin) (_ : Tensor Ω) (p : Galois.Point L Ω) (x : c.Valued Ω), (∀ u ∈ c.periods x, Z.pos u = 0) ∧
    ∃ s, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), x X = p (c.tr s X) ∧ (y.Dom X → x X = x (y X)) := by
  obtain ⟨v, pos, -⟩ := fine.exists_place (p := fun _ => True) (by simp)
  have e {ι : Type} [Finite ι] {X : L.Sub ι} (d : y.Dom X) : translate (c.place v) (y.offset v)⁻¹ X = translate (c.place v) (y.offset v)⁻¹ (y X) := by
    simp [(y.pure_of_unit pos).val_tr _ d, y.const]
  refine ⟨_, _, ⟨Places.val v, Places.val_perm v⟩, _, fun u h => ?_, _, fun X => ⟨rfl, e⟩⟩
  specialize h _ (c.alg_code 1)
  rw [c.tr_code, e (y.dom_code _), e (y.dom_code _)] at h
  simpa using congrArg Z.pos (c.injective ((y.emb.eq_iff (y.dom_code _) (y.dom_code _)).1 (((translate (c.place v) _).const.eq_iff (y.const _) (y.const _)).1 h)))

variable (y) in
def leg : Option Z → GaussianFoundations.PPoint ⊥ y.Dom L
  | none => .ofPEmb (.id _) bot_le fun _ _ _ => rfl
  | some u => .ofPEmb (u • y).emb bot_le fun g X _ => (u • y).map_perm g X

variable (fine : y.Fine) (g : Mat ι Unit)
include fine

theorem tendsto_forms {Ψ Ψ' : Option Z → L.Sub ι} (h : forms c.C.toClass (leg y) Ψ) (h' : forms c.C.toClass (leg y) Ψ') :
    Tendsto (fun u => exc (Ψ (some u)) (Ψ' (some u))) (far Z) (𝓝 (exc (Ψ none) (Ψ' none))) := by
  suffices t : ∀ {Ψ : Option Z → L.Sub ι}, forms c.C.toClass (leg y) Ψ → Tendsto (fun u => rk (Ψ (some u))) (far Z) (𝓝 (rk (Ψ none))) from
    (t (Families.sup _ h h')).sub (t h')
  rintro Ψ ⟨κ, _, Y, X, f, m, x, eq⟩
  obtain ⟨Ω, _, _, p, free, _, e⟩ := exists_pure fine
  have t {C} (h : c.C C) : Tendsto (fun u => exc (y (c.tr u X)) C) (far Z) (𝓝 (exc X C)) := (tendsto_excess₂ free (y.alg x) (c.alg_of_const h)).congr fun u => by
    rw [translate_apply, translate_apply, (e _).2 (y.dom_tr u x), c.tr_const h]; exact p.const.exc_apply_apply (y.const _) h
  simp only [eq, rk_form]
  exact (t (by in_class)).sub (t m)

theorem tendsto_jets {k} {D K : L.Sub (Fin k)} (h : c.C D) (d : y.Dom K) (s : y.Dom S) (x : y.Dom X) :
    Tendsto (fun u => exc D (y (c.tr u K ⊔ ((S ⊓ c.tr u X).map g).pow _))) (far Z) (𝓝 (exc D (K ⊔ ((y S ⊓ X).map g).pow _))) := by
  refine (tendsto_forms fine (forms_const h) (Families.sup _ (forms_moved d) (Families.pow _ (forms_map (y.const S) x g)))).congr fun u => ?_
  have a := y.dom_tr u x
  rw [y.emb.map_sup (y.dom_tr u d) (by in_class), y.emb.map_pow (by in_class), y.emb.map_map g (by in_class), y.emb.map_inf s a]; rfl

theorem tendsto_pair (s : y.Dom S) (x : y.Dom X) (x' : y.Dom X') :
    Tendsto (fun u => exc ((S ⊓ c.tr u X).map g) ((S ⊓ c.tr u X').map g)) (far Z) (𝓝 (exc ((y S ⊓ X).map g) ((y S ⊓ X').map g))) := by
  refine (tendsto_forms fine (forms_map (y.const S) x g) (forms_map (y.const S) x' g)).congr fun u => .symm ?_
  have a := y.dom_tr u x; have b := y.dom_tr u x'
  rw [← y.emb.exc_apply_apply (by in_class) (by in_class), y.emb.map_map g (by in_class), y.emb.map_map g (by in_class), y.emb.map_inf s a, y.emb.map_inf s b]; rfl

theorem exists_preimage (s : y.Dom S) (d : y.Dom X) (b : Bdl X) (oS : On c.σ.sitesᶜ S) (oX : On c.σ.sitesᶜ X) {k : ℕ} (pos : 0 < k) :
    y.emb.range (sec c.σ k ((y S ⊓ X).map g)) := by
  obtain ⟨R, n, o⟩ := exists_on_family fun i : Bool => bif i then S else X
  obtain ⟨f, rfl, dis⟩ := exists_frame c pos n
  have o₁ : On f.Sᶜ S := On.mono (o true) dis.subset_compl_left; have o₂ : On f.Sᶜ X := On.mono (o false) dis.subset_compl_left
  set A := (y S ⊓ X).map g
  have a : c.Alg A := Class.map _ (Class.inf _ (c.alg_of_const (y.const _)) (y.alg d))
  have off : On f.sitesᶜ A := by rw [Frame.sites, Set.compl_union]; exact Class.map _ (Class.inf _ (y.on (On.inter oS o₁)) (On.inter oX o₂))
  have good : f.Good A := ⟨⟨c.reg_of_alg a, off⟩, Bdl.map (Bdl.inf (y.isBundle_point_apply _) b)⟩
  set Γ := sec c.σ f.k A
  have closed := y.emb.closed_range y.closed
  refine (closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (f.k : ℝ)
  obtain ⟨Q, ⟨q, oQ⟩, max⟩ := Nullstellensatz.Shadow.exists_max (P := fun Q => (y.emb.range ⊓ On f.Sᶜ) Q) (d := fun Q => rk (Γ ⊓ Q) - η * rk Q) (b := rk Γ)
    (by constructor <;> intros <;> in_class) (closed.inf (On.closed _) _) (by fun_prop)
    (fun Q _ => (sub_le_self _ (mul_nonneg p.le (rk_nonneg _))).trans (rk_mono inf_le_left)) fun X Y _ _ => by
      rw [inf_inf_distrib_left]
      linear_combination η * rk_sup_add_inf X Y - rk_sup_add_inf (Γ ⊓ X) (Γ ⊓ Y) + rk_mono (le_inf_sup (a := Γ) (b := X) (c := Y))
  have const : c.C Q := q.elim fun _ h => h.2 ▸ y.const _
  have key {α} (h : IsProfile α) : η * exc Q (c.K f.k α ⊔ A.pow _) ≤ exc Γ (c.K f.k α ⊔ A.pow _) := by
    have t {D} (m : c.C D) := tendsto_jets fine g m (fine.dom_K h f.k) s d
    suffices H : ∀ B, y.Dom B → On f.Sᶜ B → η * exc Q (y B) ≤ exc Γ (y B) from
      le_of_tendsto_of_tendsto' ((t const).const_mul η) (t (Fibres.const_sec ..)) fun u =>
        H _ (Class.sup _ (y.dom_tr u (fine.dom_K h _)) (Class.pow _ (Class.map _ (Class.inf _ s (y.dom_tr u d)))))
          (Class.sup _ (c.on_tr u (f.off (c.on_K _ _))) (Class.pow _ (Class.map _ (Class.inf _ o₁ (c.on_tr u o₂)))))
    intro B m o
    have := excess_inf_le₂ Γ Q (y B)
    specialize max (Q ⊓ y B) (Class.inf _ ⟨q, oQ⟩ ⟨⟨B, m, rfl⟩, y.on o⟩)
    simp only [excess_eq_rank_sub_rank_inf₂] at this ⊢
    linarith
  have le : pack f.Φ Q ≤ f.Γ A := f.factor.of_values a good.2 off (Class.pack _ f.const const) fun ε e =>
    (values a good.2 (On.mono off f.sub_σ) (mul_pos (mul_pos p f.pos) e)).imp fun δ h => ⟨h.1, fun α t => le_of_mul_le_mul_left (by
      simpa only [← excess_pack f oQ off, mul_assoc] using! (key t.1).trans (h.2 α t _)) (mul_pos p f.pos)⟩
  rw [f.Γ_eq good le_rfl rfl] at le
  replace le : Q ≤ Γ := (f.packing.packs.pack_le_iff (f.indep oQ).base (f.indep (Class.reindex _ (f.off_Γ (f.dom_sheaf good)))).base f.packing.base_ne_bot).1 le
  specialize max ⊤ (Class.top _)
  simp only [inf_top_eq, inf_eq_right.2 le, rk_top, Nat.card_fin] at max
  exact ⟨Q, q, by rw [dist_comm, dist_of_le le]; linarith [mul_nonneg p.le (rk_nonneg Q)]⟩

omit fine in
variable (c) in
theorem exists_sections (s : c.Alg S) (a : c.Alg X) (b : Bdl X) (oS : On c.σ.sitesᶜ S) (oX : On c.σ.sitesᶜ X) (e : 0 < ε) {M : Set Z}
    (inv : ∀ m ∈ M, ∃ᶠ u in far Z, exc ((S ⊓ c.tr (m * u) X).map g) ((S ⊓ c.tr u X).map g) ≤ ε) :
    ∀ᶠ δ in 𝓝 0, ∀ α, IsProfile α → 0 < mass α → (∀ z, α z ≤ δ) → α.support ⊆ Metric.thickening δ M → ∀ᶠ k in atTop,
      ∃ (S' : L.Sub (Fin k)) (r : ℝ), c.Alg S' ∧ Fills c.σ.sites (r - ε) (ε * mass α) S' ∧
        ∀ᶠ u in far Z, rk ((S ⊓ c.tr u X).map g) ≤ r + ε ∧ exc S' (c.tr u (c.K k α) ⊔ ((S ⊓ c.tr u X).map g).pow _) ≤ 4 * ε * mass α := by
  obtain ⟨y, fine, dS, dX⟩ := (Curve.fine.and ((c.eventually_dom s).and (c.eventually_dom a))).exists
  have const := c.alg_of_const (y.const S)
  let A := (y S ⊓ X).map g
  have alg : c.Alg A := Class.map _ (Class.inf _ const a)
  have bdl : Bdl A := Bdl.map (Bdl.inf (y.isBundle_point_apply _) b)
  have off : On c.σ.sitesᶜ A := Class.map _ (Class.inf _ (y.on oS) oX)
  obtain ⟨δ₁, d₁, val⟩ := values_of_low alg bdl off e
  obtain ⟨δ₂, d₂, close⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr A) ε e
  filter_upwards [eventually_le_nhds d₁, eventually_le_nhds d₂] with δ l₁ l₂ α prof heavy low supp
  replace val := val (η := ε + ε) prof (fun z => (low z).trans l₁) alg off fun z n => by
    obtain ⟨m, mem, d⟩ := Metric.mem_thickening_iff.1 (supp n)
    refine (excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans (close (d.trans_le l₂)).le) ?_)
    rw [(c.tr m).map_map g (Class.inf _ const a), (c.tr m).map_inf const a, c.tr_const (y.const _)]
    exact le_of_tendsto_of_frequently (tendsto_pair fine g dS (y.dom_tr m dX) dX) (by simpa only [c.tr_tr] using inv m mem)
  obtain ⟨Ω, _, p, x, -, u, h⟩ := exists_pure fine
  filter_upwards [eventually_gt_atTop 0, enough (Ω := Ω) alg bdl off e (mul_pos e heavy)] with k pos enough
  obtain ⟨S', dom, (eq : y S' = _)⟩ := exists_preimage fine g dS dX b oS oX pos
  refine ⟨S', rk A, y.alg dom, ?_, ?_⟩
  · suffices h : Fills c.σ.sites (rk A - ε) (ε * mass α) (c.tr u S') by
      simpa using show Fills _ _ _ (c.tr u⁻¹ _) from
        h.map (F := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩) ⟨c.tr u⁻¹, fun _ _ _ => c.tr_perm ..⟩ (c.alg_tr u (y.alg dom))
    intro Y o
    grw [← p.excess_spec_le, ← (h S').1, (h S').2 dom, eq, ← enough x _ (p.on o)]; simp [corank]
  have dα := fine.dom_K prof k
  have t := tendsto_pair fine g dS dX (Class.bot _)
  simp only [PHom.map_bot, inf_bot_eq, Lin.Sub.map_bot, excess_bot₂] at t
  filter_upwards [t.eventually_le_const (lt_add_of_pos_right _ e), (tendsto_jets fine g (y.const S') dα dS dX).eventually_le_const (u := 4 * ε * mass α)
    (by grw [eq, val]; linarith [mul_pos e heavy])] with u h h'
  have := y.dom_tr u dX; have := y.dom_tr u dα
  exact ⟨h, by rwa [y.emb.exc_apply_apply dom (by in_class)] at h'⟩

end Maass.Legs.Frozen
