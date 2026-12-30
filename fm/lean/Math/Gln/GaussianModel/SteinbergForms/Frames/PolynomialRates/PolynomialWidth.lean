import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.BoundedWidth
import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Vanishing

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

theorem eventually_inv_pow {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, p ε) : ∀ᶠ D : ℕ in atTop, ∀ x ≥ (2 : ℝ), p (x ^ D)⁻¹ :=
  ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_forall_ge_atTop (tendsto_inv_atTop_nhdsGT_zero.eventually h)).mono
    fun _ h _ l => h _ (by gcongr)

def Scaling.inner {G : DimGroup} (g : G) : Scaling G where
  scale := 1
  aut := { (MulAut.conj g).symm with
    continuous_toFun := show Continuous fun u => g⁻¹ * u * g by fun_prop
    continuous_invFun := show Continuous fun u => g * u * g⁻¹ by fun_prop }
  scale_pos := Width.pos_one
  preserving := (MeasureTheory.measurePreserving_mul_right _ g).comp (MeasureTheory.measurePreserving_mul_left _ g⁻¹)

@[simp] theorem Scaling.inner_app {G : DimGroup} (g : G) (ψ : Cell G) : (Scaling.inner g).app ψ = g⁻¹ • ψ.about g := by
  ext u a
  simp [show (Scaling.inner g).aut.symm u = g * u * g⁻¹ from rfl, show (Scaling.inner g).scale = 1 from rfl]

namespace Variety.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {T : Frame Ω G P} {A B : Ω.Sub ι} {ε δ : ℝ}

variable (v) in
structure Fills (T : Frame Ω G P) (δ : ℝ) (A : Ω.Sub ι) : Prop where
  dom : v.dom T A
  thin : ∀ᶠ α : Cell G in G.thin, ∃ Y ≤ T.space.pow ι, v.const Y ∧ (rk A - δ) * rk T.space ≤ rk Y ∧ exc Y (T.mark v.pt α A) ≤ δ * (T.unit * α.area)

omit [IsRich Ω] in
theorem Fills.mono (h : v.Fills T δ A) (l : δ ≤ ε) : v.Fills T ε A := ⟨h.dom, h.thin.mono fun α ⟨Y, a, b, c, d⟩ =>
  ⟨Y, a, b, by nlinarith [rk_nonneg T.space], d.trans (mul_le_mul_of_nonneg_right l (mul_nonneg T.unit_pos.le α.area_nonneg))⟩⟩

theorem Fills.act {g : G} (h : v.Fills (T.translate g⁻¹) δ A) (m : T ∈ v.frames) : v.Fills T δ (v.act g A) :=
  ⟨v.dom_act h.dom g, ((Scaling.inner g⁻¹).tendsto_app_thin.eventually h.thin).mono fun α ⟨Y, l, c, r, e⟩ => by
    have a := h.dom.1
    have m' := v.translate_mem m g⁻¹
    have k := v.field_K m' ((Scaling.inner g⁻¹).app α)
    rw [Frame.excess_mark_right _ _ _ l, ← (v.act g).exc_apply_apply (v.const_le c) (by in_class), v.act_const g c, PHom.map_sup _ a (by in_class), PHom.map_pow _ k,
      v.act_K g m', Frame.K_smul, T.translate_K] at e
    refine ⟨Y, l, c, by rwa [(v.act g).rk_eq a], ?_⟩
    rw [T.excess_mark_right _ _ l]
    simpa [← translate_about, about_about] using e⟩

section
omit [IsRich Ω]
variable (m : T ∈ v.frames) (p : 0 < δ)
include m p

variable (ι) in
theorem thin_rk_le : ∀ᶠ α : Cell G in G.thin, ∀ {Y A : Ω.Sub ι} {ε}, v.const Y → Y ≤ T.space.pow ι → On T.sitesᶜ A →
    exc Y (T.mark v.pt α A) ≤ ε * (T.unit * α.area) → rk Y ≤ (rk A + ε + δ) * rk T.space := by
  have := Fintype.ofFinite ι
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [thin_full m e, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α full f z Y A ε c l o near
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  rw [pad, Sys.hull_sys, S.exc_K f, le_div_iff₀ (by positivity), mul_assoc,
    show G.vol T.width / α.area * (T.unit * α.area) = rk T.space by rw [T.rk_space]; field] at full
  have key (s : Finset ι) (h : ∀ x ∈ Y, ∀ i ∉ s, x i = 0) :
      rk Y ≤ G.vol T.width / α.area * exc Y ((T.K v.pt α).pow ι) + s.card * η * rk T.space := by
    clear near
    induction s using Finset.cons_induction generalizing Y with
    | empty => simp [exc, show Y = ⊥ from le_bot_iff.1 fun x i => funext fun j => h x i j (by simp)]
    | cons i s n ih =>
      let F : Ω.Map ι Unit := .ofMat (.pull fun _ => i)
      have app x : F x = fun _ => x i := by ext; simp [F]
      have pow (N : Ω.Sub Unit) : N.pow ι ≤ F.preimage N := fun x h => Lin.Map.mem_preimage.2 (app x ▸ mem_pow.1 h i)
      have k : v.const F.graph := Class.HasMap.ofMat _
      have a := ih (Y := Y ⊓ F.ker) (v.const.inf c (Class.relPreimage _ k (Class.bot _))) (inf_le_of_left_le l) fun x ⟨y, z⟩ j o => by
        obtain rfl | e := eq_or_ne j i
        exacts [congrFun ((app x).symm.trans (Lin.Map.mem_preimage.1 z)) (), h x y j (by simp [e, o])]
      have b := full.trans (rawHull_le (K := F.image Y) (by positivity) (Class.relImage _ k c))
      grw [excess_of_ge₂ (Lin.Map.image_le_iff.2 (l.trans (pow _))), ← IsEnergyMinimisingPair.excess_preimage₅,
        ← sup_le (pow _) (inf_le_of_right_le (a := Y) (b := F.ker) (F.preimage_mono bot_le)), Hulls.exc_sup_eq_sub_of_le inf_le_left] at b
      rw [Finset.card_cons]; push_cast; linarith [F.rk_exact Y]
  grw [key .univ (by simp), excess_triangle₄ _ (T.mark v.pt α A), near, S.excess_mark_kernel f _ o, T.rk_space, Finset.card_univ, small]
  exact le_of_eq (by field)

theorem fills_const (c : v.const A) (o : On T.sitesᶜ A) : v.Fills T δ A := ⟨v.dom_const c o, .of_forall fun α =>
  ⟨_, inf_le_right, v.const.inf c (Class.pow _ (v.const_space m)), by rw [rk_inf_pow (Frame.off_indep_space o)]; nlinarith [rk_nonneg T.space],
    (excess_eq_zero₂.2 le_sup_right).trans_le (mul_nonneg p.le (mul_nonneg T.unit_pos.le α.area_nonneg))⟩⟩

theorem Fills.inf : v.Fills T δ A → v.Fills T δ B → v.Fills T (5 * δ) (A ⊓ B) := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨by in_class, by
  filter_upwards [h, k, thin_rk_le ι m p] with α ⟨Y, l, c, r, e⟩ ⟨Z, l', c', r', e'⟩ share
  have s := Hulls.excess_submodular₄ Y (T.mark v.pt α A) Z (T.mark v.pt α B)
  rw [← T.mark_sup _ _ a.2 b.2, ← T.mark_inf _ _ a.2 b.2] at s
  have := share (ε := 2 * δ) (v.const.sup c c') (sup_le l l') (Class.sup _ a b).2 (by linarith [exc_nonneg (Y ⊓ Z) (T.mark v.pt α (A ⊓ B))])
  exact ⟨_, inf_le_of_left_le l, v.const.inf c c', by linear_combination this + r + r' + rk T.space * rk_sup_add_inf A B - rk_sup_add_inf Y Z,
    by linarith [exc_nonneg (Y ⊔ Z) (T.mark v.pt α (A ⊔ B)), (exc_nonneg ..).trans e]⟩⟩

theorem Fills.map (f : Mat ι κ) : v.Fills T δ A → v.Fills T (5 * δ) (A.map f) := fun ⟨a, h⟩ => ⟨by in_class, by
  filter_upwards [h, thin_rk_le ι m p] with α ⟨Y, l, c, r, e⟩ share
  have k : v.dom T (Lin.Sub.ker f) := by in_class
  have := share (Y := Y ⊓ Lin.Sub.ker f) (by in_class) (inf_le_of_left_le l) (Class.inf _ a k).2 (by
    rw [T.mark_inf _ _ a.2 k.2, Jets.excess_inf_of_le₅ (le_sup_of_le_right (by order))]; exact (excess_mono₃ inf_le_left le_rfl).trans e)
  have x (A : Ω.Sub ι) : rk (A.map f) = rk A - rk (A ⊓ Lin.Sub.ker f) := by rw [← excess_eq_rank_sub_rank_inf₂, Jets.excess_comap_eq, excess_bot₂]
  refine ⟨Y.map f, map_le_iff.2 (l.trans (pow_le_comap ..)), by in_class, by rw [x, x]; nlinarith [rk_nonneg T.space], ?_⟩
  grw [← Jets.excess_comap_eq, ← map_le_iff.1 (T.map_mark_le ..)]
  linarith [(exc_nonneg ..).trans e]⟩

theorem Fills.comap (f : Mat κ ι) : v.Fills T δ A → v.Fills T (5 * δ) (A.comap f) := fun ⟨a, h⟩ => ⟨by in_class, by
  filter_upwards [h, thin_rk_le ι m p] with α ⟨Y, l, c, r, e⟩ share
  have t := v.const_space m
  have k : v.dom T (Lin.Sub.map f ⊤) := by in_class
  have := share (Y := (T.space.pow κ).map f ⊔ Y) (ε := δ) (by in_class) (sup_le (map_le_iff.2 (pow_le_comap ..)) l) (Class.sup _ k a).2 (by
    grw [T.mark_sup _ _ k.2 a.2, excess_sup_sup, ← T.map_mark_le, T.mark_top, excess_self₃, e, zero_add])
  refine ⟨T.space.pow κ ⊓ Y.comap f, inf_le_left, by in_class, ?_, ?_⟩
  · have x := Jets.excess_comap_eq f (T.space.pow κ) Y
    have y := Jets.excess_comap_eq f ⊤ A
    rw [excess_eq_rank_sub_rank_inf₂, exc] at x y
    simp only [rk_pow, top_inf_eq, rk_top] at x y
    nlinarith [rk_nonneg T.space, congr(rk T.space * $y)]
  · grw [T.mark_comap _ _ a.2, Jets.excess_inf_of_le₅ inf_le_left, Jets.excess_comap_eq, map_le_iff.2 inf_le_right]
    linarith [(exc_nonneg ..).trans e]⟩

theorem Absorbs.relations {A} (h : v.Absorbs δ T (sys ⊤ A)) (o : On T.sitesᶜ A) (pos : 0 < exc ⊤ A) : ∀ᶠ α : Cell G in G.thin, ∃ Y ≤ T.space,
    v.const Y ∧ exc T.space Y ≤ (1 + δ) * exc ⊤ A * rk T.space ∧ exc Y (T.mark v.pt α A) ≤ 2 * δ * exc ⊤ A * (T.unit * α.area) := by
  filter_upwards [h, thin_full m p, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α hi lo f z
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  have i := isMinimiser (Λ := 2 * (G.vol T.width / α.area)) (v.const_space m) (by positivity) (T.K v.pt α ⊔ A)
  generalize minimiser v.const _ T.space _ = Y at i
  replace lo := lo.trans (Sys.hull_le_mul (F := ⊤) v.rich (v.source_pad m α) (Sys.over_sys.2 ⟨Class.top _, trivial, pos⟩) (by positivity))
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f, pad, sys_mul T.on_space (T.on_K ..) (Class.top _) o, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, inf_top_eq] at lo hi
  grw [rawHull_le (by positivity) i.mem] at lo
  rw [i.eq] at hi
  refine ⟨Y, i.le, i.mem, ?_, ?_⟩
  · grw [← exc_nonneg Y] at hi
    rw [T.rk_space]; linear_combination (norm := (apply le_of_eq; field)) hi * (T.unit * α.area * exc ⊤ A)
  · rw [T.excess_mark_right _ _ (by simpa using i.le), pow_unit, sup_comm]
    linear_combination (norm := (apply le_of_eq; field)) (hi + lo) * (T.unit * α.area ^ 2 * exc ⊤ A / G.vol T.width)

end

variable (v) in
def Filled (A : ℝ → Ω.Sub ι) : Prop := ∃ C : ℕ, ∀ᶠ R in Site.large, ∀ x ≥ (2 : ℝ), ∀ s > 0, ∀ T ∈ v.frames, Disjoint T.sites R →
  (∀ i, s * x ^ C ≤ T.width i) → v.Fills T x⁻¹ (A s)

omit [IsRich Ω]

theorem Filled.imp {μ : Type} [Finite μ] {A : ℝ → Ω.Sub ι} {B : ℝ → Ω.Sub κ} {X : ℝ → Ω.Sub μ}
    (h : ∀ {T δ s}, T ∈ v.frames → 0 < δ → v.Fills T δ (A s) → v.Fills T δ (B s) → v.Fills T (5 * δ) (X s)) : v.Filled A → v.Filled B → v.Filled X :=
  fun ⟨C, a⟩ ⟨D, b⟩ => ⟨4 * (C + D), by
    filter_upwards [a, b] with R a b x l s p T m d w
    have pow := pow_le_pow_left₀ zero_le_two l
    have two : 2 ≤ x ^ 4 := by linarith [pow 4]
    have le {n} (h : n ≤ C + D) i : s * (x ^ 4) ^ n ≤ T.width i := by grw [← w, pow_mul, h]; linarith
    exact (h m (by positivity) (a _ two s p T m d (le (by omega))) (b _ two s p T m d (le (by omega)))).mono (by field_simp; linarith [pow 3])⟩

variable {K : Lin} [Tensor K] (j : ℝ → SitedFieldEmbedding K Ω)

theorem filled_const {X : K.Sub ι} (c : ∀ s, v.const (j s X)) : v.Filled (j · X) :=
  ⟨0, (eventually_on X).mono fun _ o _ _ s _ _ m d _ => fills_const m (by positivity) (c s) (by simpa using On.compl o d)⟩

variable (v) in
def filled : Class K where
  Mem X := v.Filled (j · X)
  top := filled_const j (by simp)
  inf a b := a.imp (fun m p a b => by simpa using a.inf m p b) b
  map a := a.imp (fun m p a _ => by simpa using a.map m p _) a
  comap a := a.imp (fun m p a _ => by simpa using a.comap m p _) a

theorem HasPolynomialWidth.filled {X : K.Sub Unit} : v.HasPolynomialWidth (fun s => sys ⊤ (j s X)) → v.Filled (j · X) := fun ⟨C, h⟩ =>
  ⟨(2 * G.m + 4) * (C + 1), (eventually_on X).mono fun R o x l s p T m d w => by
    have big : 2 ^ (2 * G.m) * 8 * x ≤ x ^ (2 * G.m + 4) := by rw [_root_.pow_succ x, _root_.pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num]; gcongr
    have one := one_le_pow₀ (n := 2 * G.m) (one_le_two (α := ℝ))
    rw [pow_mul] at w
    generalize x ^ (2 * G.m + 4) = y at *
    have two : 2 ≤ y := by nlinarith
    replace h := h y two s p
    replace o : On T.sitesᶜ (j s X) := by simpa using On.compl o d
    have ⟨_, a, pos⟩ := Sys.over_sys.1 h.over
    have le : x⁻¹ * exc ⊤ (j s X) ≤ x⁻¹ := mul_le_of_le_one_right (by positivity) ((excess_le_rk₂ ..).trans (by simp))
    refine ⟨⟨a, o⟩, ((h.absorbs (b := y⁻¹) (δ := x⁻¹ / 2) m ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      (fun i => by grw [← w]; exact le_of_eq (by field)) (by field_simp; nlinarith)).relations m (by positivity) o pos).mono
        fun α ⟨Y, i, c, r, e⟩ => ⟨Y, by simpa, c, ?_, e.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg T.unit_pos.le α.area_nonneg))⟩⟩
    rw [excess_of_ge₂ i] at r
    have : exc ⊤ (j s X) = 1 - rk (j s X) := by simp [excess_of_ge₂]
    nlinarith [rk_nonneg T.space, show 0 < x⁻¹ by positivity]⟩

theorem HasRates.hasPolynomialWidth_sys {X : K.Sub Unit} (h : v.HasRates (j · X)) (a : ∀ s, v.field (j s X)) (pos : 0 < exc ⊤ X) : v.HasPolynomialWidth fun s => sys ⊤ (j s X) := by
  obtain ⟨C, h⟩ := h.sections
  obtain ⟨D, h, small⟩ := (((tendsto_add_atTop_nat 2).eventually (eventually_inv_pow h)).and
    (eventually_inv_pow (Ioc_mem_nhdsGT (show 0 < exc ⊤ X / 108 by positivity)))).exists
  refine ⟨(D + 2) * C + 2, fun x l s p => ?_⟩
  obtain ⟨T, m, w, o, Y, le, c, r, thin⟩ := h x l s p
  have e : 0 < x⁻¹ / 6 := by positivity
  obtain ⟨α, near, lo, f, z⟩ := (thin.and_eventually ((thin_full m (pow_pos e 2)).and ((S.thin_fits (v.subset m)).and Cell.thin_ne_zero))).exists
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  have rank : exc ⊤ (j s X) = exc ⊤ X := by simp [exc]
  have y := Sys.over_sys.2 ⟨v.const.top, a s, rank ▸ pos⟩
  refine ⟨y, _, (v.width_pad' m f z).mono fun i => ?_, (covers_of_absorbs v.rich (v.over_pad m f z) y e (by field_simp; linarith)
    (by rw [v.size_pad, v.rank_pad f]; field) lo ?_).mono (by linarith)⟩
  · change 3 * T.width i ≤ _
    grw [w, show 3 ≤ x ^ 2 by nlinarith, inv_pow, div_inv_eq_mul]; exact le_of_eq (by ring)
  rw [T.excess_mark_right _ _ (by simpa), pow_unit, sup_comm] at near
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f, pad, sys_mul T.on_space (T.on_K ..) (Class.top _) o, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, inf_top_eq, rank]
  grw [rawHull_le (by positivity) c, near, excess_of_ge₂ le, ← r, T.rk_space, _root_.pow_add, mul_inv, (small x l).2,
    show rk (j s X) = 1 - exc ⊤ X by simp [excess_of_ge₂]]
  exact le_of_eq (by field)

end Variety.Var
end SteinbergForms
