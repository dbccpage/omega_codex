import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.DecayingTerm
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.DimensionCount

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Lin.Sub MulOpposite
open scoped Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] [DecidableEq J] {t q : Width} {h : ℝ} {E : Set Gd}

theorem Slow.area_le_excess_span_section (S : Slow σ J t q h) (p : 0 ≤ h) (U : DisjointFramings K (Option J)) {Z s e} (k : s ∈ U.label.sections U.cocycle)
    (f : Fills U.label.toCuts (.pi .univ (Option.elim' Z fun _ => onLeaf 1 ⁻¹' E)) (U.label.app (boxOp (fun _ => S.y) fun _ => {t})) (s + (e - U.label.app S.op e)))
    (z : MeasurableSet Z) (c : IsCompact E) (root : Z ⊆ (U none).label.window) (leaf : ∀ a : J, E ⊆ onLeaf 1 '' (U a).label.window) {A : Option J → Cell 𝔾}
    (small : (A none).supp ⊆ onLeaf 1 '' Z) (thin : (A none).peak ≤ t) (top : ∀ a : J, ∀ u ∈ E, (u, t) ∈ A a) :
    (1 - h) * (U none).frame.unit * (∏ a : J, (U a).frame.unit * (volume.real E * 𝔾.vol t)) * (A none).area ≤
      exc (U.source.sub (.span _ {s})) (⨆ a, (U a).frame.K (place 1 S.y) (A a)) := by
  refine le_of_tendsto (((A none).tendsto_area_lower.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).const_mul _) (eventually_mem_nhdsWithin.mono fun ε o => ?_)
  obtain ⟨φ, i, a, -, l, -⟩ := exists_stair (ψ := A none) ⟨ε, o, le_rfl⟩
  have := Wronskian.le_excess_of_isStair U (x := fun _ => (1, S.y)) (A := A) (e := e) (φ := Option.elim' φ fun _ => Lists.plateau (G := 𝔾) E t) p (IsOper.id.sub S.isOper) k
    (by erw [Jets.app_sub .id S.isOper, Jets.app_id]; exact f) (Option.rec z fun _ => measurable_onLeaf 1 c.measurableSet)
    (Option.rec root fun a g e => (isOpenEmbedding_onLeaf 1).injective.mem_set_image.1 (leaf a e)) (Option.rec i fun _ => .plateau c.measurableSet c le_rfl t)
    (by
      simp only [_root_.map_one]
      exact Option.rec (fun u τ k => ⟨a u τ k, (Cell.le_peak (a u τ k)).trans thin, small (Cell.mem_supp (a u τ k))⟩) fun a u τ n => by
        obtain ⟨k, rfl⟩ := (mem_plateau (G := 𝔾)).1 n
        obtain ⟨g, -, rfl⟩ := leaf a k
        exact ⟨top a _ k, le_rfl, g, k, rfl⟩)
    fun u n => S.rankLe _ fun a => (n a).subset_singleton_iff.1 fun _ k => Finset.mem_singleton.2 ((mem_plateau (G := 𝔾)).1 k).2
  simp only [Fintype.prod_option, Option.elim', staircaseArea_plateau (G := 𝔾) c.measurableSet S.pos.le] at this
  rw [← mul_assoc, ← mul_assoc, mul_right_comm] at this
  generalize (1 - h) * _ * _ = c at this ⊢
  exact (le_total c 0).elim (fun n => (mul_nonpos_of_nonpos_of_nonneg n (by simp)).trans (exc_nonneg ..)) fun n => (mul_le_mul_of_nonneg_left l n).trans this

omit [DecidableEq J] in
theorem Lifts.fills {L : Label K (Option J → Hs₂) (Option J → Γ) (Option J → LeafGroup)} {Δ t' j s u F y C Y} (l : Lifts L.toCuts Δ t' s F) (d : L.Decays j F) (le : t ≤ t')
    (g : Generates (fun _ => y) (fun _ => t) (.pi .univ fun _ => C) L.toCuts u) (c : MeasurableSet C) (n : C ∈ 𝓝 1) (z : MeasurableSet Y) (sub : Y ⊆ C)
    (ret : ∀ γ : Γ, ∀ g ∈ C, γ • g ∈ C → γ.1⁻¹ ∈ Δ) [DecidableEq J] : ∀ᶠ Z in (𝓝 1).smallSets, MeasurableSet Z →
      Fills L.toCuts (.pi .univ (Option.elim' Z fun _ => Y)) (L.app (boxOp (fun _ => y) fun _ => {t}))
        (L.series j (L.only (.pi .univ (Option.elim' Z fun _ => Y)) F) + (u - s)) := by
  have S : ∀ᶠ Z in (𝓝 1).smallSets, Set.univ.pi (Option.elim' Z fun _ : J => Y) ⊆ .pi .univ fun _ => C :=
    (eventually_smallSets_subset.2 n).mono fun Z l => Set.pi_mono (Option.rec (fun _ => l) fun _ _ => sub)
  have := fills_series (e := u - s) (l := (𝓝 1).smallSets.map fun Z => .pi .univ (Option.elim' Z fun _ => Y)) (isProjection_boxOp (fun _ => y) fun _ => {t}) d
    (.univ_pi fun _ => c) (g.congr (only_mem (.univ_pi fun _ => c) (by convert l.same y fun _ => le using 1; abel))).fills fun γ n => eventually_map.2 (by
      filter_upwards [S, (continuous_inv.tendsto' (1 : LeafGroup) 1 inv_one).image_smallSets.eventually (Cells.eventually_smul_eq (γ none) 1 1)] with Z S k
      rintro ⟨_, a, g, b, rfl⟩
      have e : γ none = 1 := IsFoliation.free (P := Hs₂) (k (g none) ⟨_, b none trivial, by simp⟩ ⟨_, a none trivial, by simp⟩)
      exact box_single (act_mem γ (l.other (fun a => (γ a).1⁻¹) y (fun _ => le) (by simpa [funext_iff, e] using n) fun x => by
        simpa [e] using ret (γ x) _ (S b x trivial) (S a x trivial))))
  filter_upwards [eventually_map.1 this, S] with Z h S k using h (.univ_pi (Option.rec k fun _ => z)) S

variable (J) in
theorem exists_map {r : ℝ} (z : 0 < r) : ∃ V ∈ 𝓝 (1 : Gd), ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t t' q h E} (S : Slow σ J t q h)
    (U : DisjointFramings K (Option J)) {W} (T : U.label.Source (bundle W)), 0 ≤ h → t ≤ t' → q.Pos → (∀ a, r • t' ≤ W a) → (∀ a, r • t' ≤ (U a).w) →
    (∀ j, W none j + (peakDeg m * 2 : ℕ) * q j = ∑ a, (U a).w j + ∑ _ : J, t j / (m + 1)) → IsCompact E → E ⊆ V → 1 ∈ (U none).label.window →
    (∀ a : J, E ⊆ onLeaf 1 '' (U a).label.window) → ∃ f : K.Map Unit Unit, f.image T.space ≤ U.source.space ∧ ∃ N ∈ 𝓝 (1 : Gd),
      ∀ A : Option J → Cell 𝔾, (∀ a : J, ∀ u ∈ E, (u, t) ∈ A a) →
        ((∀ a, (A a).supp ⊆ V ∧ (A a).peak ≤ t') → ∀ x,
          f.image (T.sub (cellsKer U.label.toCuts (Option.elim' x fun _ => (1, S.y)) A)) ≤ ⨆ a, (U a).frame.K (place x.1 x.2) (A a)) ∧
        ((A none).supp ⊆ N → (A none).peak ≤ t → (1 - h) * (U none).frame.unit * (∏ a : J, (U a).frame.unit * (volume.real E * 𝔾.vol t)) * (A none).area ≤
          exc (f.image T.space) (⨆ a, (U a).frame.K (place 1 S.y) (A a))) := by
  obtain ⟨⟨B, term⟩, B', gen⟩ := And.intro (exists_term J z) (exists_generator (Option J) z)
  obtain ⟨O, o, sparse⟩ := (eventually_sparse (B ⊔ B')).exists_mem_of_smallSets
  have far {b} (l : b ≤ B ⊔ B') : Distant b {δ | toTranslationGroup δ ∈ O} := by simpa [Distant] using sparse.mono l le_rfl 1 1
  have one : toTranslationGroup 1 ∈ O := by simpa using mem_of_mem_nhds o
  obtain ⟨O', o', div⟩ := exists_nhds_split_inv o
  obtain ⟨V, v, e, mul⟩ := exists_open_nhds_one_split o'
  refine ⟨V ∩ V⁻¹, inter_mem (v.mem_nhds e) (inv_mem_nhds_one _ (v.mem_nhds e)), @fun σ K _ _ _ t t' q h E S U W T p le Q pos wide sum c small root leaf => ?_⟩
  have C := v.preimage (show Continuous LeafGroup.toTranslationGroup by fun_prop)
  have n := C.mem_nhds (x := 1) (by simpa)
  have Y : onLeaf 1 ⁻¹' E ⊆ LeafGroup.toTranslationGroup ⁻¹' V := fun g k => by simpa [onLeaf] using (small k).2
  have ret (γ : Γ) (g) (a : LeafGroup.toTranslationGroup g ∈ V) (b : LeafGroup.toTranslationGroup (γ • g) ∈ V) : toTranslationGroup γ.1⁻¹ ∈ O := by
    simpa [smul_G, div_eq_mul_inv] using div _ (mul _ a _ e) _ (mul _ b _ e)
  obtain ⟨F, d, l⟩ := term S (w := fun a => (U a).w) (far le_sup_left) one (S.pos.mono le) Q (((S.pos.mono le).smul z).mono (pos _)) wide sum T.sec_mem
  replace d := d.smul (op T.proj)
  replace l := l.smul (op T.proj)
  rw [← map_smul, ← map_smul, T.proj_smul_sec] at l
  have fix : op T.proj • op T.proj • F = op T.proj • F := by rw [smul_smul, ← op_mul, T.proj_mul_proj]
  generalize op T.proj • F = F at d l fix
  have G := (gen (fun _ => S.y) T (far le_sup_right) one S.pos (fun a => (smul_le_smul_of_nonneg_left le z.le).trans (pos a)) (.univ_pi fun _ => C.measurableSet)
    fun γ g a b x => ret _ _ (a x trivial) (b x trivial)).1.mul (isMult_damper q) (isMult_inv_damper q) fun i => funext fun z => mul_inv_cancel₀ (by simp [rootPeak])
  have y := measurable_onLeaf 1 c.measurableSet
  obtain ⟨Z, n, z, f, near, window⟩ := ((l.fills d le G C.measurableSet n y Y ret).and ((eventually_smallSets_subset.2 n).and
    (eventually_smallSets_subset.2 ((U none).label.isOpen_window.mem_nhds root)))).exists_measurable_mem_of_smallSets
  have M : MeasurableSet (.pi .univ (Option.elim' Z fun _ : J => onLeaf 1 ⁻¹' E)) := .univ_pi (Option.rec z fun _ => y)
  replace d := decays_only d M
  have k := U.label.series_mem (j := bundle fun a => (U a).w) (U.label.only (.pi .univ (Option.elim' Z fun _ : J => onLeaf 1 ⁻¹' E)) F)
  obtain ⟨Φ, ap⟩ : ∃ Φ : U.label.End, ∀ u, Φ u = op (T.code u) • U.label.series (bundle fun a => (U a).w)
      (U.label.only (.pi .univ (Option.elim' Z fun _ : J => onLeaf 1 ⁻¹' E)) F) := by
    generalize U.label.series (bundle fun a => (U a).w) _ = s; exact ⟨⟨⟨fun u => op (T.code u) • s, by simp [add_smul]⟩, by simp [mul_smul]⟩, fun _ => rfl⟩
  have e := ap T.sec
  rw [← d.series_smul, ← map_smul, ← Label.Source.proj, fix] at e
  have i {B} (l : B ≤ U.label.sections (bundle W)) := T.sub_map U.source (Φ := Φ) (by rw [e]; exact k) l
  have j := i le_rfl
  rw [T.sub_sections, ← T.span_sec, Submodule.map_span, Set.image_singleton] at j
  refine ⟨_, j.ge.trans (U.source.sub_le _), onLeaf 1 '' Z, by simpa [onLeaf] using (isOpenEmbedding_onLeaf 1).image_mem_nhds.2 n, fun A top =>
    ⟨fun a x => ?_, fun a b => by rw [← j, e]; exact S.area_le_excess_span_section p U k (f z) z c window leaf a b top⟩⟩
  rw [← T.sub_sections_inf, ← i inf_le_left]
  refine (U.source.sub_mono (Submodule.map_le_iff_le_comap.2 fun u m => ?_)).trans ((sub_cellsKer U (fun _ => x) A).trans_le inf_le_right)
  replace l := l.smul (op (T.code u))
  rw [← map_smul, ← map_smul, T.code_smul_sec m.1] at l
  rw [Submodule.mem_comap, ap, ← d.series_smul, ← map_smul]
  refine series_mem_cellsKer (by rw [map_smul]; exact d.smul _) (S.only_mem l m.2 (a · |>.2) M (fun g k b => top b _ (k b trivial)) fun g k u s b δ e => ?_)
  have v (b) := mul _ (show LeafGroup.toTranslationGroup (g b) ∈ V by cases b; exacts [near (k none trivial), Y (k (some _) trivial)]) _ ((a b).1 (s b)).1
  exact Set.mem_of_eq_of_mem (s := O) e (div _ (v b) _ (v none))

end SteinbergForms.Lam.Wronskian
