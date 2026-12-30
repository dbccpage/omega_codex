import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.OuterMultipliersFactor
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.TranslateIdeal

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg poles)
open scoped MatrixGroups
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} (X : Setup v)
  {U Z Z' : Set Site} {w : Width} {Φ : Width →L[ℝ] Width} (σ : Equiv.Perm Site)
set_option linter.unusedSectionVars false

theorem fn_ext {x y : Fn v} (h : x.1.graph = y.1.graph) : x = y := Subtype.ext (by simpa [-SetLike.coe_eq_coe] using h)

variable (v) in
theorem exists_shift (g : G) : ∃ τ : Fn v →ₙ* Fn v, ∀ x, (τ x).1.graph = perm σ (v.act g x.1.graph) := by
  obtain ⟨f, e⟩ := exists_op (v.act g).toPartialRankEmbedding
  choose y h using fun x => SteinbergForms.Sections.exists_op (f x)
  have m (x : Fn v) : v.field x.1.graph := x.2
  have k (x) : (σ • y x).graph = perm σ (v.act g x.1.graph) := by simp [h, e]
  exact ⟨⟨fun x => ⟨σ • y x, show v.field _ from k x ▸ (by simpa using v.act.mem g (m x))⟩, fun x z => fn_ext ((by simp [k, Op.graph_mul, m]))⟩, k⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

variable {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {C : ∀ i, StretchedReading₂ v (Y i)}
  {E : ℕ × I → Filling.Divisor n} {F z : BoundedOperatorFamily fun j : ℕ × I => Y j.2} {X}

set_option maxHeartbeats 800000 in
theorem Setup.Factor.move (f : X.Factor Z w 𝒰 C E F) {g : ∀ j : ℕ × I, (C j.2).Γ × SL(n, ℚ_[ℓ])} {h : ℕ → G} (t : ∀ s, Tendsto (fun i => ((C i).act (g (s, i)))⁻¹) 𝒰 (𝓝 (h s)))
    {D} (sub : σ '' Z ⊆ Z') (mz : ∀ j, z j ∈ (Y j.2).forms (D - (E j).mapDomain ((g j).2 • ·))) (oz : ∀ j p, (z j p).On Z') :
    Nonempty (X.Factor Z' w 𝒰 C (fun _ => D) ((fun j => σ • F j ∘ (C j.2).T.move (g j)) * z)) := by
  choose τ graph using fun s => exists_shift v σ (h s)
  choose τ' graph' using fun s => exists_shift v σ⁻¹ (h s)⁻¹
  obtain ⟨T, one, mul, spec⟩ := (isForms X.base).translate
  let mv (a : BoundedOperatorFamily fun j : ℕ × I => Y j.2) : BoundedOperatorFamily fun j : ℕ × I => Y j.2 := fun j => σ • a j ∘ (C j.2).T.move (g j)
  have hom {σ : Equiv.Perm Site} {h : ℕ → G} {x y : ℕ → Fn v} {L} (e : ∀ s, (y s).1.graph = perm σ (v.act (h s) (x s).1.graph)) (m : limFn x ∈ X.forms.Hom 1 L) :
      limFn y ∈ X.forms.Hom 1 (σ • T h L) := by
    simpa using X.forms.smul_mem σ ((spec h).2 _ _ _ m (σ⁻¹ • limFn y) ⟨_, (x · |>.2), graph_limOp _, by simp [limFn, graph_limOp, e]⟩)
  have unit {x : ℕ → Fn v} (u : IsUnit (limFn x)) : IsUnit (limFn fun s => τ s (x s)) := by
    refine isUnit_iff_norm.2 (.trans (tendsto_nhds_unique (tendsto_norm_limOp _) ((tendsto_norm_limOp _).congr fun s => ?_)) (isUnit_iff_norm.1 u))
    change rk ((x s).1.graph.map .snd) = rk ((τ s (x s)).1.graph.map .snd)
    rw [graph, ← GaussianFoundations.Hom.map_map, Emb.rk_eq, ← PHom.map_map _ _ (x s).2, PartialRankEmbedding.rk_eq _ (v.field.map (x s).2)]
  have terms {U} {x : ℕ → Fn v} (o : Terms U x) : Terms (σ '' U) fun s => τ s (x s) := ⟨fun s => graph .. ▸ On.image ((v.act _).on (x s).2 (o.on s)) σ⟩
  have on {U j} {a : Bop (K j)} (o : a.On U) : (σ • a).On (σ '' U) := by simpa [Bop.On, Bop.val_perm] using On.image o σ
  have mem {j : ℕ × I} {D a} (m : a ∈ (Y j.2).forms D) := (Y j.2).perm_mem σ ((C j.2).T.move_mem (g j) m)
  have near (x : ℕ → Fn v) {ε} (p : 0 < ε) : ∀ᶠ j in double 𝒰, dist (v.act ((C j.2).act (g j))⁻¹ (x j.1).1.graph) (v.act (h j.1) (x j.1).1.graph) ≤ ε :=
    eventually_curry_iff.2 <| .of_forall fun s => (tendsto_iff_dist_tendsto_zero.1 (((v.act.continuous (x s).2).tendsto _).comp (t s))).eventually_le_const p
  obtain ⟨line, width, sites, -⟩ := (spec h).1 f.L
  replace sites : X.forms.sites (σ • T h f.L) = σ '' X.forms.sites f.L := by rw [X.forms.sites_smul, sites]
  obtain ⟨d, d', degree⟩ := f.degree
  have diff := (Set.image_sdiff σ.injective Z f.A).trans_le (Set.sdiff_subset_sdiff_left sub)
  refine ⟨σ • T h f.L, σ '' f.A, fun s => τ s (f.y s), fun s => τ s (f.γ s), fun s => τ s (f.e s), mv f.a, mv f.c * z, fun j => (f.D j).mapDomain ((g j).2 • ·),
    X.forms.isLine_smul σ (line f.line), by rw [X.forms.width_smul, width, f.width], ⟨d, deg D - d, fun j => by simp [(degree j).1]⟩,
    ⟨(Set.image_mono f.subset.1).trans sub, sites ▸ (Set.image_mono f.subset.2).trans diff⟩, hom (graph · _) f.mem, f.unit.imp unit unit,
    ⟨(terms f.terms.1).mono diff, (terms f.terms.2.1).mono (by rw [sites, Set.image_union]), terms f.terms.2.2⟩, fun j p => ⟨on (f.on ..).1, ((on (f.on ..).2).mono sub).mul (oz j p)⟩,
    fun j => ⟨⟨_, mem (f.forms j).1.choose_spec⟩, (Y j.2).mul_mem' (mem (f.forms j).2.1) (mz j) (by rw [Finsupp.mapDomain_sub]; abel),
      _, (Y j.2).mul_mem (mem (f.forms j).2.2.choose_spec) (mz j)⟩, fun {x} m o => ?_, ?_⟩
  · have back (s) : τ s (τ' s (x s)) = x s := fn_ext ((by
      rw [graph, graph', (v.act _).map_perm _ (v.act.mem _ (x s).2), ← v.act.mul_apply _ _ (x s).2, inv_mul_cancel, v.act.one_apply (x s).2]; simp))
    have k := f.mult (t := fun s => τ' s (x s)) (by simpa [((spec _).1 _).2.2.2, ← mul, one] using hom (h := h⁻¹) (graph' · _) m)
      ⟨fun s => graph' .. ▸ On.mono (On.image ((v.act _).on (x s).2 (o.on s)) σ⁻¹) (by rw [← Set.image_compl_eq σ.bijective]; simp)⟩
    refine map_mul (germ (double 𝒰)) _ (vals (mv f.a)) ▸ isForm_of fun ε p => ?_
    filter_upwards [Germs.IsForm.eventually (half_pos p) ((map_mul (germ (double 𝒰)) _ (vals f.a)).symm ▸ k), near (f.γ * (fun s => τ' s (x s)) * f.e) (half_pos p)] with j ⟨u, mu, b, mb, l⟩ r
    refine ⟨_, fun _ => by simpa, _, mem mu.mem, _, Finsupp.mapDomain_add (M := ℝ) ▸ mem mb, ?_, le_trans ?_ (((C j.2).move_le σ (graph j.1 _)
      ((Y j.2).ring.mul_mem (f.forms j).1 ⟨_, mu.mem⟩) ⟨_, mb⟩ (g j)).trans ((add_le_add (by simpa [vals, mul_assoc] using l) r).trans (add_halves ε).le))⟩
    · rw [(Y j.2).gauss.rank_perm, (C j.2).T.rank_move mu.mem]; linarith [mu.rank]
    · simp [vals, mv, back, mul_assoc, smul_mul']
  rw [← mul_assoc (mv _), map_mul (form _) _ z, map_mul (form _) _ z, ← mul_assoc]
  refine congrArg (· * _) ((map_mul (germ _) ..).symm.trans (germ_eq.2 (Twigs.tendsto_zero (size_mem _ · |>.1) fun ε p => ?_)))
  filter_upwards [(germ_eq.1 ((map_mul (germ _) ..).trans f.eq)).eventually_le_const (half_pos p), near (f.γ * f.y * f.e) (half_pos p)] with j l r
  refine le_trans ?_ (((C j.2).move_le σ (graph j.1 _) ((Y j.2).ring.mul_mem (f.forms j).1 ⟨_, (f.forms j).2.1⟩) (f.forms j).2.2 (g j)).trans ((add_le_add l r).trans (add_halves ε).le))
  simp [size, vals, mv, smul_mul']

variable (X 𝒰 C) (pulls : ∀ i, (C i).Pulls Φ)
include pulls

theorem Setup.exists_factor (pw : w.Pos) (pos : (Φ w).Pos) : ∃ Z F, Set.Countable Z ∧ Nonempty (X.Factor Z w 𝒰 C (fun _ => std n ((6 : ℝ) • Φ w)) F) ∧ (∀ j p, (F j p).On Z) ∧
    ∀ᶠ j in double 𝒰, (Y j.2).gauss.Integral (std n ((6 : ℝ) • Φ w)) (F j) ∧ ∀ θ > 0, 2⁻¹ / 2 ^ (2 * (n - 1)) ≤ Cover.Flags.share (Y j.2).gauss θ (F j) := by
  obtain ⟨L, line, width, off⟩ := Twigs.exists_line X.forms.toLines (w ·.2) X.countable
  obtain ⟨y, uy, my, oy⟩ := X.exists_unit X.forms.isLine_one line (fun s => by simpa [width_one, width] using (pw _).le) X.countable (by simpa)
  obtain ⟨B, dB, b, oy⟩ := Terms.exists_countable fun _ : Unit => oy
  obtain ⟨A, γ, e, a, count, dA, uγ, ue, full, oγ, oe, ma, mult⟩ := X.exists_all 𝒰 C pulls (Ψ := (2 : ℝ) • Φ w) line pw width (fun k => by simp [pos k]) (b.union (X.forms.countable L)) (by sites)
  obtain ⟨u, f, mu, fu, mf, eq⟩ := mult y my (oy ()).mono
  obtain ⟨ε, p, small⟩ := (eventually_all.2 fun k => eventually_lt_nhds (pos k)).exists_gt
  have (j : ℕ × I) : ∃ c, u j * c ∈ (Y j.2).forms (std n ((6 : ℝ) • Φ w) - poles n ((2 : ℝ) • Φ w)) ∧ f j * c ∈ (Y j.2).ring ∧ (u j ∈ (Y j.2).forms (0 + ε • std n 1) ∧
      f j ∈ (Y j.2).forms (poles n ((2 : ℝ) • Φ w) + ε • std n 1) ∧ 3 / 4 ≤ (Y j.2).gauss.rank (f j) →
        (Y j.2).gauss.Integral (std n ((6 : ℝ) • Φ w)) (f j * c) ∧ ∀ θ > 0, 2⁻¹ / 2 ^ (2 * (n - 1)) ≤ Cover.Flags.share (Y j.2).gauss θ (f j * c)) := by
    refine by_cases (fun h => ?_) fun h => ⟨0, by simp, by simp, fun k => (h k).elim⟩
    generalize hE : std n ((6 : ℝ) • Φ w) - (poles n ((2 : ℝ) • Φ w) + ε • std n 1) = E
    have ample : E.Ample := fun k => by simp [← hE]; linarith [small k]
    obtain ⟨c, mc, int, long⟩ := Fibre.exists_saturated (ε := 1 / 4) h.2.1 ample (by simp)
    rw [← eq_add_of_sub_eq' hE] at int long
    refine ⟨c, (Y j.2).mul_mem' h.1 mc (by rw [← hE]; abel), ⟨_, int.mem⟩, fun _ => ⟨int, fun θ pθ => (div_le_iff₀' (by positivity)).2 (le_of_mul_le_mul_left ?_ ample.volume_pos)⟩⟩
    have := (std n ((6 : ℝ) • Φ w)).volume_nonneg
    have x := long θ pθ.le; have := ample.volume_pos; have := (Cover.Flags.share_mem (Y j.2).gauss θ (f j * c)).1
    rw [Frames.List.depth, Fibre.height_standard, neg_zero, sub_zero] at x
    grw [Cover.Flags.length_le (Y j.2).gauss _ pθ.le, sub_zero, Filling.Divisor.volume_le (D := std n _) (E := (2 : ℝ) • E) fun k => by simp [← hE]; linarith [small k],
      Filling.Divisor.volume_smul two_pos.le, ← h.2.2] at x
    exact le_of_mul_le_mul_left (by linarith) pθ
  choose c mc ring good using this
  obtain ⟨V, -, cV, oV⟩ := exists_sites (U := ∅) (a := u * c) (⟨_, mc ·⟩) fun _ _ => by rw [Set.compl_empty]; exact on_univ _
  obtain ⟨W, -, cW, oW⟩ := exists_sites (U := ∅) (a := f * c) ring fun _ _ => by rw [Set.compl_empty]; exact on_univ _
  exact ⟨A ∪ X.sites ∪ (B ∪ X.forms.sites L) ∪ (V ∪ W), f * c, ((count.union X.countable).union (b.union (X.forms.countable L))).union (cV.union cW),
    ⟨L, A ∪ X.sites, y, γ, e, a, u * c, _, line, width, ⟨_, _, fun _ => ⟨rfl, rfl⟩⟩, ⟨by sites, by sites⟩, my, ⟨uγ, uy⟩, ⟨(oy ()).mono, oγ.mono, oe.mono⟩,
      fun j p => ⟨((ma j).2 p).mono (by simp), (oV j p).mono (by sites)⟩, fun j => ⟨(ma j).1, mc j, ring j⟩, mult _, by simp only [map_mul (form _), ← eq, mul_assoc]⟩,
    fun j p => (oW j p).mono (by sites), ((mu ε p).and ((mf ε p).and ((Germs.Full.tendsto (f := vals f) (eq.subst (motive := Germs.Full)
      (((full_pull (by simpa using (uγ.mul uy).mul ue)).mul full).mul fu))).eventually_const_le (by norm_num)))).mono good⟩

omit pulls in
structure StretchedReading₂.Steady (B : I → ℝ) : Prop where
  size : ∃ s : Width, s.Pos ∧ ∀ i, ∃ ρ ∈ Set.Ioc 0 (B i), (C i).T.size = ρ • s
  act : ∃ f : SL(n, ℚ_[ℓ]) → G, Continuous f ∧ ∀ i b, (C i).act (1, b) = f b
  mixes : ∀ γ > 0, ∃ (l : ℕ) (H : Set G), IsCompact H ∧ ∀ i, ∃ g : Fin (l + 1) → (C i).Γ, (Y i).Mixes γ (fun j => (C i).T.move (g j, 1)) ∧ ∀ j, (C i).act (g j, 1) ∈ H

set_option maxHeartbeats 800000 in
theorem Setup.exists_side {R} (steady : StretchedReading₂.Steady C R) (M : I → ℝ) (k i) {W ε : ℝ} {Q : Width → Prop} (pW : 0 < W) (pε : 0 < ε) (u : U.Countable)
    (skew : ∀ δ > 0, ∃ w : Width, Q w ∧ w.Pos ∧ (Φ w).Pos ∧ 6 * Φ w k = W ∧ 6 * Φ w (k + 1) ≤ δ) : ∃ w Z, Q w ∧ Set.Countable Z ∧ Disjoint U Z ∧
      ∃ (α : Type) (_ : Fintype α) (F : α → _) (u : BoundedOperatorFamily fun j : ℕ × I => Y j.2) (θ : _), 0 < θ ∧ form (double 𝒰) u = ∑ a, form _ (F a) ∧ (∀ j, Off U (u j)) ∧
        (∀ᶠ j in double 𝒰, Flat (Y j.2) (R j.2 * θ) ε (u j)) ∧ ∀ a, (form (double 𝒰) (F a)).Tight M ∧ Nonempty (X.Factor Z w 𝒰 C (fun _ => ε • std n 1 + .single (.coord k i) (n * W)) (F a)) := by
  obtain ⟨⟨s, ps, size⟩, ⟨φ, cont, act⟩, mixes⟩ := steady
  choose ρ mρ size using size
  obtain ⟨δ, pδ, γ, pγ, θ, pθ, m, H, compact, ideal⟩ := exists_ideal n ps k (x := 2⁻¹ / 2 ^ (2 * (n - 1))) pW (by positivity) pε
  obtain ⟨w, q, pw, pos, eq, thin⟩ := skew δ pδ
  obtain ⟨l, H', compact', mixes⟩ := mixes γ pγ
  choose g mix mem using mixes
  obtain ⟨Z, F, cZ, ⟨f⟩, oF, good⟩ := X.exists_factor 𝒰 C pulls pw pos
  obtain ⟨B, spare, b, inf⟩ := (show Zᶜ.Infinite from fun h => Set.not_countable_univ (Set.union_compl_self Z ▸ cZ.union h.countable)).exists_subset_countable_infinite
  obtain ⟨σ, copies, off⟩ := GaussianFoundations.exists_copies (Fin m × Fin (l + 1)) Set.countable_empty (cZ.union b) (u.union (Set.countable_iUnion (Y · |>.countable))) (by simp)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at off
  have count := Set.countable_iUnion fun a => (cZ.union b).image (σ a)
  have apart := Set.disjoint_iUnion_right.2 (off · |>.1)
  have (j : ℕ × I) : ∃ (u : _) (h : Fin n → _) (z : Fin n × Fin m × Fin (l + 1) → _), (∀ a, h a ∈ insert 1 H) ∧ Off U u ∧
      letI D := ε • std n 1 + .single (.coord k i) (n * W); letI c (a : Fin n × _) := σ a.2 • F j ∘ (C j.2).T.move (g j.2 a.2.2, h a.1)
      (∀ a, z a ∈ (Y j.2).forms (D - (std n ((6 : ℝ) • Φ w)).mapDomain (h a.1 • ·)) ∧ Off U (z a)) ∧
        ((Y j.2).gauss.Integral (std n ((6 : ℝ) • Φ w)) (F j) ∧ (∀ θ > 0, 2⁻¹ / 2 ^ (2 * (n - 1)) ≤ Cover.Flags.share (Y j.2).gauss θ (F j)) →
          (∀ a, (Y j.2).gauss.Integral D (c a * z a)) ∧ Flat (Y j.2) (R j.2 * θ) ε u ∧ u =ᶠ[(Y j.2).large] ∑ a, c a * z a) := by
    refine by_cases (fun x => ?_) fun h => ⟨0, 1, 0, by simp, .zero, fun _ => ⟨zero_mem _, .zero⟩, fun k => (h k).elim⟩
    obtain ⟨v, h, z, mh, mz, int, long, sum⟩ := ideal (w := (6 : ℝ) • Φ w) (mρ j.2).1 (size j.2) (C j.2).ergodic (mix j.2) eq ⟨mul_pos (by simp) (pos _), thin⟩ x.1 (x.2 _ (mρ j.2).1) (cZ.union b)
      ⟨Z, by simp, inf.mono fun _ m => ⟨.inr m, spare m⟩, oF j⟩ copies.pairwise (off · |>.2 j.2) i
    obtain ⟨p, fix, o⟩ := (Y j.2).exists_fixing (a := Option.elim' v z) (Option.rec ⟨_, int.mem⟩ (⟨_, mz · |>.1⟩)) count u apart.symm
    have same (a y) : p • σ a • F j y = σ a • F j y := by
      rw [smul_smul, ← inv_smul_eq_iff, smul_smul]; exact (oF j y).fixed fun s m => by simp [fix _ (Set.mem_iUnion_of_mem a ⟨s, .inl m, rfl⟩)]
    exact ⟨p • v, h, (p • z ·), (.inr <| mh ·), o none, fun a => ⟨(Y j.2).perm_mem p (mz a).1, o (some a)⟩, fun _ =>
      ⟨fun a => by convert (mz a).2.perm p using 1; ext1; simp [smul_mul', same], Flat.mono ⟨int.perm p, by simpa using long⟩ (mul_pos (mρ j.2).1 pθ) (mul_le_mul_of_nonneg_right (mρ j.2).2 pθ.le), sum.mono fun y e => by simp [e, Finset.smul_sum, smul_mul', same]⟩⟩
  choose u h z mh ou mz spec using this
  choose V dV cV oV using fun a => exists_sites (a := (z · a)) (⟨_, mz · a |>.1⟩) (mz · a |>.2)
  replace good := good.mono spec
  refine ⟨w, _, q, count.union (Set.countable_iUnion cV), apart.union_right (Set.disjoint_iUnion_right.2 dV), _, inferInstance,
    fun a : Fin n × _ => (fun j => σ a.2 • F j ∘ (C j.2).T.move (g j.2 a.2.2, h j a.1)) * (z · a), u, θ, pθ, (form_congr (good.mono fun j k => by simpa using k.2.2)).trans (map_sum ..),
    ou, good.mono fun _ => (·.2.1), fun a => ⟨tight_form (good.mono fun j k => deep_of_integral (k.1 a) ?_), ?_⟩⟩
  · rw [map_add, Cover.Flags.height_single, Cover.Flags.ht, (Y j.2).gauss_height]; simp [Fibre.height_standard]
  have (s : ℕ) : ∃ x, Tendsto (fun i => (C i).act (g i a.2.2, h (s, i) a.1)) 𝒰 (𝓝 x) :=
    (((compact'.mul ((compact.insert 1).image cont)).ultrafilter_le_nhds' (𝒰.map _) (univ_mem' (f := (𝒰 : Filter I)) fun i =>
      ⟨_, mem i a.2.2, _, ⟨_, mh (s, i) a.1, rfl⟩, by simp [← act i, ← map_mul]⟩))).imp fun _ => And.right
  choose x t using this
  exact f.move (σ a.2) (g := fun j => (g j.2 a.2.2, h j a.1)) (t · |>.inv) (fun _ m => .inl (Set.mem_iUnion_of_mem a.2 (Set.image_mono Set.subset_union_left m))) (mz · a |>.1)
    fun j p => (oV a j p).mono fun _ m => .inr (Set.mem_iUnion_of_mem a m)

end SteinbergForms.Canonical.Map
