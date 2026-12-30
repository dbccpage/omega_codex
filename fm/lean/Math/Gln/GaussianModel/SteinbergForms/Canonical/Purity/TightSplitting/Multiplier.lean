import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedSplitting
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.LatticeInclusions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GeneralSubmodules
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Maps

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg poles)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α β : Type} [Fintype α] [Fintype β] [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} (X : Setup v)
  {U W : Set Site} {x y f : ℕ → Fn v} {Λ : X.forms.Line} {w : Width} {Φ : Width →L[ℝ] Width} {ε : ℝ}
set_option linter.unusedSectionVars false

theorem Terms.commute (h : Terms U x) (k : Terms W y) (d : Disjoint U W) : Commute x y :=
  funext fun s => Subtype.ext (Twigs.commute (h.on s) ((k.mono d.subset_compl_left).on s))

theorem Terms.exists_inv (o : Terms Uᶜ x) (u : U.Countable) (h : IsUnit (limFn x)) : ∃ y : ℕ → Fn v, Terms Uᶜ y ∧ IsUnit (limFn y) ∧ limFn x * limFn y = 1 ∧ limFn y * limFn x = 1 :=
  let ⟨y, e, k⟩ := exists_limFn (v := v) (x := h.unit⁻¹.1) (op_inv (mem_limOp (x · |>.2))) u (op_inv o.lim); ⟨y, ⟨k⟩, by simp [e]⟩

theorem Setup.exists_common {L : α → X.forms.Line} {e : α → ℕ → Fn v} {Z : α → Set Site} (line : X.forms.IsLine Λ) (u : U.Countable) (off : Disjoint U (X.forms.sites Λ))
    (h : ∀ a, X.forms.IsLine (L a) ∧ X.forms.width (L a) = X.forms.width Λ ∧ X.forms.sites (L a) ⊆ Z a) (count : ∀ a, (Z a).Countable)
    (apart : Pairwise fun a b => Disjoint (Z a) (Z b)) (d : ∀ a, Disjoint U (Z a)) (unit : ∀ a, IsUnit (limFn (e a))) (o : ∀ a, Terms (Z a) (e a)) :
    ∃ H, IsUnit (limFn H) ∧ Terms Uᶜ H ∧ ∀ a, ∃ k, IsUnit (limFn k) ∧ Terms (U ∪ Z a)ᶜ k ∧ limFn (H * k * e a) ∈ X.forms.Hom (L a) Λ := by
  classical
  obtain ⟨N, lN, wN, dN⟩ := Twigs.exists_line X.forms.toLines (fun k => (1 - Fintype.card α) * X.forms.width Λ k) (u.union (Set.countable_iUnion count))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at dN
  have prod (s : Finset α) : letI Q := (∏ a ∈ s, L a) * N; X.forms.IsLine Q ∧ (∀ k, X.forms.width Q k = (s.card + 1 - Fintype.card α) * X.forms.width Λ k) ∧
      Disjoint U (X.forms.sites Q) ∧ ∀ a ∉ s, Disjoint (Z a) (X.forms.sites Q) := by
    induction s using Finset.cons_induction with
    | empty => simp [lN, wN, dN]
    | cons a s m k =>
      simp only [Finset.prod_cons, mul_assoc (L a), X.forms.sites_mul (L a), X.forms.width_mul (L a), Finset.card_cons, Finset.mem_cons, not_or]
      exact ⟨X.forms.isLine_mul.2 ⟨(h a).1, k.1, (k.2.2.2 a m).mono_left (h a).2.2⟩, fun j => by simp only [Pi.add_apply, k.2.1, (h a).2.1]; push_cast; ring,
        ((d a).mono_right (h a).2.2).union_right k.2.2.1, fun b l => ((apart l.1).mono_right (h a).2.2).union_right (k.2.2.2 b l.2)⟩
  have comm (s : Set α) : s.Pairwise (Function.onFun Commute e) := fun a _ b _ ne => (o a).commute (o b) (apart ne)
  have units (s : Finset α) {W} (d : ∀ a ∈ s, Disjoint W (Z a)) := s.noncommProd_induction e (comm _) (fun x => IsUnit (limFn x) ∧ Terms Wᶜ x)
    (fun _ _ a b => ⟨by simpa using a.1.mul b.1, a.2.mul b.2⟩) ⟨by simp, ⟨fun _ => op_one⟩⟩ fun a m => ⟨unit a, (o a).mono (d a m).subset_compl_left⟩
  obtain ⟨Θ, uΘ, mΘ, oΘ⟩ := X.exists_unit (prod .univ).1 line (fun k => by simp [(prod _).2.1]) u ((prod _).2.2.1.union_right off)
  obtain ⟨uE, oE⟩ := units .univ fun a _ => d a
  obtain ⟨E, oE, uE, -, inv⟩ := oE.exists_inv u uE
  refine ⟨Θ * E, by simpa using uΘ.mul uE, oΘ.mul oE, fun a => ?_⟩
  obtain ⟨lQ, wQ, dQ, zQ⟩ := prod (Finset.univ.erase a)
  obtain ⟨μ, uμ, mμ, oμ⟩ := X.exists_unit X.forms.isLine_one lQ (fun k => by rw [wQ, ← Nat.cast_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one (by simp)]; simp [width_one])
    (u.union (count a)) (by rw [X.sites_one, Set.empty_union]; exact dQ.union_left (zQ a (by simp)))
  obtain ⟨uk, ok⟩ := units (Finset.univ.erase a) fun b m => (d b).union_left (apart (Finset.ne_of_mem_erase m).symm)
  refine ⟨_, by rw [map_mul]; exact uk.mul uμ, ok.mul oμ, ?_⟩
  rw [mul_assoc, mul_assoc, (oμ.commute (o a) (disjoint_compl_left.mono_right (by simp))).right_comm, Finset.noncommProd_erase_mul _ (Finset.mem_univ a) e (comm _)]
  simp only [map_mul, ← mul_assoc (limFn E), inv, one_mul]
  have eq : (∏ b ∈ Finset.univ.erase a, L b) * N * L a = (∏ b, L b) * N := by rw [mul_right_comm, Finset.prod_erase_mul _ _ (by simp)]
  exact X.forms.comp_mem mΘ (by simpa only [one_mul, eq] using (X.forms.twist_mem (E := L a) (by simpa using (h a).1) (eq ▸ (prod _).1)
    (oμ.mono (Set.compl_subset_compl.2 fun _ m => .inr ((h a).2.2 m))).lim).2 mμ)

theorem Setup.exists_shift (σ : Equiv.Perm Site) (g : G) (line : X.forms.IsLine Λ) : ∃ (L : _) (τ : (ℕ → Fn v) →ₙ* ℕ → Fn v), Function.Surjective τ ∧
    (X.forms.IsLine L ∧ X.forms.width L = X.forms.width Λ ∧ X.forms.sites L = σ '' X.forms.sites Λ) ∧ (∀ x s, (τ x s).1.graph = perm σ (v.act g (x s).1.graph)) ∧
      (∀ x, limFn (τ x) ∈ X.forms.Hom L 1 ↔ limFn x ∈ X.forms.Hom Λ 1) ∧ (∀ x, IsUnit (limFn x) → IsUnit (limFn (τ x))) ∧ ∀ U x, Terms (σ '' U) (τ x) ↔ Terms U x := by
  obtain ⟨τ, graph⟩ := Map.exists_shift v σ g
  obtain ⟨τ', graph'⟩ := Map.exists_shift v σ⁻¹ g⁻¹
  obtain ⟨T, one, mul, spec⟩ := (isForms X.base).translate
  have back (σ : Equiv.Perm Site) (g : G) (x : Fn v) : perm σ⁻¹ (v.act g⁻¹ (perm σ (v.act g x.1.graph))) = x.1.graph := by
    rw [(v.act _).map_perm _ (v.act.mem _ x.2), ← v.act.mul_apply _ _ x.2, mul_inv_cancel, v.act.one_apply x.2]; simp
  have inv (x) := (graph x ▸ back σ g x).symm
  have hom {σ : Equiv.Perm Site} {g : G} {x y : ℕ → Fn v} {L} (e : ∀ s, (y s).1.graph = perm σ (v.act g (x s).1.graph)) (m : limFn x ∈ X.forms.Hom L 1) :
      limFn y ∈ X.forms.Hom (σ • T (fun _ => g) L) 1 := by
    simpa using X.forms.smul_mem σ ((spec fun _ => g).2 _ _ _ m (σ⁻¹ • limFn y) ⟨_, (x · |>.2), graph_limOp _, by simp [limFn, graph_limOp, e]⟩)
  have terms {σ : Equiv.Perm Site} {g : G} {x y : ℕ → Fn v} {U} (e : ∀ s, (y s).1.graph = perm σ (v.act g (x s).1.graph)) (o : Terms U x) : Terms (σ '' U) y :=
    ⟨fun s => e s ▸ On.image ((v.act _).on (x s).2 (o.on s)) σ⟩
  obtain ⟨l, width, sites, -⟩ := (spec fun _ => g).1 Λ
  refine ⟨σ • T (fun _ => g) Λ, τ.compLeft ℕ, fun x => ⟨(τ' <| x ·), funext fun s => fn_ext (by simpa only [inv_inv, ← graph', ← graph] using! back σ⁻¹ g⁻¹ (x s))⟩,
    ⟨X.forms.isLine_smul σ (l line), by rw [X.forms.width_smul, width], by rw [X.forms.sites_smul, sites]⟩, fun _ _ => graph _, fun x => ⟨fun m => ?_, hom fun _ => graph _⟩,
    fun x u => ?_, fun U x => ⟨fun o => by simpa using terms (y := x) (fun _ => inv _) o, terms fun _ => graph _⟩⟩
  · simpa [((spec _).1 _).2.2.2, ← mul, Pi.mul_def, ← Pi.one_def, one] using hom (y := x) (fun _ => inv _) m
  refine isUnit_iff_norm.2 (.trans (tendsto_nhds_unique (tendsto_norm_limOp _) ((tendsto_norm_limOp _).congr fun s => ?_)) (isUnit_iff_norm.1 u))
  change rk ((x s).1.graph.map .snd) = rk ((τ (x s)).1.graph.map .snd)
  rw [graph, ← GaussianFoundations.Hom.map_map, Emb.rk_eq, ← PHom.map_map _ _ (x s).2, PartialRankEmbedding.rk_eq _ (v.field.map (x s).2)]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {D : Filling.Divisor n}

theorem exists_sum {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {f : α → _} (h : ∀ a, f a ∈ Y.ring) (off : ∀ a, Off U (f a)) (u : U.Countable) (p : 0 < ε) :
    ∃ x : α → Bop K, (∀ a, (x a).lattice ≤ ball 0 ∧ (x a).On Uᶜ) ∧ Mostly Y.gauss.mean 0 ε (fun y => Finset.univ.sup (f · y |>.lattice)) fun y => (∑ a, f a y * x a).lattice := by
  classical
  obtain ⟨V, cV, o⟩ := Y.exists_sites h
  replace cV := cV.mono (Set.inter_subset_left (t := Uᶜ))
  let ρ (y) := Bop.toMap ((Matrix.of fun _ : Unit => f).map (· y))
  have := Y.gauss.base_graph_of_matrix_mem_ring (a := .of fun _ : Unit => f) fun _ => h
  have : Y.gauss.mean.IsMeanExchangeable (ρ · |>.ker) := by simp only [ρ, Lin.Map.preimage, Lin.Sub.relPreimage]; infer_instance
  have on (y) : On (V ∩ Uᶜ) (ρ y).ker := (FilledFibreForms.on_toMap fun _ a => (o a y).inter (off a y)).preimage (Class.bot _)
  have k (y) : exc ⊤ (ρ y).ker ≤ 1 := (Lin.Map.rk_image ..).ge.trans (rk_le_one _)
  obtain ⟨W, i, small, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := (ρ · |>.ker)) (R := ⊤) (U := ball 0) (ε := ε) _ cV on (by simp) zero_le_one (by simpa [k])
  obtain ⟨T, t, oW⟩ := exists_lies W
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint cV t u (disjoint_compl_right.inter_right' _)
  have j : move g W ≤ ball 0 := by simpa using (move g).mono i
  obtain ⟨x, -, ox, -, -, -, all⟩ := exists_basis Unit j.within (by simpa using small) u (Lies.compl (Lies.image oW g) far)
  obtain ⟨x, rfl⟩ := FilledFibreForms.exists_toMap (all.trans_le j).within
  refine ⟨(x · ()), fun a => ⟨?_, (HodgeMetricFramesVote.on_ev (a := x.map fun c (_ : Unit) => c) (y := ())).1 (by rwa [← HodgeMetricFramesVote.toMap_eq]) a ()⟩, _, by fun_prop, gen, fun y => ?_⟩
  · rw [Bop.lattice, show Bop.val (x a ()) = (Lin.Map.ofMat (.pull fun _ => a)).comp (Bop.toMap x) by ext; simp [Bop.toMap_apply]]
    grw [act_comp, all, j, act_ofMat, map_ball_le]
  have e : (∑ a, f a y * x a ()).lattice = (ρ y).act (move g W) := by rw [← all, ← act_comp, Bop.lattice]; congr 1; ext; simp [ρ, Bop.toMap_apply]
  refine ((nearly_act ((nearly_ball le_rfl _).move g) (ρ y)).trans_le ?_).of_le_left (Finset.sup_le fun a _ => ?_)
  · rw [Hom.map_sup, move_sub, On.fixed (on y) fix, act_sup, ← preact_sub]
    exact sup_le e.ge (act_le_iff.2 (preact_mono _ (by simp)))
  grw [move_ball, ← map_ball_le (Mat.push fun _ : Unit => a), ← act_ofMat, ← act_comp]
  apply le_of_eq; rw [Bop.lattice]; congr 1; ext; rw [Lin.Map.comp_apply, Bop.toMap_apply, Fintype.sum_eq_single a fun b h => by simp [h.symm, ← Pi.zero_def]]; simp

variable {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {C : ∀ i, StretchedReading₂ v (Y i)} {M R : I → ℝ}

theorem exists_slow_curry {A : ℕ × I → Type*} [∀ j, Nonempty (A j)] {p : ℝ → ∀ j, ℝ → A j → Prop} (h : ∀ ε > 0, ∃ t : ℕ → ℝ, ∀ᶠ j in double 𝒰, ∃ a, ∀ δ ≥ ε, p δ j (t j.1) a) :
    ∃ (t : ℕ → ℝ) (a : ∀ j, A j), ∀ ε > 0, ∀ᶠ j in double 𝒰, p ε j (t j.1) (a j) :=
  let ⟨a, k⟩ := exists_slow (l := (hyperfilter ℕ : Filter ℕ)) (p := fun δ s (a : ℝ × ∀ i, A (s, i)) => ∀ᶠ i in 𝒰, p δ (s, i) a.1 (a.2 i)) fun ε q =>
    let ⟨t, h⟩ := h ε q; (eventually_curry_iff.1 h).mono fun s h => let ⟨a, h⟩ := Filter.skolem.1 h; ⟨(t s, a), fun δ l => h.mono fun _ h => h δ l⟩
  ⟨(a · |>.1), fun j => (a j.1).2 j.2, fun ε p => eventually_curry_iff.2 (k ε p)⟩

theorem Terms.avoids (o : Terms Uᶜ x) : (Map.pull 𝒰 C x).Avoids U :=
  let ⟨W, d, c, o⟩ := Terms.exists_countable fun _ : Unit => o; ⟨_, rfl, .of_forall fun j => ⟨W, c, d.symm, on_op C (o ()) j⟩⟩

theorem StretchedReading₂.Bounded.isTightUnit_pull (h : StretchedReading₂.Bounded 𝒰 C M) (u : IsUnit (limFn x)) : (pull 𝒰 C x).IsTightUnit M := by
  obtain ⟨y, -, -, a, b⟩ := Terms.exists_inv ⟨by simp⟩ Set.countable_empty u
  refine ⟨h.tight x, full_pull u, _, h.tight y, ?_, ?_⟩ <;> rw [← map_mul, pull_eq (y := 1) (by simpa), _root_.map_one]

theorem has_move (σ : Equiv.Perm Site) {g : ∀ i, (C i).Γ} {h a} (t : Tendsto (fun i => ((C i).act (g i, 1))⁻¹) 𝒰 (𝓝 h)) (e : ∀ s, (y s).1.graph = perm σ (v.act h (x s).1.graph))
    (k : (pull 𝒰 C x * form _ a).Has D) (m : ∀ j, a j ∈ (Y j.2).ring) : (pull 𝒰 C y * form _ fun j => σ • a j ∘ (C j.2).T.move (g j.2, 1)).Has D := by
  have mem {i D a} (m : a ∈ (Y i).forms D) := (Y i).perm_mem σ (((C i).T.keeps (g i)).mem m)
  refine map_mul (germ (double 𝒰)) _ (vals (Y := fun j : ℕ × I => Y j.2) fun j => σ • a j ∘ (C j.2).T.move (g j.2, 1)) ▸ isForm_of fun ε p => ?_
  have near : ∀ᶠ j in double 𝒰, dist (v.act ((C j.2).act (g j.2, 1))⁻¹ (x j.1).1.graph) (v.act h (x j.1).1.graph) ≤ ε / 2 :=
    eventually_curry_iff.2 <| .of_forall fun s => (tendsto_iff_dist_tendsto_zero.1 (((v.act.continuous (x s).2).tendsto _).comp t)).eventually_le_const (half_pos p)
  filter_upwards [Germs.IsForm.eventually (half_pos p) ((map_mul (germ (double 𝒰)) _ (vals a)).symm ▸ k), near] with j ⟨u, mu, b, mb, l⟩ r
  refine ⟨_, fun _ => by simpa, _, mem mu.mem, _, mem mb, ?_, le_trans ?_ (((C j.2).move_le σ (e j.1)
    ((Y j.2).ring.mul_mem (m j) ⟨_, mu.mem⟩) ⟨_, mb⟩ (g j.2, 1)).trans ((add_le_add (by simpa [vals, mul_assoc] using l) r).trans (add_halves ε).le))⟩
  · rw [(Y j.2).gauss.rank_perm, (C j.2).T.rank_move mu.mem]; linarith [mu.rank]
  · simp [vals, mul_assoc, smul_mul']

variable (w U Λ f) in
structure Setup.Ratios (ρ : β → ℕ → Fn v) : Prop where
  line : X.forms.IsLine Λ
  width : X.forms.width Λ = (-w ·.2)
  unit : IsUnit (limFn f)
  mem : limFn f ∈ X.forms.Hom Λ 1
  ratio (b) : limFn (ρ b * f) ∈ X.forms.Hom Λ 1 ∧ Terms X.sitesᶜ (ρ b)
  countable : U.Countable
  off : Disjoint (U ∪ X.sites) (X.forms.sites Λ)
  on : Terms (U ∪ X.sites)ᶜ f

variable {X} {ρ : β → ℕ → Fn v}

theorem Setup.Ratios.option (h : X.Ratios U f Λ w ρ) : X.Ratios U f Λ w (Option.elim' 1 ρ) := { h with ratio := Option.rec ⟨by simpa using h.mem, ⟨fun _ => op_one⟩⟩ h.ratio }

variable (pulls : ∀ i, (C i).Pulls Φ) (pw : w.Pos)
include pulls pw

variable (X 𝒰) in
theorem Setup.exists_share (p : 0 < ε) : ∃ x > 0, ∀ {β : Type} [Fintype β] {U f Λ} {ρ : β → _}, X.Ratios U f Λ w ρ → ∃ F : BoundedOperatorFamily fun j : ℕ × I => Y j.2,
    (∀ j, F j ∈ (Y j.2).ring ∧ Off U (F j)) ∧ (∀ᶠ j in double 𝒰, (Y j.2).gauss.Integral (std n (Φ w) + ε • std n 1) (F j) ∧ x ≤ (Y j.2).gauss.length 0 1 (F j)) ∧
      ∀ b, (pull 𝒰 C (ρ b) * form _ F).Has (std n (Φ w) + ε • std n 1) := by
  generalize hD : std n (Φ w) + ε • std n 1 = D
  generalize hE : D - poles n (Φ w + fun _ => ε / 2) = E
  have ample : E.Ample := fun k => by simpa [← hE, ← hD]
  have pE := ample.volume_pos; have pD := D.volume_nonneg
  refine ⟨E.volume / 2 / (D.volume + 1), by positivity, fun {β _ U f Λ ρ} h => ?_⟩
  have (j : ℕ × I) : Nonempty {a // a ∈ (Y j.2).forms (poles n (Φ w + fun _ => ε / 2)) ∧ Off U a} := ⟨0, zero_mem _, .zero⟩
  obtain ⟨a, k⟩ := exists_slow (l := double 𝒰) (p := fun (δ : ℝ) (j : ℕ × I) (a : {a // a ∈ (Y j.2).forms (poles n (Φ w + fun _ => ε / 2)) ∧ Off U a}) =>
      ∃ e : ℝ, e < δ ∧ ∀ b : Option β, (C j.2).Clears (poles n (Φ w + fun _ => ε / 2)) U e (Option.elim' 1 ρ b j.1) a) fun δ q => eventually_curry_iff.2 <|
    (X.eventually_clears (n := n) (Φ := Φ) (Ψ := Φ w + fun _ => ε / 2) h.line pw h.width (by simpa) h.unit h.mem (h.option.ratio · |>.1) h.countable h.off h.on.on
      (h.option.ratio · |>.2.on) (half_pos q)).mono fun _ h => .of_forall fun i => by
        obtain ⟨a, h⟩ := h (C i) (pulls i); exact ⟨⟨a, (h none).1, (h none).2.1⟩, fun _ _ => ⟨δ / 2, by linarith, h⟩⟩
  have (j : ℕ × I) : ∃ c ∈ (Y j.2).forms E, Off U c ∧ (Y j.2).gauss.Integral D ((a j).1 * c) ∧
      E.volume * ((Y j.2).gauss.rank (a j).1 - 1 / 4) ≤ D.volume * (Y j.2).gauss.depth D 1 ((a j).1 * c) := by
    obtain ⟨c, mc, int, long⟩ := Fibre.exists_saturated (ε := 1 / 4) (a j).2.1 ample (by simp)
    rw [← eq_add_of_sub_eq' hE] at int long
    obtain ⟨g, fix, off⟩ := (Y j.2).exists_perm_off h.countable (fun _ : Unit => ⟨_, (a j).2.1⟩) (fun _ => (a j).2.2) fun _ : Unit => ⟨_, mc⟩
    have e : (a j).1 * g • c = g • ((a j).1 * c) := by rw [smul_mul', fix ()]
    exact ⟨_, (Y j.2).perm_mem g mc, off (), e ▸ int.perm g, by simpa only [e, Frames.List.depth_perm, one_mul] using long 1 zero_le_one⟩
  choose c mc oc int long using this
  have flat (i) : (Y i).gauss.height D = 0 := by simp [← hD, Fibre.height_standard]
  refine ⟨(fun j => (a j).1) * c, fun j => ⟨⟨_, (int j).mem⟩, (a j).2.2.mul (oc j)⟩, (k (1 / 4) (by simp)).mono fun j ⟨e, l, k⟩ =>
    ⟨int j, (div_le_iff₀ (by positivity)).2 ?_⟩, fun b => ?_⟩
  · specialize long j
    rw [Frames.List.depth, flat, neg_zero, sub_zero] at long
    rw [Pi.mul_apply]; linear_combination long + E.volume * ((k none).2.2.1 + l.le) + (Y j.2).gauss.length_nonneg 0 1 ((a j).1 * c j)
  rw [map_mul, ← mul_assoc]
  refine Germs.IsForm.times ?_ (Poles.of_mem (.of_forall mc)).isForm (eq_add_of_sub_eq' hE).symm
  exact map_mul (germ (double 𝒰)) _ (vals (Y := fun j : ℕ × I => Y j.2) fun j => (a j).1) ▸ isForm_of fun ε p => (k ε p).mono fun j ⟨δ, l, k⟩ =>
    let ⟨_, _, _, u, mu, b, mb, near⟩ := k (some b)
    ⟨δ • std n 1, by simpa, u, mu.mem, b, mb, by linarith [mu.rank], le_trans (by simpa [vals, mul_assoc] using near) l.le⟩

variable (steady : StretchedReading₂.Steady C R) (bounded : StretchedReading₂.Bounded 𝒰 C M) (one : ∀ i, 1 ≤ M i)
include steady bounded one

set_option maxHeartbeats 800000 in
theorem Setup.Ratios.exists_row (h : X.Ratios U f Λ w ρ) (p : 0 < ε) : ∃ (α : Type) (_ : Fintype α) (x : α → Germs (double 𝒰) fun j => Y j.2) (F : α → Ops _),
    Below (double 𝒰) (Y ·.2) M ε (fun _ _ => ball 0) (fun j y => Finset.univ.sup (F · j y |>.act (ball 0))) ∧ ∀ a, (x a).Tight M ∧ (x a).Avoids U ∧
      (∃ z, Germs.Tight M z ∧ germ _ (F a) = x a * z) ∧ ∀ b, (pull 𝒰 C (ρ b) * x a).Has (std n (Φ w) + ε • std n 1) := by
  have pos (i) := one_pos.trans_le (one i)
  have u := h.countable.union X.countable
  obtain ⟨x, px, share⟩ := X.exists_share 𝒰 pulls pw p
  obtain ⟨m, many⟩ := exists_nat_one_div_lt (show 0 < ε * x / 4 by positivity)
  obtain ⟨l, B, compact, mixes⟩ := steady.mixes (ε * x / 4) (by positivity)
  choose g mix mem using mixes
  choose γ _ t using fun a => compact.ultrafilter_le_nhds' (𝒰.map fun i => (C i).act (g i a, 1)) (univ_mem' (f := (𝒰 : Filter I)) (mem · a))
  obtain ⟨Z, dZ, cZ, sZ, oZ⟩ : ∃ Z, Disjoint X.sites Z ∧ Z.Countable ∧ X.forms.sites Λ ⊆ Z ∧ Terms Z f :=
    let ⟨Z, d, c, o⟩ := Terms.exists_countable fun _ : Unit => h.on
    ⟨_, (d.union_right h.off).mono_left Set.subset_union_right, c.union (X.forms.countable Λ), by simp, (o ()).mono (by simp)⟩
  obtain ⟨σ, copies, far⟩ := GaussianFoundations.exists_copies (Fin (m + 1) × Fin (l + 1)) X.countable cZ u dZ
  choose L τ onto line graph hom unit terms using fun a => X.exists_shift (σ a) (γ a.2)⁻¹ h.line
  obtain ⟨H, uH, oH, k⟩ := X.exists_common h.line u h.off (fun a => ⟨(line a).1, (line a).2.1, (line a).2.2.trans_le (Set.image_mono sZ)⟩) (cZ.image <| σ ·) copies.pairwise far
    (unit · f h.unit) (terms · Z f |>.2 oZ)
  choose k uk ok mk using k
  have off (a) := (h.on.mul oH).mul ((ok a).mono (Set.compl_subset_compl.2 Set.subset_union_left))
  choose r back using fun b : _ × β => onto b.1 (ρ b.2 * (f * H * k b.1))
  obtain ⟨W, cW, sU, sW, oρ, oW⟩ : ∃ W : Set Site, W.Countable ∧ U ⊆ W ∧ (∀ a, σ a '' Z ⊆ W) ∧ (∀ b, Terms W (τ b.1 (r b))) ∧ ∀ a, Terms W (k a) :=
    let ⟨W, _, c, o⟩ := Terms.exists_countable (U := ∅) (x := Sum.elim (fun b => τ b.1 (r b)) k) fun _ => ⟨by simp⟩
    ⟨_, c.union (h.countable.union (Set.countable_iUnion (cZ.image <| σ ·))), fun _ m => .inr (.inl m), fun a _ m => .inr (.inr (Set.mem_iUnion_of_mem a m)),
      fun b => (o (.inl b)).mono (by simp), fun a => (o (.inr a)).mono (by simp)⟩
  have dV : Disjoint ((⋃ a, σ a ⁻¹' W) \ Z ∪ X.sites) Z := Set.disjoint_sdiff_left.union_left dZ
  obtain ⟨F, mF, good, has⟩ := share (ρ := r) ⟨h.line, h.width, h.unit, h.mem, fun b =>
    ⟨(hom b.1 _).1 (by simpa only [map_mul, back, mul_assoc] using X.forms.comp_mem (h.ratio b.2).1 (mk b.1)), (terms b.1 ..).1 (by
      rw [back, Set.image_compl_eq (σ _).bijective, Set.EqOn.image_eq_self (copies.fix b.1)]
      exact (h.ratio _).2.mul ((off _).mono (Set.compl_subset_compl.2 Set.subset_union_right)))⟩,
    (Set.countable_iUnion fun a => cW.preimage (σ a).injective).mono Set.sdiff_subset, dV.mono_right sZ, oZ.mono dV.subset_compl_left⟩
  obtain ⟨V, dV, cV, oV⟩ := exists_sites (mF · |>.1) (mF · |>.2)
  obtain ⟨π, copies', far'⟩ := GaussianFoundations.exists_copies (Fin (m + 1) × Fin (l + 1)) cW ((Set.countable_iUnion (cV.image <| σ ·)).mono (Set.sdiff_subset (t := W))) cW Set.disjoint_sdiff_right
  have sub (a) : ⇑(π a * σ a) '' V ⊆ σ a '' Z ∪ π a '' ((⋃ b, σ b '' V) \ W) := Set.image_subset_iff.2 fun s m => by
    by_cases e : σ a s ∈ W
    · exact .inl ⟨s, by_contra fun k => dV.notMem_of_mem_right m ⟨Set.mem_iUnion_of_mem a e, k⟩, (copies'.fix a _ e).symm⟩
    · exact .inr ⟨_, ⟨Set.mem_iUnion_of_mem a ⟨s, m, rfl⟩, e⟩, rfl⟩
  let A (a) : BoundedOperatorFamily fun j : ℕ × I => Y j.2 := fun j => (π a * σ a) • F j ∘ (C j.2).T.move (g j.2 a.2, 1)
  have oA (a j y) : (A a j y).On (⇑(π a * σ a) '' V) := (oV ..).perm _
  have comm (a) := (Terms.pull 𝒰 C ⟨fun s => On.inter ((ok a).on s) ((oW a).on s)⟩).commute (on_form (oA a))
    ((((disjoint_compl_left.mono_right Set.subset_union_right).inter_left _).union_right ((far' a).inter_left' _)).mono_right (sub a))
  obtain ⟨N, eq⟩ := germ_surjective (pull 𝒰 C (f * H))
  refine ⟨_, inferInstance, fun a => pull 𝒰 C (f * H * k a) * form _ (A a), fun a => N * vals (A a), ?_, fun a => ⟨(bounded.tight _).mul (tight_form (good.mono fun j k => ?_)),
    (((off a).mono (Set.compl_subset_compl.2 Set.subset_union_left)).avoids).mul ⟨_, rfl, .of_forall fun j => ⟨_, cV.image _,
      ((((far a).mono_left Set.subset_union_left).union_right ((far' a).mono_left sU)).mono_right (sub a)).symm, oA a j⟩⟩, ?_, fun b => ?_⟩⟩
  · have key : Below (double 𝒰) (Y ·.2) M ε (fun _ _ => ball 0) fun j y => Finset.univ.sup (A · j y |>.lattice) := .of_mostly (t := fun _ => 1 + 2 / ε) <| good.mono fun j k => by
      have := mean_sup (t := 0) (Θ := 1 + 2 / ε) (σ := π * σ) (mix j.2) (mF j).1.choose_spec (oV j) (fun a b ne => (((copies.pairwise ne).union_right ((far' b).mono_left (sW a))).union_left
        (((far' a).mono_left (sW b)).symm.union_right (copies'.pairwise ne))).mono (sub a) (sub b)) one_pos (by simp; positivity) px m.succ_pos (by simpa using k.2)
      rw [add_zero, add_sub_cancel_left] at this
      refine (mostly_of_len (θ := 1 + 2 / ε) (by positivity) (le_trans ?_ this)).mono (le_mul_of_one_le_right (by positivity) (one _)) le_rfl
      grw [Nat.cast_succ, many]; field_simp; nlinarith
    exact (Germs.IsTightUnit.fills (eq ▸ bounded.isTightUnit_pull (x := f * H) (by simpa using h.unit.mul uH)) pos).left ((key.act N).between (fun _ _ => le_rfl) fun j y =>
      act_le_iff.2 (Finset.sup_le fun a m => act_le_iff.1 (Finset.le_sup_of_le m (act_mul ..).ge)))
  · exact deep_of_integral ((Cover.Flags.integral_move (C j.2).T _ k.1).perm _) (by simp [Fibre.height_standard])
  · obtain ⟨z, t, e, -⟩ := (bounded.isTightUnit_pull (uk a)).inv
    exact ⟨z, t, by beta_reduce; rw [map_mul _ (f * H), (comm a).right_comm, mul_assoc _ _ z, e, mul_one, map_mul, eq]; rfl⟩
  rw [← mul_assoc, ← map_mul, ← back (a, b)]
  exact has_move _ (g := (g · a.2)) (Tendsto.inv (t a.2)) (fun s => by rw [perm_mul, ← graph]; exact (On.fixed ((oρ (a, b)).on s) (copies'.fix a)).symm) (has (a, b)) (mF · |>.1)

theorem Setup.Ratios.exists_near (h : X.Ratios U f Λ w ρ) (p : 0 < ε) : ∃ F : BoundedOperatorFamily fun j : ℕ × I => Y j.2, Fresh (double 𝒰) U (std n (Φ w) + ε • std n 1) F ∧ (form (double 𝒰) F).Tight M ∧
    Below (double 𝒰) (Y ·.2) M ε (fun _ _ => ball 0) (F · · |>.lattice) ∧ ∀ b, (pull 𝒰 C (ρ b) * form _ F).Has (std n (Φ w) + ε • std n 1) := by
  have pos (i) := one_pos.trans_le (one i)
  obtain ⟨α, _, x, F, fills, k⟩ := h.option.exists_row pulls pw steady bounded one p
  choose tight off factor has using k
  obtain ⟨u, mu, firm, k⟩ := exists_firm_common_denominator (x := x) (D := fun _ => std n (Φ w) + ε • std n 1) (by simpa using has · none) (.inl <| off ·) h.countable one
  choose A mA eq using k
  obtain ⟨c, k⟩ := exists_slow (l := double 𝒰) (p := fun δ j (x : α → Bop (K j.2)) => (∀ a, (x a).lattice ≤ ball 0 ∧ (x a).On Uᶜ) ∧
      Mostly (Y j.2).gauss.mean 0 δ (fun y => Finset.univ.sup (A · j y |>.lattice)) fun y => (∑ a, A a j y * x a).lattice) fun δ p =>
    ((eventually_all.2 (mA · |>.poles.ring)).and (eventually_all.2 (mA · |>.off))).mono fun j k => (exists_sum k.1 k.2 h.countable p).imp fun _ k _ l => ⟨k.1, k.2.mono le_rfl l⟩
  let B (a) : BoundedOperatorFamily fun j : ℕ × I => Y j.2 := fun j _ => c j a
  have mB (a) : Fresh (double 𝒰) U 0 (B a) := ⟨.of_mem (.of_forall fun j => (Y j.2).const_mem _), (k 1 one_pos).mono fun _ k _ => (k.1 a).2⟩
  have both (a) := (mA a).mul (mB a)
  refine ⟨∑ a, A a * B a, ⟨fun δ p => (eventually_all.2 (both · |>.poles δ p)).mono fun j k => Finset.sum_apply j _ (fun a => A a * B a) ▸ sum_mem fun a _ => k a,
    (eventually_all.2 (both · |>.off)).mono fun j k => Finset.sum_apply j _ (fun a => A a * B a) ▸ .sum fun a _ => k a⟩, ?_, fills.right (.left (B := fun j y => Finset.univ.sup (A · j y |>.lattice)) (.sup (fun a => ?_) _)
      fun δ p => ⟨0, (k δ p).mono fun _ k => by simpa [B] using k.2⟩), fun b => ?_⟩
  · simp only [map_sum, map_mul, ← eq]
    exact .sum pos fun a => ((tight a).mul firm.tight).mul (tight_form ((k 1 one_pos).mono fun _ k => .of_forall fun _ => (k.1 a).1))
  · obtain ⟨z, t, e⟩ := factor a
    obtain ⟨u', t', inv, -⟩ := firm.inv
    exact ((t'.mul t).image (g := vals (A a)) pos (e.trans (show _ = form _ (A a) * _ by rw [← eq, mul_assoc, ← mul_assoc _ u', inv, one_mul]))).between (fun _ _ => le_rfl)
      fun _ _ => Finset.le_sup_of_le (Finset.mem_univ a) le_rfl
  simp only [map_sum, map_mul, ← eq, Finset.mul_sum, ← mul_assoc]
  exact .sum fun a => ((has a (some b)).times mu.poles.isForm (add_zero _)).times (mB a).poles.isForm (add_zero _)

theorem Setup.Ratios.exists_firm_multiplier (h : X.Ratios U f Λ w ρ) : ∃ F : BoundedOperatorFamily fun j : ℕ × I => Y j.2, Fresh (double 𝒰) U (std n (Φ w)) F ∧ (form (double 𝒰) F).IsTightUnit M ∧
    ∀ b, (pull 𝒰 C (ρ b) * form _ F).Has (std n (Φ w)) := by
  obtain ⟨t, F, k⟩ := exists_slow_curry (𝒰 := 𝒰) (p := fun δ j t (F : (Y j.2).Pt → Bop (K j.2)) => F ∈ (Y j.2).forms (std n (Φ w) + δ • std n 1) ∧ Off U F ∧
      Mostly (Y j.2).gauss.mean (t * M j.2) δ (F · |>.lattice) (fun _ => ball 0) ∧ Mostly (Y j.2).gauss.mean (t * M j.2) δ (fun _ => ball 0) (F · |>.lattice) ∧
      ∀ b, ∃ N, (∀ k, deg N k < δ) ∧ ∃ u ∈ (Y j.2).forms N, ∃ a ∈ (Y j.2).forms (std n (Φ w) + N), 1 - δ ≤ (Y j.2).gauss.rank u ∧
        ((Y j.2).gauss.mean fun y => rk ((C j.2).op (ρ b j.1) y * Bop.val (F y) * Bop.val (u y) - Bop.val (a y)).range) ≤ δ) fun ε p => by
    have q : 0 < ε / 3 := by positivity
    obtain ⟨F, m, tight, fills, has⟩ := h.exists_near pulls pw steady bounded one q
    obtain ⟨t, tight⟩ := (tight_iff (one_pos.trans_le <| one ·)).1 tight _ q
    obtain ⟨t', fills⟩ := fills _ q
    refine ⟨t ⊔ t', ?_⟩
    filter_upwards [m.poles _ q, m.off, tight, fills, eventually_all.2 fun b => Germs.IsForm.eventually q ((map_mul (germ (double 𝒰)) _ (vals F)).symm ▸ has b)] with j m o a b c
    have := zero_le_one.trans (one j.2)
    refine ⟨F j, fun δ l => ⟨narrow_mono (e := ε / 3 + ε / 3) (by rwa [add_smul, ← add_assoc]) (by linarith), o, a.mono (by gcongr; simp) (by linarith), b.mono (by gcongr; simp) (by linarith), fun b => ?_⟩⟩
    obtain ⟨u, mu, a, ma, k⟩ := c b
    exact ⟨(ε / 3 + ε / 3) • std n 1, by simp; linarith, u, by simpa using narrow_mono (D := 0) (e := ε / 3) (e' := ε / 3 + ε / 3) (a := u) (by simpa using mu.mem) (by linarith), a,
      by rwa [add_smul, ← add_assoc], by linarith [mu.rank], k.trans (by linarith)⟩
  have pos (i) := one_pos.trans_le (one i)
  exact ⟨F, ⟨fun δ p => (k δ p).mono fun _ => And.left, (k 1 one_pos).mono fun _ => (·.2.1)⟩,
    .of_fills (f := vals F) pos ((tight_iff pos).2 fun δ p => ⟨t, (k _ (by simpa)).mono fun _ => (·.2.2.1)⟩) fun δ p => ⟨t, (k _ (by simpa)).mono fun _ => (·.2.2.2.1)⟩,
    fun b => map_mul (germ (double 𝒰)) _ (vals F) ▸ isForm_of fun δ p => (k δ p).mono fun _ => (·.2.2.2.2 b)⟩

end SteinbergForms.Canonical.Map
