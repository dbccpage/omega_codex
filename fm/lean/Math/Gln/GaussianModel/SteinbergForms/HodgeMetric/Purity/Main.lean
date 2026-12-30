import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.FibresToLists
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.RowRelations
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.Main

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Tame Cover
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {s ε η C : ℝ}
  {f u : Frac Y 𝒰} {r : ℕ → Y.Pt → Bop K} {U : Set Site}

theorem deep_iff {a : Bop K} : a.Deep s ↔ a.lattice ≤ ball s := Bop.norm_le_iff ..

theorem ball_le_sup (a) {b : Bop K} (h : b.lattice ≤ ball (-s)) : ball s ≤ twist s (1 - a * b).lattice ⊔ a.lattice := by
  have := Bop.lattice_add_le (1 - a * b) (a * b)
  grw [sub_add_cancel, Bop.lattice_mul a b, h, act_ball] at this
  simpa [Bop.lattice] using (twist s).mono this

theorem eventually_bounded (h : Ops Y r) (i) : ∀ᶠ s in atTop, ∀ y, (r i y).lattice ≤ ball (-s) :=
  have ⟨L, k⟩ := h.bounded i; (eventually_ge_atTop (-L)).mono fun _ l y => (deep_iff.1 (k y)).trans (ball_le_ball (by linarith))

theorem filler {b} (h : Rep Y.gauss f r) (k : IsUnit f) (e : Rep Y.gauss f⁻¹ b) :
    Rep Y.gauss (0 : Frac Y 𝒰) (1 - r * b) ∧ ∀ i, ∀ᶠ s in atTop, ∀ y, ball s ≤ twist s ((1 - r * b) i y).lattice ⊔ (r i y).lattice := by
  have m := h.mul e
  refine ⟨⟨⟨fun i => .sub .one (m.off i), fun i => ?_⟩, by rw [map_sub, ← m.eq, Cover.mul_inv k]; simp⟩,
    fun i => (eventually_bounded e.1 i).mono fun _ l y => ball_le_sup _ (l y)⟩
  obtain ⟨s, l, p⟩ := ((eventually_bounded m.1 i).and (eventually_ge_atTop 0)).exists
  exact ⟨-s, fun y => deep_iff.2 (by rw [sub_eq_add_neg]; exact (Bop.lattice_add_le ..).trans (sup_le (by simpa using ball_le_ball (neg_nonpos.2 p)) (by simpa using l y)))⟩

theorem lies_inv (k : IsUnit f) (o : Laurent.Lies U f) : Laurent.Lies U f⁻¹ :=
  o.of fun g e => k.mul_left_cancel (by nth_rw 1 [← e]; rw [← smul_mul', Cover.mul_inv k, smul_one])

theorem eventually_full (h : Rep Y.gauss f r) (k : IsUnit f) (o : Laurent.Lies Y.sitesᶜ f) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, ∀ᶠ s in atTop, (Y.gauss.mean fun y => gens (ball s) (r i y).lattice) ≤ ε := by
  obtain ⟨b, e⟩ := exists_rep (x := f⁻¹) Y.gauss (lies_inv k o)
  obtain ⟨e, l⟩ := filler h k e
  generalize 1 - r * b = z at *
  have := tendsto_joint 𝒰 (fun _ => Y.gauss.mean) fun p => (z p.1 p.2).rank
  rw [← Rand.norm_mk, ← e.eq, map_zero, norm_zero] at this
  filter_upwards [this.eventually_le_const p] with i small
  refine (l i).mono fun s l => (Y.gauss.mean.mono fun y => ?_).trans small
  have := (z i y).lattice_within
  grw [gens_mono (l y) le_rfl, gens_sup, gens_le_rk]; simp [Bop.rank]

theorem exists_row {J : Type} [Fintype J] {F : J → Frac Y 𝒰} {j₀} (k : IsUnit (F j₀)) (c : U.Countable) (l : Y.sites ⊆ U) (o : ∀ j, Laurent.Lies Uᶜ (F j)) :
    ∃ (R : Option J → _) (W : _), W.Countable ∧ Disjoint U W ∧ (∀ j, Rep Y.gauss (j.elim 0 F) (R j) ∧ ∀ i y, (R j i y).On W) ∧
      ∀ i, ∃ b, ∀ y, (Finset.univ.sup fun j => (R j i y).lattice) ∈ Set.Icc (ball b) (ball (-b)) := by
  choose R W rep cW d on using fun j : Option J => exists_deep Y.gauss (exists_count Y.gauss (j.elim (F j₀)⁻¹ F)).choose_spec c l <| by
    cases j; exacts [lies_inv k (o j₀), o _]
  replace on (j i y) := (on j i y).1.mono (Set.subset_iUnion W j)
  obtain ⟨z, full⟩ := filler (rep j₀) k (rep none)
  let R' (j : Option J) := j.elim (1 - R j₀ * R none) (R ·)
  have all : ∀ j, Rep Y.gauss (j.elim 0 F) (R' j) ∧ ∀ i y, (R' j i y).On (⋃ j, W j)
    | none => ⟨z, fun _ _ => .sub .one ((on ..).mul (on ..))⟩
    | some j => ⟨rep j, on j⟩
  refine ⟨R', _, Set.countable_iUnion cW, Set.disjoint_iUnion_right.2 d, all, fun i => Eventually.exists (f := atTop) ?_⟩
  filter_upwards [full i, eventually_ge_atTop 0, eventually_all.2 fun j => eventually_bounded (all j).1.1 i] with b low p up y
  have le (j) := Finset.le_sup (f := fun j => (R' j i y).lattice) (Finset.mem_univ j)
  exact ⟨(low y).trans (sup_le ((twist_le _ p).trans (le none)) (le j₀)), Finset.sup_le fun j _ => up j y⟩

variable [V.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} {Q : Frame K G P}

variable (Φ : Framed Y V φ.pt) (all : v.frames = V.frames) (gen : ∀ b, Tendsto φ.pt (T.vertex b 0).mean.ae V.generic)
  (atom : ∀ m > 0, ∃ g > 0, Φ.kernels.Atom g m)
include all gen atom

theorem eventually_generates (c : φ.Cornered h f u) (cU : U.Countable) (dY : Disjoint Y.sites (U ∪ Q.sites)) (dX : Disjoint U Q.sites) (oU : Laurent.Lies U f)
    (rep : Rep Y.gauss f r) (on : ∀ i y, (r i y).On U) (mem : Q ∈ v.frames) (pε : 0 < ε) (ε₁ : ε ≤ 1) (pη : 0 < η) (pC : 0 < C) :
    ∃ d > 0, ∃ e > 0, ∀ᶠ i in 𝒰, ∀ᶠ s in atTop, ∃ O ⊇ U, O.Countable ∧ Disjoint O Q.sites ∧ ∀ᶠ β : Cell G in G.thin, ∀ Λ : K.Mod Unit,
      Lies Oᶜ Λ → Λ ≲ ball 0 → span Λ = Q.space → Balanced Y.gauss.mean Q.space (fun y => Q.K (φ.pt y) β) (Q.unit * β.area) Λ d e →
        ∃ B, Generates Y.gauss.mean Q.space (fun y => Q.K (φ.pt y) β) (Q.unit * β.area) (fun y => ((r i y).lattice ⊔ ball s) * Λ) B C ε (ε ^ 2 / 16) η := by
  have cX := Q.countable
  have small {f : ℝ → ℝ} {c} (l : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝 0, f x < c := k.continuousAt.eventually_lt_const l
  have pQ := Q.rk_pos
  have pv := G.vol_pos Q.width_pos
  obtain ⟨g, pg, atom⟩ := atom (ε ^ 2 * η / 64) (by positivity)
  obtain ⟨e, pe, e₁, e₂⟩ := ((small (f := (12 * ·)) (c := ε) (by simpa)).and (small (c := ε ^ 2 / 16)
    (f := fun e => e * (3 + 12 / (g / 2) + (3 + 12 / (g / 2)) / η) + (e + (ε ^ 2 * η / 64 + ε ^ 2 * η / 64)) / η) (by field_simp; nlinarith [mul_pos pg (mul_pos (pow_pos pε 2) pη)]))).exists_gt
  obtain ⟨M, pM, lip⟩ := ((by unfold DimGroup.vol; fun_prop : DifferentiableAt ℝ (fun t : ℝ => G.vol (t • Φ.width 1 + Q.width)) 0).isBigO_sub).exists_pos
  obtain ⟨δ, pδ, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| lip.bound.and <| (small (f := (2 * ·)) (c := C) (by simpa)).and <|
    (small (f := (2 * M * ·)) (c := e / 3 * G.vol Q.width) (by simp; positivity)).and <|
    (eventually_all.2 fun k => small (f := (2 * ·)) (c := Q.width k) (by simpa using Q.width_pos k)).and <|
    small (f := fun δ => G.vol (Q.width + both (4 * δ))) (c := (1 + e / 3) * G.vol Q.width) (by simpa [show both 0 = 0 from rfl, pv]) (by unfold DimGroup.vol; fun_prop)
  have near' {t} (m : t ∈ Set.Ioc 0 δ) := near (x := t) (by simpa [abs_of_pos m.1] using m.2)
  obtain ⟨-, δ₁, δ₂, δ₃, δ₄⟩ := near' ⟨pδ, le_rfl⟩
  obtain ⟨t, mt, δ', mδ, L, J, _, ⟨j₀⟩, F, card, line, width, lies, sec, flat⟩ := Kernels.exists_flat (ε := e * e / 6) Φ all gen atom pg (by positivity) c cU cX dY dX oU
    (by positivity) pδ
  replace lies (j) : Laurent.Lies _ (F j) := lies.of fun _ q => congrFun (congrArg Prod.snd q) j
  obtain ⟨R, W, cW, dW, reps, row⟩ := exists_row (sec j₀).2 (Y.countable.union (cU.union cX)) Set.subset_union_left lies
  have dQ := dY.mono_right Set.subset_union_right
  obtain ⟨k, ek⟩ : ∃ k : ℝ, Nat.card (Option J) = k := ⟨_, rfl⟩
  obtain ⟨k₁, k₂⟩ : 1 ≤ k ∧ k * t ≤ 2 * δ := by simp [← ek]; linarith [mt.2]
  have wide : G.vol (Φ.width (Divisor.deg (wt n t)) + Q.width) < (1 + e / 3 / k) * G.vol Q.width := by
    have := (le_abs_self _).trans (near' mt).1
    rw [show Divisor.deg (wt n t) = t • 1 by ext; simp, map_smul]
    simp [abs_of_pos mt.1] at this
    field_simp; nlinarith only [this, k₁, k₂, δ₂, pM]
  refine ⟨(C - 2 * δ) / (2 / e + 2), div_pos (by linarith) (by positivity), e / 6 / k, by positivity, ?_⟩
  filter_upwards [flat r (R <| some ·) rep on fun j => (reps j).1, eventually_full rep c.unit (oU.mono (by sites)) (ε := e * e / 6) (by positivity),
    φ.exists_relations h (F := (Option.elim · 0 F)) (ε := e / 3 * (e * e)) line (Option.rec (zero_mem _) (sec · |>.1)) (reps · |>.1) mem Y.countable dQ
      (Option.rec ⟨∅, by simp⟩ fun j => (lies j).mono (Set.compl_subset_compl.2 (Set.union_subset_union_right _ Set.subset_union_right)))
      (fun j i y => ((reps j).2 i y).mono (by clear * - dW; sites)) pδ (fun _ => by rw [width]; exact mδ.2) (δ₃ · |>.le) δ₄ (by positivity)]
    with i ⟨S₀, flat⟩ full ⟨Γ, lΓ, _, oΓ, rΓ, rel⟩
  obtain ⟨b, row⟩ := row i
  filter_upwards [full, eventually_bounded rep.1 i, eventually_ge_atTop 0] with s full bound ps
  obtain ⟨N, N', lattices, often⟩ := flat (S₀ + 4 * b + δ + s)
  obtain ⟨W', sW, cW', oN⟩ : ∃ W' ⊆ (U ∪ Q.sites)ᶜ, W'.Countable ∧ ∀ j, Lies W' (N j) ∧ Lies (U ∪ W') (N' j) := by
    obtain ⟨O, cO, k⟩ := exists_lies_family fun j => (N j).prod (N' j)
    refine ⟨O ∩ (U ∪ Q.sites)ᶜ, Set.inter_subset_right, cO.mono Set.inter_subset_left, fun j => ?_⟩
    obtain ⟨a, b⟩ := Lies.summands (k j)
    exact ⟨Lies.inter a (lattices j).2.2.1, Lies.mono (Lies.inter b (lattices j).2.2.2) (by clear * -; grind)⟩
  have mQ := all ▸ mem
  obtain ⟨ψ, mat, pν, fits, χ, corank, diag⟩ := (often.and_eventually <| Φ.kernels.pos.and <| (Φ.thin_fits (ample_wt mt.1)).and <|
    Φ.exists_diagonal ⟨Q, mQ, .refl _⟩ (Φ.algebraic mQ) dQ (ample_wt mt.1) wide).exists
  have dO : Disjoint (U ∪ (Y.sites ∪ (W ∪ W'))) Q.sites := by clear * - dY dW sW dX; sites
  have cO := Y.countable.union (cW.union cW')
  refine ⟨_, Set.subset_union_left, cU.union cO, dO, ?_⟩
  filter_upwards [rel, diag, V.thin_fits mQ, Cell.thin_ne_zero, Cell.tendsto_area_thin.eventually_le_const (div_pos (mul_pos pe pQ) Q.unit_pos)] with β rel diag fit ne thin Λ oΛ wΛ sΛ bal
  obtain ⟨S⟩ := nonempty_row (F := fun j => R j i) (U := U) (W := Y.sites ∪ (W ∪ W')) (Δ := mixed Y φ.pt _ Q χ) (Γ := Γ)
    (Option.elim'_none_some (R · i) ▸ matches_option mat (R none i))
    ⟨mul_pos Q.unit_pos (Cell.area_pos.2 ne), pν, half_pos pg, pe, pQ, by linarith, (le_div_iff₀' Q.unit_pos).1 thin, ps, div_pos (by linarith) (by positivity)⟩ pδ.le
    ⟨cU, cO, by clear * - dY dW sW; sites, On.compl Q.on_space dO, oΛ, by simp, oΓ⟩
    (Option.rec (by simp) fun j => ⟨(lattices j).1, (lattices j).2.1, Lies.inr (Lies.inr (oN j).1), Lies.mono (oN j).2 (by clear * -; grind)⟩)
    (fun y j => ((reps j).2 i y).mono (by clear * - dW; sites)) row (fun y => ⟨on i y, bound y⟩) full ⟨wΛ, sΛ, bal⟩
    (fun y => ⟨On.compl (Q.on_K ..) dO, Q.K_le .., V.exc_K fit _⟩) ⟨_, Q.countable, fun _ => Q.on_K ..⟩
    ⟨by positivity, by grw [← k₁]; linarith⟩ (fun y => ⟨Φ.excess_frame_Z_eq_degree_mul_area fits _, (diag _).trans_eq (sup_comm ..)⟩) ⟨(Φ.algebraic mQ).mixed_le dQ .., lΓ⟩
    (by rw [← Nat.card_eq_fintype_card] at rΓ; rw [ek] at rΓ ⊢; grw [corank, ← rΓ]; rw [show Φ.kernels.ν ψ = Φ.degree * Cell.area (G := G) ψ from rfl]
        exact le_of_eq (by field_simp; ring)) (rel.trans_eq (by ring))
  convert S.setup.some.generates pη e₁.le ε₁ e₂
  field_simp; ring

theorem generated (c : φ.Cornered h f u) (o : Laurent.Lies Y.sitesᶜ f) : Rational.Generated φ f := fun ε ⟨p, l⟩ => by
  obtain ⟨r, U, rep, cU, dU, on⟩ := exists_deep Y.gauss (exists_count Y.gauss f).choose_spec Y.countable le_rfl o
  obtain ⟨W, sW, cW, oW⟩ := o.exists_countable
  obtain ⟨Q, mem, w, dQ⟩ := v.exists_frame_off (w := both ε) (Y.countable.union (cU.union cW)) fun _ => p
  obtain ⟨d, pd, e, pe, k⟩ := eventually_generates Φ all gen atom (η := ε ^ 2 / 16 * ε) c (cU.union cW) (by clear * - dU sW dQ; sites) (by clear * - dQ; sites)
    (oW.mono Set.subset_union_right) rep (fun i y => (on i y).1.mono Set.subset_union_left) mem p l (by positivity) p
  refine ⟨ε ^ 2 / 16, ⟨by positivity, by nlinarith⟩, r, (Frac.on_gauss f).symm.trans rep.eq, ?_⟩
  filter_upwards [k, eventually_full rep c.unit o (ε := ε ^ 2 / 16 * ε / 2) (by positivity)] with i k full
  obtain ⟨s, ⟨O, sO, cO, dO, k⟩, full, bound, ps⟩ := (k.and (full.and ((eventually_bounded rep.1 i).and (eventually_ge_atTop 0)))).exists
  refine ⟨Q, mem, fun _ => by rw [w], by clear * - dQ; sites, e, pe, k.frequently.mono fun β k => ⟨d, pd, O, cO, dO, fun Λ le ge off bal => ?_⟩⟩
  obtain ⟨B, k⟩ := k Λ off (by within) (by simpa using (span.mono le).antisymm ge.span_le) bal
  exact ⟨_, B, s, fun y => ⟨(Lies O).sup ((on i y).1.mono (Set.subset_union_left.trans sO)).lattice (lies_ball _ s), le_sup_right,
    sup_le (bound y) (ball_le_ball (by linarith))⟩, by simpa [gens_of_le, sup_comm _ (ball s)] using full, k⟩

end SteinbergForms.Pure
