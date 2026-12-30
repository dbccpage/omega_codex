import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.GaugePlurisubharmonicity
import Gln.GaussianModel.SteinbergForms.Theta.Types

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set Theta
open Local (Sections)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
variable {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] {A J α : Type} [Fintype α] {ε : ℝ}

theorem exc_ker_eq_count_sub (C : Config K J) (p q : J) : exc (C.ker p) (C.ker q) = (C.comap ![p, p]).count (fun _ => ⊥) - (C.comap ![p, q]).count fun _ => ⊥ := by
  have this (q : J) : (C.comap ![p, q]).count (fun _ => ⊥) = rk (C.ker p ⊓ C.ker q) := by
    rw [Config.count_eq fun _ => Class.bot _]; congr 1; ext; simp [Fin.forall_fin_two]
  rw [this, this, inf_idem, excess_eq_rank_sub_rank_inf₂]

theorem eventually_lower {j : SitedFieldEmbedding k K₀} {x : Family K₀ A} (h : Family.Continuous j fun _ : Unit => x) {w : ℝ} (p : 0 < w) (q : α → A × ℝ) (e : 0 < ε) :
    ∀ᶠ η in 𝓝 0, ∀ {K : Lin} [Tensor K] {j' : SitedFieldEmbedding k K} {C}, Config.SameCounts j j' (x w) C → ∀ Y,
      |(C.comap fun a => ((q a).1, (q a).2 - η)).count Y - (C.comap q).count Y| ≤ ε := by
  have count (a : A) : Continuous fun ν : Fin 2 → ℝ => ((x w).comap ![(a, ν 0), (a, ν 1)]).count fun _ => ⊥ := by
    refine ((h ⟨1, fun _ => (), fun _ => w, fun _ => p, 2, 0, fun _ => a, 0, fun _ => ⊥⟩).comp (Continuous.prodMk_right fun _ => ((), Real.log w))).congr fun ν => ?_
    simp only [Function.comp, Test.count, Test.config, Test.vary, Real.exp_log p, j.map_bot]
    refine (Config.Apart.join_equiv Subsingleton.pairwise _ _).symm.trans ?_
    exact Config.equiv_of_ker (c := (Config.join fun _ : Fin 1 => x w).comap fun i => (0, a, ν i)) (c' := (x w).comap ![(a, ν 0), (a, ν 1)])
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (fun i => i) _
  have cont (a : A) : Continuous fun ν : ℝ × ℝ => exc ((x w).ker (a, ν.1)) ((x w).ker (a, ν.2)) := by
    simp only [exc_ker_eq_count_sub]
    exact ((count a).comp (f := fun ν : ℝ × ℝ => ![ν.1, ν.1]) (by fun_prop)).sub ((count a).comp (f := fun ν : ℝ × ℝ => ![ν.1, ν.2]) (by fun_prop))
  have small := ((continuous_finsetSum .univ fun a _ => (cont (q a).1).comp (f := fun η : ℝ × ℝ => ((q a).2 - η.1, (q a).2 - η.2)) (by fun_prop)).tendsto' 0 0
    (by simp)).eventually_le_const e
  filter_upwards [((Continuous.prodMk_left 0).tendsto 0).eventually small, ((Continuous.prodMk_right 0).tendsto 0).eventually small] with η a b K _ j' C same Y
  have le (p q : α → A × ℝ) : (C.comap p).count Y ≤ (C.comap q).count Y + ∑ a, exc ((x w).ker (p a)) ((x w).ker (q a)) := by
    have this (p : Fin 2 → A × ℝ) := same p fun _ => ⊥
    simp only [j.map_bot, j'.map_bot] at this
    simpa only [exc_ker_eq_count_sub, this, excess_self₃, mul_zero, add_zero] using C.count_comap_le_add p q Y Y
  simp only [Function.comp, sub_zero] at a b
  exact abs_sub_le_iff.2 ⟨by linarith [le (fun a => ((q a).1, (q a).2 - η)) q], by linarith [le q fun a => ((q a).1, (q a).2 - η)]⟩

theorem same_config {j : SitedFieldEmbedding k K₀} {j' : SitedFieldEmbedding k K} {x x'} (h : HaveSameType j j' (fun _ : Unit => x) fun _ => x') (p : Pattern k A) {t} (l : 0 ≤ t) (ν) :
    ((p.map j').config x' t ν).countIn (p.map j').mark ⊥ = ((p.map j).config x t ν).countIn (p.map j).mark ⊥ ∧
    ((p.map j').config x' t ν).reading (p.map j').mark ⊥ = ((p.map j).config x t ν).reading (p.map j).mark ⊥ := by
  have s : Config.SameCounts j j' ((p.map j).config x t ν) ((p.map j').config x' t ν) := (h.sameCounts () (add_pos_of_pos_of_nonneg p.degree_pos l)).comap _
  have this (Z : k.Sub Unit) : ((p.map j).config x t ν).countIn (p.map j).mark (j Z) = ((p.map j').config x' t ν).countIn (p.map j').mark (j' Z) := by
    have := s (fun a => a) (·.elim Z p.mark)
    exact (congrArg _ (funext fun a => by cases a <;> rfl)).trans (this.trans (congrArg _ (funext fun a => by cases a <;> rfl)))
  have a := this ⊥; have b := this ⊤
  simp only [j.map_bot, j'.map_bot, j.map_top, j'.map_top] at a b
  simp only [Config.reading, Config.mass, a, b, s.rk_ker]; exact ⟨trivial, rfl⟩

variable [SteinbergRankThree.Datum] {σ : Scale} [ValuedField K]

theorem exists_marked {Z : Set Site} (c : Z.Countable) {Y : α → K.Sub Unit} (o : ∀ a, On Zᶜ (Y a)) {w M} (p : 0 < w) (pM : 0 < M) (q : Option α → A × ℝ) (l : ∀ a, (q a).2 ≤ M) :
    ∃ P : Marked K A α, P.degree = w ∧ P.cond = q ∧ P.scale = M ∧ P.marks.mark = Y ∧ Disjoint P.sites Z := by
  choose π off n idem ran using fun a => Bop.exists_proj_off c (o a)
  choose S sub count on using fun a => (off a).exists_countable
  replace on (a) := (on a).mono (subset_iUnion S a)
  replace count := countable_iUnion count; replace sub := iUnion_subset sub
  generalize ⋃ a, S a = S at on count sub
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ (c.union count)
  replace new : Disjoint (Z ∪ S) (range u) := disjoint_right.2 (forall_mem_range.2 new)
  obtain ⟨U, C, proj, rank, oU, oC⟩ := exists_halves (K := K) ((c.union count).union (countable_range u))
  choose T sT cT oT using fun j : Fin 2 × Bool => (show (cond j.2 (C.v j.1) (C.w j.1)).On _ by cases j.2; exacts [(oC _).2, (oC _).1]).exists_countable
  replace oC : C.On (⋃ j, T j) := fun j => ⟨(oT (j, true)).mono (subset_iUnion ..), (oT (j, false)).mono (subset_iUnion ..)⟩
  replace cT := countable_iUnion cT; replace sT := iUnion_subset sT
  generalize ⋃ a, T a = T at oC cT sT
  exact ⟨⟨w, p, q, M, pM, l, u, inj, ⟨π, fun a => ⟨by simpa using n a, idem a⟩, T, cT, by sites, fun a => (on a).mono (by sites), U, proj, rank,
    by simpa [C.w_mul_v] using (oC 0).2.mul (oC 0).1, C, oC⟩, S, count, on⟩, rfl, rfl, rfl, funext ran, by simp only [Marked.sites]; sites⟩

def Doubles (e : Bop K) (v : Fin 2 → Bop K) : Prop := ∃ w : Fin 2 → Bop K, ∀ i j, w i * v j = if i = j then e else 0

variable [AdicField σ K] {m : ℕ} {G H Δ : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒮 : Sections σ A toH mat} {ι : G →* H} {c : Generic (m := m) (H := H) (A := A) k K₀ K} [Complete k] [IsRich k] [Complete K₀]

theorem Generic.IsDense.exists_problem (h : c.IsDense 𝒮 ι) (cont : Continuous ι) (d : ℕ) {b : ℝ} (pb : 0 < b) (e : 0 < ε) :
    ∃ β > 0, ∀ (p : Pattern k A) (s t M : ℝ) (Z : Set Site), (p.map c.far).Regular c.family d b → Z.Countable → (∀ a, On Zᶜ (p.mark a)) → 0 ≤ s → s + ε * M ≤ t →
      p.degree + t ≤ M → 0 < M → (∀ a, p.order a ≤ M) → ∀ N > 0, ∀ δ > 0, ∃ Q ∈ Marked.problems K 𝒮 ι c.adele c.matrix (Real.exp c.ratio), ∃ κ v,
        Q.scale = M ∧ Disjoint Q.sites Z ∧ Q.Fills univ ((rk ((p.map c.far).step c.family s) - δ) / 2) κ ∧ Doubles Q.new v ∧ (∀ j, ‖v j‖ ≤ 1 ∧ (v j).On Q.sites) ∧
        ∀ {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] [Local.Unbounded 𝒰] {x a}, Local.Tame (range fun i => (x i).2) → c.Good 𝒮 ι V x →
          Q.AddsSmallColength 𝒰 N κ β x a → Limited 𝒰 a → (∀ i, Q.new * a i = a i ∧ ‖a i‖ ≤ 1 ∧ (a i).On Q.freeᶜ) → ∀ j,
            exc (limitBoundedOperator V (v j * a ·)).val.range ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V x) t) ≤ ε := by
  refine ⟨(b * (min b 1 * ε / 6)) ^ d * ε / 5, by positivity, fun p s t M Z reg cZ oZ s0 gap deg M0 ord N N0 δ d0 => ?_⟩
  have μ0 : 0 < (b * (min b 1 * ε / 6)) ^ d := by positivity
  obtain ⟨g, g0, eg⟩ : ∃ g > 0, ε * M = 5 * g := ⟨ε * M / 5, by positivity, by ring⟩
  have D0 := p.degree_pos
  obtain ⟨ν, n0, n1, n2, mass⟩ : ∃ ν > 0, ν < b * g ∧ ν ≤ g ∧ (b * (min b 1 * ε / 6)) ^ d ≤ (b * ν / (p.degree + (s + 3 * g))) ^ d := by
    refine ⟨min b 1 * (ε * M) / 6, by positivity, by nlinarith [min_le_left b 1], by nlinarith [min_le_right b 1], ?_⟩
    grw [show p.degree + (s + 3 * g) ≤ M by linarith]; apply le_of_eq; congr 1; field_simp
  generalize (b * (min b 1 * ε / 6)) ^ d = μ at μ0 mass
  obtain ⟨τ, t0, eτ⟩ : ∃ τ > 0, μ * ε / 5 = (N + 1) * τ := ⟨μ * ε / 5 / (N + 1), by positivity, by field_simp⟩
  have w0 : 0 < p.degree + (s + 3 * g) := by positivity
  obtain ⟨P, e₁, e₂, e₃, e₄, dZ⟩ := exists_marked (K := K) cZ (fun a => c.const.on (oZ a)) w0 M0 (·.elim (p.probe, ν) fun a => (p.site a, p.order a - (s + 3 * g)))
    (Option.forall.2 ⟨by dsimp; linarith, fun a => by dsimp; linarith [ord a]⟩)
  obtain ⟨η, near, η0⟩ := (((eventually_lower h.continuous w0 P.cond t0).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have mark {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) : P.mark V = (p.map ((V.diag one_pos).comp c.const)).mark := by unfold Marked.mark; rw [e₄]; rfl
  have config {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (x : Family V.K A) : P.config x 0 = (p.map ((V.diag one_pos).comp c.const)).config x (s + 3 * g) ν := by
    simp only [Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero, e₂]; rfl
  refine ⟨_, ⟨_, inferInstance, P, _, half_pos η0, rfl⟩, _, (P.marks.v · * P.marks.w 1), e₃, dZ, P.fills cont
    (κ := 1 - ((p.map c.far).config c.family (s + 3 * g) ν).countIn (p.map c.far).mark ⊥) (fun u z m U n => ?_) (Real.exp_pos _) (half_pos η0) (lt_add_of_pos_right _ t0),
    ⟨(P.marks.v 1 * P.marks.w ·), fun i j => ?_⟩, fun j => ⟨Bop.deep_zero_iff.1 ((P.marks.copies.deep_v j).mul (P.marks.copies.deep_w 1)),
      ((P.marks.on_copies j).1.mul (P.marks.on_copies 1).2).mono fun _ m => .inl (.inr m)⟩, fun V _ _ x a tame good cheap lim new j => ?_⟩
  · obtain ⟨Y, y, tame⟩ := Local.exists_tame m
    obtain ⟨𝒱, V, y, free, sub, good⟩ := h.dense u z m _ (inter_mem y (Local.tendsto_translate c.matrix.1 n))
    have : Local.Unbounded 𝒱 := ⟨_, tendsto_natCast_atTop_atTop.mono_left free⟩
    have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V fun i => (u, y i)) d b := HaveSameType.regular (l := ()) good reg
    refine ⟨ℕ, 𝒱, V, fun i => (y i).translate c.matrix, c.value 𝒮 ι V fun i => (u, y i), range_subset_iff.2 fun i => (sub (mem_range_self i)).2,
      𝒮.converges_limit V _ ((tame.mono fun _ m => (sub m).1).range_translate _) (Real.exp_pos _),
      (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V fun i => (u, y i)) (s + 2 * g),
      Pattern.on_step _ (mark V ▸ fun a => (V.diag one_pos).on (on_range (P.marks.on_proj a))) _, ?_, ?_⟩
    · have x := reg.excess_step_le_reading (t := s + g) s0 n0 (by linarith) ⊥; have y := r.reading_le_excess_step (s := s + g) (t := s + 2 * g) (by positivity) n0 (by linarith) ⊥
      rw [(same_config good p (by positivity) ν).2, excess_bot₂] at y; rw [excess_bot₂] at x; linarith
    · have := r.fills_step (t := s + 3 * g) (s := s + 2 * g) n0 (by linarith)
      rw [config, mark, ← (same_config good p (by positivity) ν).1, sub_add, sub_le_sub_iff_left, le_sub_iff_add_le]; exact Eq.ge this
  · rw [mul_assoc, ← mul_assoc (P.marks.w i), P.marks.copies.w_mul_v]; split; exacts [by rw [P.marks.copies.mul_w]; rfl, by simp]
  have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V x) d b := HaveSameType.regular (l := ()) good reg
  have key := P.excess_columns_le (x := c.value 𝒮 ι V x) (𝒮.converges_limit V _ (tame.range_translate _) (Real.exp_pos _)) cheap lim new (η := η) (half_lt_self η0) N0 j
    ((p.map ((V.diag one_pos).comp c.const)).on_step (c.value 𝒮 ι V x) (mark V ▸ fun a => (V.diag one_pos).on (on_range (P.marks.on_proj a))) t)
  have weight : |(1 - (P.config (c.value 𝒮 ι V x) η).mass) - (1 - (P.config (c.value 𝒮 ι V x) 0).mass)| ≤ τ := by
    have this (C : Config V.K (Option (Fin p.n))) : 1 - C.mass = C.count (·.elim ⊥ fun _ => ⊤) := by
      rw [Config.mass, sub_sub_cancel, C.rk_ker]; exact C.count_comap (Y := (·.elim ⊥ fun _ => ⊤)) (fun _ : Unit => none) (by simp [Option.forall])
    simp only [this, Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero]; exact near (HaveSameType.sameCounts good () w0) _
  replace near (X) : |(P.config (c.value 𝒮 ι V x) η).countIn (P.mark V) X - (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) X| ≤ τ := by
    simp only [Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero]; exact near (HaveSameType.sameCounts good () w0) _
  have top := Config.span_le.1 (r.span_le_step (s := s + 3 * g) (t := t) (by positivity) n0 (by nlinarith))
  have bot := (same_config good p (t := s + 3 * g) (by positivity) ν).1
  replace mass := mass.trans (r.mass (t := s + 3 * g) (by positivity) n0 (by rw [Pattern.map_degree]; nlinarith))
  rw [← config, ← mark] at top bot; rw [← config] at mass
  generalize (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V x) t = X at key top
  have lo := exc_nonneg (limitBoundedOperator V (P.marks.v j * P.marks.w 1 * a ·)).val.range X
  have hi := (excess_le_rk₂ (limitBoundedOperator V (P.marks.v j * P.marks.w 1 * a ·)).val.range X).trans (rk_le_one _)
  refine le_of_mul_le_mul_left ?_ μ0
  have := mul_le_mul_of_nonneg_left (le_of_abs_le (near ⊥)) N0.le; have := mul_pos N0 t0; have := mul_le_of_le_one_right t0.le hi
  change (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) ⊥ = _ at bot
  change (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) X = (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) ⊤ at top
  rw [← bot] at key; beta_reduce
  linarith [le_of_abs_le (near ⊥), le_of_abs_le (near ⊤), neg_le_of_abs_le (near X), 
    mul_le_mul_of_nonneg_right (show μ - τ ≤ (P.config (c.value 𝒮 ι V x) η).mass by linarith [le_of_abs_le weight, show μ ≤ (P.config (c.value 𝒮 ι V x) 0).mass from mass]) lo]

end SteinbergForms.Filling.Chow
