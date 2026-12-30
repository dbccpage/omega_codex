import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SlidingSubmodules
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelIdealRational
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SpanningForms

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points hiding Separates
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] [ValuedField K] {ι κ α P Γ : Type} [Finite ι] [Fintype κ] [Finite α] [Group Γ] {S T : Set Site} {θ ε r : ℝ}

theorem image_tens (f : K.Map ι α) {R : K.Sub κ} {X} (o : On S f.graph) (x : On S X) (r : On Sᶜ R) : (f.right κ).image (R.tens X) = R.tens (f.image X) := by
  simpa only [sub_product, act_sub, span_sub] using congr(ValuedField.span $(right_product (M := sub R) f (sub X) o))

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒯 : Y.Toric Γ} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt}
  {D E : Filling.Divisor n} {v : Y.Vertex}
set_option linter.unusedSectionVars false

variable (V pt) in
def exprs : FunctionFieldWithConstants K Y.Pt := .span {A | ∃ N ψ, V.Fits N ψ ∧ (fun y => N.K (pt y) ψ) = A}
  (fun g _ ⟨N, ψ, f, e⟩ => ⟨N.move g, ψ, f.move g, e ▸ rfl⟩) fun _ ⟨N, _, _, e⟩ => ⟨_, N.countable, fun _ => e ▸ N.on_K ..⟩

theorem mem_exprs {N : α → _} {ψ} (f : ∀ k, V.Fits (N k) ((ψ : α → _) k)) (R : K.Sub (_ ⊕ ι)) : (exprs V pt).Mem fun y => R.relImage (Frame.block N ψ (pt y)) :=
  ⟨α, ‹_›, fun k => ⟨_, _, _, f k, rfl⟩, R, rfl⟩

include F in
theorem eventually_sections {N : κ → _} {ψ : κ → _} (fit : ∀ k, V.Fits (N k) (ψ k)) (d : ∀ k, Disjoint Y.sites (N k).sites) {R : K.Sub (_ ⊕ Unit)} (o : On Y.sitesᶜ R) (p : 0 < ε) :
    letI A y := R.relImage (Frame.block N ψ (pt y))
    ∀ᶠ w in atTop, exc ((value Y A).pow _ ⊓ Y.gauss.jets _) ((Y.gauss.jet _ (std n w)).image (Cover.Lengths.sections Y (std n w) A)) ≤ ε * rk (Y.frame (std n w)) := by
  have r := Reads.pi fun k => (F.algebraic (fit k).mem).reads (d k) (ψ k)
  have val : value Y (fun y => R.relImage (Frame.block N ψ (pt y))) = _ := ((Reads.const o).relImage r).value_eq
  have big (j) : Tendsto (F.width · j) atTop atTop := by
    obtain ⟨σ, c, z, e⟩ := F.diagonal
    simpa [e] using (tendsto_atTop_atTop.2 fun b => ⟨fun _ => b, fun (w : Fin 2 → ℝ) h => h (σ j)⟩).const_mul_atTop (z j)
  have lim := tendsto_finsetSum .univ fun k _ => ((((by fun_prop : Continuous fun x => G.vol (1 + x)).tendsto 0).comp (tendsto_pi_nhds.2 fun j =>
    (big j).const_div_atTop (((N k).width + V.bound • (ψ k).peak) j))).sub_const 1).mul_const ((N k).unit * (ψ k).area)
  filter_upwards [lim.eventually_le_const (u := ε) (by simpa [DimGroup.vol]), eventually_ge_atTop 1,
    eventually_all.2 fun k => eventually_all.2 fun j => (big j).eventually_ge_atTop (V.bound * (ψ k).peak j)] with w small one wide
  have amp : (std n w).Ample := fun k => by simpa using one_pos.trans_le (one k)
  let j := Y.gauss.jet (std n w) (std n w)
  let C := Lin.Sub.pi fun p : κ × Unit => j.image (Cover.mixed Y pt (std n w) (N p.1) (ψ p.1))
  have exact : ((Lin.Sub.pi fun p : κ × Unit => Cover.mixed Y pt (std n w) (N p.1) (ψ p.1)).comap (.pull (Prod.map .inl id)) ⊓ R.tens (Y.frame (std n w))).map (.pull (.inr (), ·)) ≤
      Cover.Lengths.sections Y _ fun y => R.relImage (Frame.block N ψ (pt y)) := by
    refine le_inf (Lin.Sub.map_le_iff.2 fun s m => by simpa using! (mem_tens.1 m.2).2 (.inr ())) (le_iInf fun E => Lin.Sub.map_le_iff.2 fun s m =>
      Lin.Sub.mem_comap.2 (Lin.Map.mem_preimage.2 (mem_pow.2 fun i => ?_)))
    have u := (mem_tens.1 ((image_tens _ (Y.gauss.on_jet _ E) (Y.on_frame _) o).le (Lin.Map.mem_image.2 ⟨s, m.2, rfl⟩))).1 i
    refine val ▸ ⟨_, ⟨Lin.Sub.mem_comap.2 (Lin.Sub.mem_pi.2 fun a => ?_), u⟩, by simp [Function.comp_def]⟩
    simpa using jet_mem (Lin.Sub.mem_pi.1 (Lin.Sub.mem_comap.1 m.1) (a, ())) E i
  have key : ((Cover.Lengths.along _ R).relImage C ⊓ (Y.gauss.jets _).right _).reindex (.punitProd _) ≤
      j.image (Cover.Lengths.sections Y _ fun y => R.relImage (Frame.block N ψ (pt y))) := fun x m => by
    obtain ⟨m, J⟩ := mem_reindex.1 m
    obtain ⟨c, k, m⟩ := mem_relImage.1 m
    obtain ⟨s, t, e⟩ := Lin.Map.mem_image.1 ((image_tens j (Y.gauss.on_jet ..) (Y.on_frame _) o).ge (x := fun p => p.1.elim (fun k => c (k, p.2)) fun _ => x p.2)
      (mem_tens.2 ⟨fun i => by convert mem_left.1 (mem_reindex.1 m) i with a; cases a <;> rfl, Y.gauss.image_jet .. ▸
        Sum.rec (fun a => Lin.Map.image_mono _ le_top (Lin.Sub.mem_pi.1 k a)) (mem_right.1 J)⟩))
    refine Lin.Map.mem_image.2 ⟨_, exact ⟨s, ⟨Lin.Sub.mem_comap.2 (Lin.Sub.mem_pi.2 fun (a, _) => ?_), t⟩, rfl⟩, funext fun i => by simpa using! congrFun e (.inr (), i)⟩
    obtain ⟨z, h, f⟩ := Lin.Map.mem_image.1 (Lin.Sub.mem_pi.1 k (a, ()))
    obtain rfl : z = fun i => s (.inl (a, ()), i) := sub_eq_zero.1 (Lin.Sub.mem_bot.1 ((Y.gauss.frame_inf_ker _).le <| Lin.Sub.mem_inf.2 ⟨sub_mem h.1 ((mem_tens.1 t).2 _),
      Lin.Map.mem_preimage.2 (Lin.Sub.mem_bot.2 (by rw [map_sub, f, sub_eq_zero]; ext i; simpa using (congrFun e (.inl (a, ()), i)).symm))⟩))
    simpa
  have e (B : κ → K.Sub Unit) (J : K.Sub (Fin (Y.dim (std n w)))) : (Lin.Sub.pi B).tens J = .pi fun p => (B p.1).pow _ ⊓ J := by
    ext; simp [forall_and, Unique.forall_iff (α := Unit), forall_comm (α := Fin _)]
  grw [excess_mono₃ le_rfl key, inf_comm, ← reindex_unit_tens, excess_reindex, excess_inf_le₂, show exc (Lin.Sub.tens ..) (Lin.Sub.right ..) = 0 by simp [tens], val, excess_mono₃ (r.le_along o _) le_rfl,
    exc_relImage_le₂, excess_self₃, e, excess_pi₂, Finset.sum_le_sum fun (p : κ × Unit) _ => F.excess_diagonal_jets_le ⟨amp, (fit p.1).small, by rw [Filling.Divisor.deg_std]; exact wide p.1⟩ (fit _) (d _), ← small]
  · simp only [F.rk_frame amp, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit), Finset.sum_mul, zero_add, add_zero, Filling.Divisor.deg_std, Function.comp]
    refine Finset.sum_le_sum fun k _ => ?_
    generalize (N k).width + V.bound • (ψ k).peak = c
    rw [show F.width w + c = (1 + fun j => c j / F.width w j) * F.width w by ext j; have := (F.width_pos amp j).ne'; simp_all [add_mul], G.vol_mul]; linarith
  exact rk_nonneg _

theorem dist_range {A a} {B} {X : K.Sub _} (r : Reads Y A B) (h : Y.Acts E D a) (l : X ≤ Y.frame D ⊓ (Y.gauss.jet D D).preimage (B.pow _))
    (near : (Y.gauss.mean fun y => dist (Bop.val (a y)).range (A y)) ≤ ε) (wide : (1 - ε) * rk (Y.frame D) ≤ rk (Y.frame E))
    (most : exc (B.pow _ ⊓ Y.gauss.jets D) ((Y.gauss.jet D D).image X) ≤ ε * rk (Y.frame D)) : dist (Y.act E D a).range X ≤ 6 * ε * rk (Y.frame D) := by
  have e {P : Type} (a : P → Bop K) (y) : HodgeMetricFramesVote.ev (.of fun _ _ : Unit => a) y = Bop.val (a y) := by ext; simp
  have v : Reads Y (fun y => (Bop.val (a y)).range) (Bop.val (Y.gauss.value a)).range := by
    convert! Reads.top.image (g := .of fun _ _ : Unit => a) fun _ _ => ⟨⟨_, h.1⟩, h.2⟩ using 3
    exacts [by rw [e], by ext; simp [Cover.Lengths.gaussValueMap_apply]]
  rw [← v.dist_eq r] at near
  have z := rk_nonneg (Y.frame D)
  have x : exc (Y.act E D a).range X ≤ rk (Y.frame D) * ε + ε * rk (Y.frame D) := by
    have : (Y.gauss.jet D D).image (Y.act E D a).range ≤ Y.gauss.jets D ⊓ (Bop.val (Y.gauss.value a)).range.pow _ := le_inf (Lin.Map.image_mono _ le_top) <| by
      rw [← Lin.Map.image_comp, Y.gauss.jet_act _ h.1 h.2]
      exact Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => Y.gauss.jet E D x i, trivial, by simp [diag_apply]⟩)
    rw [exc, ← Y.gauss.rk_jet (sup_le (h.image_le _) (l.trans inf_le_left)), ← Y.gauss.rk_jet (l.trans inf_le_left), Lin.Map.image_sup, ← exc]
    grw [excess_mono₃ this le_rfl, excess_triangle₄ _ (B.pow _ ⊓ Y.gauss.jets D), most, inf_comm (B.pow _), ← reindex_unit_tens, ← reindex_unit_tens, excess_reindex, v.excess_tensor_jets D r, excess_le_dist₂, near]
  have y : rk X ≤ rk (Y.frame D) * (Y.gauss.rank a + ε) := by
    grw [← Y.gauss.rk_jet (l.trans inf_le_left), le_inf (Lin.Map.image_mono _ le_top) (Lin.Map.image_le_iff.2 (l.trans inf_le_right)), ← reindex_unit_tens, rk_reindex,
      r.rk_jets, rk_le_rk_add_excess B (Bop.val (Y.gauss.value a)).range, excess_le_dist₂, dist_comm, near, v.rk_eq]; rfl
  have u : Y.gauss.rank a ∈ Set.Icc 0 1 := Y.gauss.mean.mem_Icc fun _ => ⟨Bop.rank_nonneg _, Bop.rank_le_one _⟩
  simp only [dist_eq_excess_add_excess, exc, sup_comm X] at x ⊢
  nlinarith [Y.gauss.le_rk_act h, u.1, u.2, mul_nonneg (dist_nonneg.trans near) z]

theorem gens_sub_inf {A B : K.Sub ι} {L} (w : L ≲ ball 0) : gens (sub A ⊓ L) (sub B ⊓ L) ≤ exc A B := by
  have e : gens (sub A ⊓ L) (sub B ⊓ L) = gens (sub A ⊓ L ⊔ sub B) (sub B) := by rw [gens_sup, ← gens_inf, ← gens_inf _ (sub B)]; congr 1; order
  grw [e, gens_le_fibreRank, fibreRank_sup_sub _ _, span_le_iff.2 inf_le_left]

theorem gens_above {s t A B A' B'} (a : A ≤ above v D s) (b : B ≤ above v D t) : gens (A ⊓ B) (A' ⊓ B') ≤ gens A A' + gens B B' := by
  obtain ⟨c, a, b⟩ := ((a.trans_within (above_bounded ..)).eventually.and (b.trans_within (above_bounded ..)).eventually).exists
  simpa only [← Hom.map_inf, gens_twist] using gens_inf_inf a b (twist c A') (twist c B')

theorem isPeak {I w B η Θ} {U U' : Set Y.Pt} (P : Peak .univ {v} w I B η) (p : 0 < θ) (q : 0 < η) (big : 2 * θ ≤ Θ) (a : ∀ ⦃y⦄, y ∈ U → 1 - η ≤ rk (lead (1 / 2 * Θ) (I y)))
    (b : ∀ ⦃y⦄, y ∈ U' → rk (lead Θ (I y)) ≤ η) : IsPeak v U U' θ (3 * θ * η) (std n w) (twist (-(1 / 2 * Θ)) (B (above v _ 0)) ⊓ above v _ 0) := by
  replace P := P.cut (-(1 / 2 * Θ))
  refine ⟨inf_le_right, fun {E g} f d i t o => ?_⟩
  have L := i.mono fun y i => len_act_mem (P.le_ball y) i o
  simp only [lead_inf_ball _ le_rfl, lead_inf_ball _ p.le, lead_twist, sub_neg_eq_add, zero_add] at L
  have := mul_le_mul_of_nonneg_right o.2 q.le
  have z := mul_pos p q
  refine Set.Icc_subset_Icc (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) (P.length rfl f d i o.1)
  · refine le_trans (by simp; linarith) (sub_le_sub_right (v.mean.mono_ae (f := fun y => U.indicator (fun y => lenIn 0 t (g y)) y - θ * η) (L.mono fun y h => ?_)) _)
    by_cases m : y ∈ U
    · rw [Set.indicator_of_mem m]; nlinarith [h.1, a m]
    exact le_trans (by simp [m, z.le]) (len_nonneg ..)
  refine le_trans (add_le_add_left (v.mean.mono_ae (g := fun y => U'ᶜ.indicator (fun y => lenIn 0 t (g y)) y + θ * η) (L.mono fun y h => ?_)) _) (by simp; linarith)
  by_cases m : y ∈ U'ᶜ
  · rw [Set.indicator_of_mem m]; linarith [h.2.trans (min_le_left ..)]
  rw [Set.indicator_of_notMem m, zero_add]
  exact h.2.trans (min_le_of_right_le (mul_le_mul_of_nonneg_left ((monotone_rk_lead _ (by linarith)).trans (b (not_not.1 m))) p.le))

theorem isPeak_of_near {U U' δ} {B X} (h : IsPeak v U U' θ ε D B) (l : X ≤ above v D 0) (z : 0 ≤ δ) (near : gens B X + gens X B ≤ δ * rk (Y.frame D)) :
    IsPeak v U U' θ (ε + θ * δ) D X := ⟨l, fun {E a} f d i t m => by
  have key {B X} (k : B ≤ above v D 0) (l : X ≤ above v D 0) (g : gens B X ≤ δ * rk (Y.frame D)) : len B (productValuationModule v D E a t) ≤ θ * (δ * rk (Y.frame D)) + len X (productValuationModule v D E a t) := by
    have lo := above_le_vanishingModule v (D := D) (t := t) f i
    have w := (above_within v D 0 t).trans_le lo
    grw [len_triangle B (X ⊔ productValuationModule v D E a t) _ (w.mono k le_sup_right) (.sup (l.trans_within w) .rfl), len_sup,
      len_le_mul_gens m.1 (by grw [k, ← le_sup_right, ← lo]; simp), gens_anti B le_sup_left]
    exacts [add_le_add_left (mul_le_mul m.2 g (gens_nonneg ..) (m.1.trans m.2)) _, m.1]
  have big := Cover.Points.rk_frame_le (Y := Y) (D := D) (E := D + E) zero_le_one (by simpa)
  rw [one_pow, one_mul] at big
  obtain ⟨a, b⟩ := h.2 f d i t m
  exact ⟨by linarith [key h.1 l (by linarith [gens_nonneg X B])], by nlinarith [key l h.1 (by linarith [gens_nonneg B X]), mul_nonneg (m.1.trans m.2) z]⟩⟩

variable {x : V.Var} {π : Cover.Mapped 𝒯 x} {F : Framed Y V π.pt} (pure : Untrapped F (exprs V π.pt)) (off : Disjoint Y.sites T) (cT : T.Countable)
  {k : SubField K} {φ : Y.Pt → SitedFieldEmbedding Ω K} {j : SitedFieldEmbedding Ω K} (hφ : ∀ X : Ω.Sub Unit, x.field (j X) ∧ ∀ y, π.emb y (j X) = φ y X)

variable (v) in
def NearPeak (I : Y.Pt → K.Mod Unit) (w : Fin 2 → ℝ) (ε : ℝ) (X : K.Mod (Fin (Y.dim (std n w)))) : Prop :=
  X ≤ above v _ 0 ∧ ∃ B, Peak .univ {v} w I B ε ∧ gens (B (above v _ 0)) X + gens X (B (above v _ 0)) ≤ 6 * ε * rk (Y.frame (std n w))

theorem NearPeak.join {I J w X Z} : NearPeak v I w (ε / 2) X → NearPeak v J w (ε / 2) Z →
    NearPeak v (fun y => I y ⊔ J y) w ε (X ⊔ Z) ∧ NearPeak v (fun y => I y ⊓ J y) w ε (X ⊓ Z) := by
  rintro ⟨l, A, a, u⟩ ⟨k, B, b, v⟩
  rw [← add_halves ε]
  exact ⟨⟨sup_le l k, _, a.sup b, (add_le_add (gens_sup_sup ..) (gens_sup_sup ..)).trans (by linarith)⟩,
    inf_le_left.trans l, _, a.inf b, (add_le_add (gens_above (a.le_above _) (b.le_above _)) (gens_above l k)).trans (by linarith)⟩

include pure off cT hφ

set_option maxHeartbeats 500000 in
theorem exists_peak {I} (r₀ : 0 ≤ r) (i : IsIdeal k S I) (d : Disjoint (Y.sites ∪ T) S) : ∀ ε > 0, ∀ᶠ w in atTop, ∃ X X', Slides T F X X' ∧
    NearPeak (ray 𝒯 r) (I <| φ ·) w ε X ∧ NearPeak (ray 𝒯 r) (I <| φ ·) _ ε X' := by
  induction i with intro ε p
  | @term c X int o oX =>
    obtain ⟨_, N, ψ, R, fit, sites, oR, near⟩ := π.exists_expr (hφ X).1 (Y.countable.union cT) (On.compl (j.on oX) d) (half_pos p)
    have rd := (Reads.const (On.mono oR (by simp))).relImage (.pi fun k => (F.algebraic (fit k).mem).reads ((sites k).mono_left (by simp)) (ψ k))
    replace rd : Reads Y _ (value Y fun y => R.relImage (Frame.block N ψ (π.pt y))) := Classical.epsilon_spec ⟨_, rd⟩
    have ap := π.approx (hφ X).1
    simp only [(hφ X).2] at near ap
    obtain ⟨b, a, f, span⟩ : ∃ b a, IsForm Y.toFrames (std n b) a ∧ (Y.gauss.mean fun y => dist (Bop.val (a y)).range (φ y X)) ≤ ε / 2 := by
      obtain ⟨b, -, a, f, span⟩ := Atom.exists_spanning ap (π.ae_le rfl) (half_pos p)
      obtain ⟨U, u, oa⟩ := Y.exists_on f.1
      obtain ⟨W, l, c, o⟩ := On.exists_countable oX
      obtain ⟨g, fix, k⟩ := exists_perm_disjoint c u Y.countable (by grind)
      refine ⟨b • 1, g • a, ⟨by simpa [Tame.wt] using Y.perm_mem g f.1, fun y => ((oa y).perm g).mono k.subset_compl_left⟩, (Weight.congr _ fun y => ?_).trans_le span⟩
      rw [← (perm g).dist_eq (Bop.val (a y)).range (φ y X), On.fixed ((φ y).on o) fix]; simp
    have deep : ((ray 𝒯 r).mean fun y => dist (Bop.val (a y)).range (φ y X)) ≤ ε := by
      have e {A : _ → K.Sub Unit} (h : HodgeMetricFramesVote.Approx Y π.good A) := h.mean_rk_eq (ray 𝒯 r) Y.gauss (π.vertex_mem ..) (π.ae_le rfl)
      refine le_trans (le_of_eq ?_) (span.trans (half_le_self p.le))
      simp only [dist_eq_excess_add_excess, exc, Weight.map_add, Weight.map_sub, e ap, e (.val f.1), e (ap.sup (.val f.1)), e (.sup (.val f.1) ap)]
    have key : ∀ᶠ w in atTop, ∀ Z ∈ Set.Icc (Cover.Lengths.sections Y _ fun y => R.relImage (Frame.block N ψ (π.pt y))) (Slides.loose Y _ fun y => R.relImage (Frame.block N ψ (π.pt y))),
        NearPeak (ray 𝒯 r) (fun y => (Bop.val c).act (lat (φ y X))) w ε ((diag _ (Bop.val c)).act (sub Z ⊓ above (ray 𝒯 r) _ 0)) := by
      obtain ⟨δ, q, u, one⟩ := ((((by fun_prop : Continuous fun δ : ℝ => (1 - δ) ^ (2 * (n - 1))).tendsto 0).eventually_const_le (u := 1 - ε) (by simpa)).and
        (eventually_le_nhds one_pos)).exists_gt
      filter_upwards [eventually_sections (F := F) fit (fun k => (sites k).mono_left (by simp)) (On.mono oR (by simp)) p, eventually_ge_atTop 0,
        eventually_ge_atTop (δ⁻¹ • b)] with w most z wide Z m
      have acts : Y.Acts (std n ((1 - δ) • w)) (std n w) a := .of_mem (Y.forms_mono (std_le ((inv_smul_le_iff_of_pos q).1 wide)) f.1) f.2 (by simp [sub_smul])
      have rank : (1 - ε) * rk (Y.frame (std n w)) ≤ rk (Y.frame (std n ((1 - δ) • w))) := (mul_le_mul_of_nonneg_right u (rk_nonneg _)).trans_eq <| by
        rw [Y.rk_frame, Y.rk_frame, map_smul, Filling.Divisor.volume_smul (sub_nonneg.2 one), mul_left_comm]
      have oc := o.mono (d.mono_left Set.subset_union_left).subset_compl_left
      refine ⟨(act_mono _ inf_le_right).trans (diag_act_le oc (by have := (ray 𝒯 r).lies_lattice (std n w); unfold above; sites) int.1), _,
        .act (.base trivial acts (fun k => mul_le_of_le_one_left (z k) (sub_le_self _ q.le)) rank (by simpa)) trivial oc int.1, ?_⟩
      refine le_trans ?_ (dist_range rd acts m.2 ((Y.gauss.mean.mono (g := fun y => dist (Bop.val (a y)).range (φ y X) + ε / 2) fun y =>
        (dist_triangle ..).trans (add_le_add_right (near y) _)).trans (by simp; linarith)) rank ((excess_mono₃ le_rfl (Lin.Map.image_mono _ m.1)).trans most))
      beta_reduce
      rw [Y.act_const _ oc, act_comp, Y.act_self (inf_le_right.trans (Cover.Points.above_le _))]
      refine add_le_add ?_ ?_ <;> exact (gens_le_of_len fun t _ => by rw [← act_twist, ← act_sup]; exact len_act_le ..).trans (gens_sub_inf (above_bounded ..))
    filter_upwards [key, (tendsto_atTop_add_const_right (f := fun x => x) _ 1 tendsto_id).eventually key, eventually_ge_atTop 1] with w A B one
    obtain ⟨t, u, v⟩ := ((above_bounded (ray 𝒯 r) (std n w) 0).eventually.and (above_bounded (ray 𝒯 r) (std n (w + 1)) 0).eventually).exists
    have l (D A) : Cover.Lengths.sections Y D A ≤ Slides.loose Y D A := inf_le_inf_left _ (iInf_le _ D)
    have s := ((Slides.sections (w := w) pure off (mem_exprs fit R) rd fun _ => Class.relImage _ oR (Class.pi _ fun k => On.compl (Frame.on_K ..) (sites k))).twist (-t)).inf
      (.above pure off 𝒯 (fun k => by simpa using one_pos.trans_le (one k)) r₀ 0)
    simp only [lat, Hom.map_inf, twist_sub, inf_assoc, inf_eq_right.2 (twist_le_iff.1 u), inf_eq_right.2 (twist_le_iff.1 v)] at s
    exact ⟨_, _, by simpa only [Hom.map_inf, inf_assoc] using s.act (o.mono d.subset_compl_left) int.1, A _ ⟨le_rfl, l ..⟩, B _ ⟨l .., le_rfl⟩⟩
  | sup _ _ i j => filter_upwards [i _ (half_pos p), j _ (half_pos p)] with w ⟨_, _, s, a, b⟩ ⟨_, _, t, c, d⟩ using ⟨_, _, s.sup t, (a.join c).1, (b.join d).1⟩
  | inf _ _ i j => filter_upwards [i _ (half_pos p), j _ (half_pos p)] with w ⟨_, _, s, a, b⟩ ⟨_, _, t, c, d⟩ using ⟨_, _, s.inf t, (a.join c).2, (b.join d).2⟩

theorem exists_peaks (l m) (h : Cover.Points.Separates k (1 / 2) l m) : ∃ U ∈ l, ∃ U' ∈ m, ∀ r ≥ 0, ∀ θ > 0, ∀ ε > 0, ∀ᶠ w in atTop, ∃ X X', Slides T F X X' ∧
    IsPeak (ray 𝒯 r) (φ ⁻¹' U) (φ ⁻¹' U') θ ε (std n w) X ∧ IsPeak (ray 𝒯 r) (φ ⁻¹' U) (φ ⁻¹' U') θ ε _ X' := by
  obtain ⟨U, u, U', u', h⟩ := h
  refine ⟨U, u, U', u', fun r z θ p ε _ => ?_⟩
  obtain ⟨η, q, rfl⟩ : ∃ η > 0, 3 * θ * η + θ * (6 * η) = ε := ⟨ε / (9 * θ), by positivity, by field_simp; ring⟩
  obtain ⟨Θ, ⟨f, l, a, b⟩, big⟩ := ((h η q).and (eventually_ge_atTop (2 * θ))).exists
  obtain ⟨S, I, -, d, i, rfl⟩ := l _ (Y.countable.union cT)
  have key {w X} : NearPeak (ray 𝒯 r) (I <| φ ·) w η X → IsPeak _ (φ ⁻¹' U) (φ ⁻¹' U') θ _ _ (twist (-(1 / 2 * Θ)) X ⊓ above (ray 𝒯 r) _ 0) := fun ⟨l, _, P, near⟩ =>
    isPeak_of_near (δ := 6 * η) (isPeak P p q big (fun _ => a _) fun _ => b _) inf_le_right (by positivity) ((add_le_add (gens_above (((twist (-(1 / 2 * Θ))).mono (P.le_above _)).trans_eq (twist_above _)) le_rfl)
      (gens_above (((twist _).mono l).trans_eq (twist_above _)) le_rfl)).trans (by simpa [gens_of_le]))
  filter_upwards [exists_peak pure off cT hφ z i d η q, eventually_ge_atTop 1] with w ⟨_, _, s, a, b⟩ one
  exact ⟨_, _, (s.twist _).inf (.above pure off 𝒯 (fun k => by simpa using one_pos.trans_le (one k)) z 0), key a, key b⟩

end SteinbergForms.Canonical.Labels
