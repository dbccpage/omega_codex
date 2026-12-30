import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.FibreAnnihilation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.KernelTransfer

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations hiding deg
open GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling Filter Topology Lin.Sub
open HodgeMetricFramesVote (ev Approx)
open SteinbergRankThree (Bop)
open Filling.Divisor (deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ P J ι : Type} [Fintype J] [Fintype ι] {ε : ℝ}

theorem _root_.SteinbergForms.HodgeMetricFramesVote.Approx.isOld {𝓕} {A : Y.Pt → K.Sub ι} (h : Approx Y 𝓕 A) {w : Y.Vertex} (m : w.mean ∈ 𝓕) : w.mean.IsMeanExchangeable A := .of_near fun ε e => by
  obtain ⟨B, ⟨Φ, eq⟩, l⟩ := h ‹_› _ (half_pos e)
  have f := w.base_graph_of_matrix_mem_ring fun m i => (Φ.f_mem m i).1; have g := w.base_graph_of_matrix_mem_ring fun m i => (Φ.h_mem m i).1
  simp only [HodgeMetricFramesVote.toMap_eq] at f g
  refine ⟨B, ?_, (l _ m).trans_lt (half_lt_self e)⟩
  rw [← funext eq]; unfold HodgeMetricFramesVote.Formula.sub
  simp only [ Lin.Map.preimage, relPreimage, Lin.Map.range, Lin.Map.image]; infer_instance

variable (ι) in
def row (a : J → P → Bop K) (y : P) : K.Map (J × ι) ι := .cotuple fun j => diag ι (Bop.val (a j y))

theorem row_apply (a : J → P → Bop K) (y x) : row ι a y x = ∑ j, diag ι (Bop.val (a j y)) fun i => x (j, i) := by ext; simp [row]

theorem total_eq (a : J → P → Bop K) (B : J → K.Mod ι) (y) : total a B y = (row ι a y).act (.pi B) := by
  rw [row, Lin.Map.cotuple, act_comp, act_pi, act_ofMat, map_sumFst_pi]; unfold total; congr!

theorem hasFewGenerators_preimage_row {w : Y.Vertex} {R : K.Sub ι} {Z : Y.Pt → K.Sub ι} [w.mean.IsMeanExchangeable Z] {U c} {f a : J → Y.Pt → Bop K} {ν γ δ : ℝ} (oR : On Y.sites R) (oZ : ∀ y, On Y.sites (Z y))
    (le : ∀ y, Z y ≤ R) (corank : ∀ y, exc R (Z y) = ν) (ν₀ : 0 ≤ ν) (u : U.Countable) (dj : Disjoint Y.sites U) (mc : c ∈ Y.ring) (mf : ∀ j, f j ∈ Y.ring)
    (oc : ∀ y, (c y).On U) (of : ∀ j y, (f j y).On U) (oa : ∀ j y, (a j y).On U) (rank : 1 - γ ≤ w.rank c) (near : ∀ j, w.rank (a j * c - f j) ≤ γ)
    (small : 2 * (Fintype.card J * γ) * ν < δ) : HasFewGenerators w.mean (R.right J) (fun y => (row ι a y).preimage (Z y)) ν δ := fun B b => by
  classical
  let r (f : J → Y.Pt → Bop K) := ev (.of fun (_ : Unit) => f)
  let N (y) := (diag J (Bop.val (c y))).image (r f y).ker
  have on {f} (o : ∀ j y, (f j y : Bop K).On U) (y) : On U (r f y).ker := Class.HasMap.preimage (HodgeMetricFramesVote.on_ev.2 fun _ j => o j y) (Class.bot _)
  have oN (y) : On U (N y) := Class.HasMap.image (Reduction.ValuationRanks.Valuations.hasMap_diag (oc y)) (on of y)
  have : w.mean.IsMeanExchangeable N := by
    have p := w.base_graph_of_matrix_mem_ring (a := .of fun (_ : Unit) => f) fun _ => mf
    have q : w.mean.IsMeanExchangeable fun y => (diag J (Bop.val (c y))).graph := by
      convert w.base_graph_of_matrix_mem_ring (a := .diagonal fun _ : J => c) (by simp [Matrix.diagonal_apply, ite_mem, mc]) using 3
      ext; simp [Bop.toMap_apply, diag_apply, Matrix.diagonal_apply, apply_ite Bop.val, DFunLike.ite_apply, ite_apply]
    simp only [HodgeMetricFramesVote.toMap_eq] at p
    simp only [N, r, Lin.Map.ker, Lin.Map.preimage, relPreimage, Lin.Map.image]; infer_instance
  have layer (y) {X X' : K.Sub J} (o : On U X) (o' : On U X') : exc ((Z y).right J ⊔ X.tens R) ((Z y).right J ⊔ X'.tens R) = exc X X' * ν := by
    rw [exc_right_sup_tens (On.indep o oR dj.symm) (On.indep o (oZ y) dj.symm) (On.indep o' oR dj.symm) (On.indep o' (oZ y) dj.symm) (le y), ← excess_of_ge₂ (le y), corank]
  refine exists_le_rk_span_le_and_gens_le (fun y => (Z y).right J ⊔ (N y).tens R) (Y.countable.union u) (fun y => by sites [oZ y, oN y]) b ν₀ <|
    (w.mean.mono (g := fun y => (Fintype.card J * (1 - (c y).rank) + ∑ j, ((a j * c - f j) y).rank) * ν) fun y => ?_).trans_lt (small.trans_le' ?_)
  · rw [add_mul]
    refine add_le_add (max_le ?_ (by have := sub_nonneg.2 (c y).rank_le_one; positivity)) ?_
    · have l : exc ⊤ (N y) ≤ Fintype.card J * (1 - (c y).rank) + 1 := by
        grw [excess_triangle₄ _ (diag J (Bop.val (c y))).range, Lin.Map.excess_image_le₄, ← Lin.Map.rk_image, rk_le_one ((r f y).image ⊤)]
        refine add_le_add ((excess_mono₃ le_rfl (show (Bop.val (c y)).range.pow J ≤ _ from fun x m => ?_)).trans (by simp [excess_of_ge₂, Bop.rank, mul_sub])) le_rfl
        choose z _ e using fun j => Lin.Map.mem_image.1 (mem_pow.1 m j)
        exact Lin.Map.mem_image.2 ⟨(z · ()), trivial, by rw [diag_apply]; exact funext fun j => congrFun (e j) ()⟩
      grw [excess_mono₃ (show R.right J ≤ (Z y).right J ⊔ (⊤ : K.Sub J).tens R from le_sup_of_le_right (by simp [tens])) le_rfl, layer y (Class.top _) (oN y), l]; linarith
    · refine (excess_mono₃ le_rfl (sup_le (fun x m => ?_) fun x m => ?_)).trans ((layer y (oN y) (on oa y)).trans_le (mul_le_mul_of_nonneg_right ?_ ν₀))
      · rw [Lin.Map.mem_preimage, row_apply]; exact sum_mem fun j _ => diag_mem (On.indep (oZ y) (oa j y) dj) (mem_right.1 m j)
      · rw [Lin.Map.mem_preimage]; convert zero_mem (Z y); ext i
        simpa [row, r, diag_apply, funext_iff] using mem_left.1 m.1 i
      · rw [← Lin.Map.rk_image]
        calc _ ≤ exc (∑ j, (Bop.val ((a j * c - f j) y)).comp (.ofMat (.pull fun _ => j))).range ⊥ := by
              rw [excess_bot₂, ← Lin.Map.image_comp]
              refine rk_mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩))
              simpa [r, diag_apply, funext_iff, Unique.forall_iff] using m
          _ ≤ _ := (excess_sum_le ..).trans (Finset.sum_le_sum fun j _ => by rw [excess_bot₂, Lin.Map.image_comp]; exact rk_mono (Lin.Map.image_mono _ le_top))
  · have := Finset.sum_le_card_nsmul .univ _ γ fun j _ => near j
    simp only [Weight.mul_const, Weight.map_add, Weight.const_mul, Weight.map_sub, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq]
    gcongr; simp only [Frames.List.rank, Finset.card_univ, nsmul_eq_mul] at rank this; nlinarith [(Fintype.card J).cast_nonneg (α := ℝ)]

variable [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v)

variable (T) in
theorem exists_onList_le (b r b' r') (e : 0 < ε) : ∃ C > 0, ∀ {B : ℝ} {D : Filling.Divisor n}, 0 < B → (∀ k, deg D k ∈ Set.Icc 0 B) → ∀ a ∈ Y.forms D, ∀ p q,
    onList (T.vertex b' r') a p q (C * B) ≤ onList (T.vertex b r) a p q 0 + ε * (T.vertex b r).rank a := by
  have far (b r b' r') : ∃ C ≥ 0, ∀ {B : ℝ} {D : Filling.Divisor n}, (∀ k, deg D k ∈ Set.Icc 0 B) → (T.vertex b r).lattice D ≤ twist (-(B * C)) ((T.vertex b' r').lattice D) := by
    refine ⟨∑ k, |⨆ i, r k i - (T.vertex b' r').height (.single (b • .coord k i) 1)|, by positivity, fun {B D} l =>
      (T.lattice_le_twist b r b' r' D).trans (twist_le_twist (neg_le_neg ?_) le_rfl)⟩
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (le_abs_self _) (l k).1).trans (by grw [(l k).2])
  obtain ⟨C, C₀, h⟩ := far b r b' r'
  obtain ⟨C', C₀', h'⟩ := far b' r' b r
  obtain ⟨θ, θ₀, small⟩ := ((Continuous.tendsto' (f := fun θ : ℝ => (1 + θ) ^ (2 * (n - 1))) (by fun_prop) 0 1 (by simp)).eventually_le_const
    (lt_add_of_pos_right 1 e)).exists_gt
  refine ⟨(1 + θ⁻¹) * (C + C') + 1, by positivity, fun {B D} B₀ l a m p q => ?_⟩
  obtain ⟨E, d⟩ : ∃ E : Filling.Divisor n, deg E = fun _ => θ⁻¹ * B := ⟨_, Filling.Divisor.deg_std _⟩
  have ample : E.Ample := fun _ => by rw [d]; positivity
  have k (k) : deg (D + E) k ∈ Set.Icc 0 ((1 + θ⁻¹) * B) := ⟨(ample.add_left (l · |>.1) k).le, by simpa [d, add_mul] using (l k).2⟩
  have lo : volume E ≤ volume (D + E) := Filling.Divisor.volume_le fun k => by simpa using (l k).1
  have hi : volume (D + E) ≤ (1 + ε) * volume E := by
    have := E.volume_nonneg
    grw [← small, ← Filling.Divisor.volume_smul (by positivity)]
    exact Filling.Divisor.volume_le fun i => (k i).2.trans_eq (by simp [d]; field_simp; ring)
  refine le_of_mul_le_mul_left ((onList_le _ _ m p q (h' k) (h k) (by linarith)).trans ?_) (ample.volume_pos.trans_le lo)
  linarith [mul_le_mul_of_nonneg_right (show volume (D + E) - volume E ≤ ε * volume (D + E) by nlinarith) ((T.vertex b r).rank_nonneg a)]

theorem transfer (F : Framed Y V φ.pt) (all : v.frames = V.frames) (b r) (e : 0 < ε) : ∃ C > 0, ∀ {t : ℝ} {D : Filling.Divisor n}, D.Ample → (∀ k, deg D k ≤ t) →
    ∀ (J : Type) [Fintype J], ∃ γ > 0, ∀ᶠ ψ in G.thin, ∀ {a a' : J → Y.Pt → Bop K} {B₁ B₂}, Narrow (T.vertex b r) Y.gauss γ a a' →
      (∀ j, B₁ j ≲ lat (Y.frame D)) → (∀ j, B₂ j ≲ lat (Y.frame D)) →
        (Y.gauss.mean fun y => gens (twist (C * t) (total a' B₁ y)) (total a' B₂ y ⊔ sub (F.Z D (φ.pt y) ψ))) ≤
          ((T.vertex b r).mean fun y => gens (total a B₁ y) (total a B₂ y ⊔ sub (F.Z D (φ.pt y) ψ))) + ε * (F.degree * ψ.area) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, ε = 27 * θ := ⟨ε / 27, by ring⟩
  have θ₀ : 0 < θ := by linarith
  obtain ⟨C, C₀, list⟩ := exists_onList_le T b r 1 0 θ₀
  obtain ⟨L, L₀, main⟩ := kills φ F all θ₀
  refine ⟨C * L, by positivity, fun {t D} ample le J _ => ?_⟩
  obtain ⟨γ', γ₀', main⟩ := main ample le (Option J)
  obtain ⟨γ, γ₀, less, small⟩ := ((eventually_le_nhds γ₀').and ((Continuous.tendsto' (f := fun γ : ℝ => 2 * (Fintype.card (Option J) * γ)) (by fun_prop) 0 0
    (by simp)).eventually_lt_const (by positivity : 0 < 4 * θ))).exists_gt
  refine ⟨γ, γ₀, ?_⟩
  filter_upwards [F.thin_fits ample, Cell.thin_ne_zero, (Cell.tendsto_area_thin.const_mul F.degree).eventually_le_const (u := 3⁻¹) (by simp)]
    with ψ fits ne thin a a' B₁ B₂ N u₁ u₂
  have ν₀ := mul_pos F.degree_pos (Cell.area_pos.2 ne)
  let x (c : Y.Pt → Bop K) (f : J → Y.Pt → Bop K) (j : Option J) := j.elim c f
  have on {c f} (h : ∀ y, (c y : Bop K).On N.sites) (k : ∀ j y, (f j y : Bop K).On N.sites) : ∀ j y, (x c f j y).On N.sites := Option.forall.2 ⟨h, k⟩
  have one {a} := @on 1 a fun _ => Class.HasMap.one
  have mem : ∀ j, x N.c N.f j ∈ Y.forms (γ • .std n 1) := Option.forall.2 ⟨N.c_mem, N.f_mem⟩
  have near {w : Y.Vertex} {a : J → _} (h : ∀ j, w.rank (a j * N.c - N.f j) ≤ γ) : ∀ j, w.rank (x 1 a j * N.c - x N.c N.f j) ≤ γ :=
    Option.forall.2 ⟨by simpa [x, Frames.List.rank] using γ₀.le, h⟩
  have few {w : Y.Vertex} {a} (good : w.mean ∈ φ.good) (o h) :=
    have := (F.approx (fun _ => φ.isMean) (fun _ m => φ.chow.near ψ (all ▸ m)) ample).isOld good
    hasFewGenerators_preimage_row (w := w) (a := x 1 a) (Z := fun y => F.Z D (φ.pt y) ψ) (Y.on_frame D) (fun _ => F.on ..) (fun _ => F.le ..) (fun _ => F.excess_frame_Z_eq_degree_mul_area fits _) ν₀.le N.countable N.disjoint
      ⟨_, N.c_mem⟩ (⟨_, mem ·⟩) N.on_c (on N.on_c N.on_f) (one o) (N.rank.trans_eq (Y.gauss.rank_eq w N.c_mem)) (near h) (mul_lt_mul_of_pos_right small ν₀)
  have same (a y t Z) : gens (twist t (total a B₁ y)) (total a B₂ y ⊔ sub Z) =
      gens (twist t (.pi fun j : Option J => j.elim ⊥ B₁)) (.pi (fun j : Option J => j.elim ⊥ B₂) ⊔ sub ((row _ (x 1 a) y).preimage Z)) := by
    have e (B : J → K.Mod (Fin (Y.dim D))) : total a B y = total (x 1 a) (Option.elim · ⊥ B) y := eq_of_forall_ge_iff (by simp [total, Option.forall, x])
    rw [e, e, total_eq, total_eq, ← act_twist, gens_act_eq, preact_sup_act, preact_sub]
  have bdd {B : J → _} (h : ∀ j, B j ≲ lat (Y.frame D)) : Lin.Sub.pi (fun j : Option J => j.elim ⊥ B) ≲ lat ((Y.frame D).right _) := by
    rw [lat_right]; exact .pi (Option.forall.2 ⟨bot_within _, h⟩)
  have zero (a y Z) := same a y 0 Z
  rw [twist_zero (Lin.Sub.pi _)] at zero; simp only [twist_zero] at zero
  simp only [same, zero]
  refine ((few (φ.vertex_mem b r) N.on_a N.near).transfer (few φ.chow.le N.on_a' N.near') (bdd u₁) (bdd u₂) (by linarith) θ₀.le (fun y => ?_) fun β l => ?_).trans (by linarith)
  · classical
    rw [FilledFibreForms.excess_preimage₄, ← F.excess_frame_Z_eq_degree_mul_area fits (φ.pt y)]
    exact excess_mono₃ (fun z m => Lin.Map.mem_image.2 ⟨fun p => p.1.elim (z p.2) 0, mem_right.2 (Option.forall.2 ⟨m, fun _ => zero_mem _⟩), by simp [row_apply, x]⟩) le_rfl
  have mono := Y.forms_mono (smul_le_smul_of_nonneg_right less (Filling.Divisor.std_nonneg (n := n) zero_le_one))
  obtain ⟨E, degree, p, mp, rank, kill⟩ := main (b := fun j => (Lin.Map.ofMat (.pull (j, ·))).comp β) fits ne N.countable N.disjoint (mono N.c_mem) (mono <| mem ·) N.on_c
    (on N.on_c N.on_f) (by linarith [N.rank]) fun j => Lin.Map.image_le_iff.2 fun z _ => Lin.Map.mem_preimage.2 (by
      convert mem_right.1 (l (Lin.Map.mem_image.2 ⟨z, trivial, rfl⟩)) j; simp)
  replace kill {w : Y.Vertex} {a} (good o h) := kill w good (x 1 a) (one o) fun j => (near h j).trans less
  have eq (a : Option J → Y.Pt → _) (y) : ∑ j, (diag _ (Bop.val (a j y))).comp ((Lin.Map.ofMat (.pull (j, ·))).comp β) = (row _ a y).comp β := by
    ext; simp [row, Function.comp_def]
  simp only [eq, Lin.Map.image_comp] at kill
  simp only [FilledFibreForms.excess_preimage₄]
  refine ⟨p, by rw [← Y.gauss.rank_eq _ mp]; nlinarith [mul_pos θ₀ ν₀], kill (φ.vertex_mem b r) N.on_a N.near, kill φ.chow.le N.on_a' N.near', fun π q q' => ?_⟩
  rw [mul_assoc, ← T.vertex_zero]
  refine (list (mul_pos L₀ ((ample 0).trans_le (le 0))) degree _ (Y.mul_mem' (Y.const_mem π) mp) q q').trans ?_
  gcongr; exact Weight.le_const _ fun _ => Bop.rank_mul_le_left ..

end SteinbergForms.Cover.Rational
