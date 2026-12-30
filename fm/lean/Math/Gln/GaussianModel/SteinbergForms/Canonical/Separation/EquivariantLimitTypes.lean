import Gln.GaussianModel.SteinbergForms.Canonical.Separation.EquivariantTypeDichotomy
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ToricFrames
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.PositionLaw

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open SteinbergForms.Local (Choice)
open SteinbergForms.Cover.Flags (near near_mem_nhds)
open SteinbergForms.Cover.Points (Pos)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
open scoped BigOperators
open PairedFactors (dep dep_eq)
open FunctionFieldWithConstants (about)
open SteinbergForms.Local (linePt translate_linePt)
open Matrix.SpecialLinearGroup (toGL)

section
variable {E F K : Lin} [Tensor E] [Tensor F] [Complete E] [Complete F] [IsRich E] [Tensor K] [ValuedField K] {Λ P Q α κ : Type} [Finite α] [Finite κ] [TopologicalSpace Q]
  [CompactSpace Q] {c : SitedFieldEmbedding E F} {coord : Λ → F.Sub Unit} {𝒢 : Bool → Gauss K Q P c} {θ : ℝ}

theorem _root_.SteinbergForms.Canonical.Sampled.exists_tendsto (s : Sampled coord 𝒢) (e : (𝒢 false).emb = (𝒢 true).emb) (l : α → Λ) (R : K.Sub (_ ⊕ κ)) (p : 0 < θ) {M Z} (i : M ≤ ball 0) (j : Z ≤ ball 0) (q) :
    ∃ t, ∀ b, Tendsto (fun y => dep θ M (Z ⊔ sub (R.relImage (.pi fun a => (𝒢 b).val y (coord (l a)))))) (about (𝒢 b).mean (𝒢 b).pos q) (𝓝 t) := by
  have loc : IsLocal coord 𝒢 (fun _ => .id K) q fun b y => R.relImage (.pi fun a => (𝒢 b).val y (coord (l a))) := fun _ p =>
    ⟨⟨α, l, R.comap (.prod (.pull fun x => ⟨x.1, x.2⟩) 1), trivial⟩, fun b => .of_forall fun y => (dist_eq_zero.2 <| by
      ext; simp only [Expr.eval, Lin.Sub.mem_relImage]
      exact ⟨fun ⟨v, h⟩ => ⟨fun x => v ⟨x.1, x.2⟩, by simpa [Lin.Sub.Rel] using! h⟩, fun ⟨v, h⟩ => ⟨fun x => v (x.1, x.2), by simpa [Lin.Sub.Rel] using! h⟩⟩).trans_le p.le⟩
  have key (Y) : ∃ t, ∀ b, Tendsto (fun y => mark θ (R.relImage (.pi fun a => (𝒢 b).val y (coord (l a)))) Y) (about (𝒢 b).mean (𝒢 b).pos q) (𝓝 t) := by
    simp only [Tendsto, ← iSup_le_iff]
    refine (eq_or_neBot _).elim (⟨0, ·.trans_le bot_le⟩) fun h => CompleteSpace.complete (Metric.cauchy_iff.2 ⟨h, fun ε z => ?_⟩)
    obtain ⟨N, A, V, v, k⟩ := s.close (j := (𝒢 false).emb) (Bool.rec rfl e) loc (show 0 < ε / 3 by positivity) p
    refine ⟨Metric.closedBall (𝔼 b, mark θ (A b) Y) (ε / 3), mem_iSup.2 fun b => ((k b Y).filter_mono (inf_le_inf_left _ (le_principal_iff.2 (preimage_mem_comap v)))).mono fun y h => ?_,
      fun x a y b => by linarith [dist_triangle_right x y (𝔼 b, mark θ (A b) Y), Metric.mem_closedBall.1 a, Metric.mem_closedBall.1 b]⟩
    simpa [Finset.expect_sub_distrib, Real.dist_eq, abs_sub_comm] using! (Finset.abs_expect_le ..).trans h
  obtain ⟨⟨x, a⟩, y, b⟩ := And.intro (key (M ⊔ Z)) (key Z)
  refine ⟨_, fun k => ((((a k).sub (b k)).const_mul θ).add_const (dep θ M Z)).congr fun y => ?_⟩
  generalize R.relImage _ = A
  have := Labels.dep_swap (θ := θ) i (lat_le_ball A) Z
  rw [dep_eq i, dep_eq (lat_le_ball A), dep_eq (lat_le_ball A), sup_comm (lat A), ← sup_assoc, lat, ← sup_inf_assoc_of_le _ (sup_le (ball_le_ball p.le) j), len_inf_of_le i, sup_assoc] at this
  simp only [mark, ← sub_div, mul_div_cancel₀ _ p.ne', sup_comm _ (ball θ), dep_eq i (Z ⊔ _), lat]; linarith

end

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {sp : CM.Special} {s : NormOneGroup D FullAdeleRing} {B : Change E' Fn 𝔰 sp} {K : Lin} [Tensor K] [ValuedField K] {P : Type}

variable (B) in
def Change.funs (𝒢 : Gauss K Position P B.const) : FunctionFieldWithConstants K P := .span (.range fun l y => 𝒢.val y (B.coord l))
  (fun g _ ⟨l, e⟩ => ⟨(g * l.1, l.2), by simp [← e, Change.coord, perm_mul]⟩) fun _ ⟨l, e⟩ => (exists_on (B.coord l)).imp fun _ h => ⟨h.1, fun y => e ▸ (𝒢.val y).on h.2⟩

variable [SteinbergRankThree.Datum] {c : Local.Choice} {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝒦 : Ultrafilter ℕ} {I G : Type} [Group G] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]
  {𝒰 : Ultrafilter I} {κ : SL(n, ℚ_[ℓ]) ≃ₜ* SL(n, ℚ_[ℓ])}

theorem line_mul {a : SL(n, ℚ_[ℓ])} (h : ∀ i j, a i j ≠ 0 → (i = 0 ↔ j = 0)) (x : Circle K 𝒦) (t) : line c 0 x (t * a) = line c 0 x t := by
  have e (A b) (y) : linePt (n := n) 0 A b y = (linePt 0 A 1 y).translate b.1 := by rw [translate_linePt, one_mul]
  have k (y) : linePt 0 (toGL (t * a)) 1 y = linePt 0 (toGL t) (toGL a) y := by
    have d {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, a i j ≠ 0 → (i = 0 ↔ j = 0)) : (Leaf.Shtuka.diag 0 y).translate a = a • Leaf.Shtuka.diag 0 y := by
      ext i j : 3
      by_cases o : a i j = 0 <;> simp [Leaf.Shtuka.entry_translate, Leaf.Shtuka.entry_smul, Leaf.Shtuka.site_apply, Leaf.Shtuka.diag, o, h i j]
    rw [linePt, linePt, d (a := (toGL a).1) h, d (by simp +contextual [Matrix.one_apply])]; simp [mul_smul]
  have all (y) : linePt 0 (toGL (t * a)) (toGL (t * a))⁻¹ y = linePt 0 (toGL t) (toGL t)⁻¹ y := by
    rw [e, k, translate_linePt, _root_.map_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
  unfold line; simp only [all]

variable [Countable I] (𝓕 : Fixed B K 𝒦 Ω c 0 (unlift c s).2) {𝒴 : Fibres n G Position B.const 𝓕.emb 𝒰} {V : ValuedProd 𝒰 Ω fun i => 𝓕.factor * (𝓕.circle i).M}
  {𝒢 : Gauss V.K Position P B.const} (t : 𝒴.Tends V 𝒢) (big : Tendsto (fun i => (𝓕.circle i).M) 𝒰 atTop) (flat : ∀ A, Flat B.const.range A)
  (special : ∀ g l, Tendsto (fun i => dist (𝓕.emb i (B.cm g l)) (𝓕.val g (unlift c s).2 l i)) 𝒰 (𝓝 0)) (h : ∀ w, 𝓕.Located κ 𝒴 w (place c w))
include t big flat special h

theorem Fixed.imitated_mul {a : SL(n, ℚ_[ℓ])} (levi : ∀ i j, a i j ≠ 0 → (i = 0 ↔ j = 0)) {g U} (sub : ∀ z ∈ U, κ.symm ((unlift c g).2⁻¹ * ((unlift c z).2 * a)) ∈ near n 1) :
    𝒢.Imitated B.coord (.of g) (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g)) (lists C sp s U) := by
  replace big := big.const_mul_atTop 𝓕.factor_pos
  replace h := h (unlift c g); rw [place, lift_unlift] at h
  have : Nonempty I := 𝒰.1.nonempty_of_neBot
  have op : IsOpenMap fun z => (unlift c z).2 := isOpenMap_snd.comp (unlift c).toHomeomorph.isOpenMap
  have lines (N) := (tendsto_ample (.piMap fun _ : Fin N => (unlift c).continuous.snd) (.piMap (fun _ => op) (by simp))).comp
    (show Tendsto (fun γ : Fin N → _ => spot s ∘ γ) (lists C sp s U N) (ample _) from tendsto_comap.mono_left inf_le_left)
  intro _ _
  have remez : (𝓕.toLines g).HasRemezBoundOnLines V 𝒢 (.of g) {t | κ.symm ((unlift c g).2⁻¹ * (t * a)) ∈ near n 1} := by
    intro _ _ _
    refine t.remez (𝓕.toLines g) big fun l z m X x ε e => ?_
    have v (g t) : 𝓕.val g (t * a) = 𝓕.val g t := by unfold val; simp only [line_mul levi]
    have good (t) : 𝓕.Good (t * a) ↔ 𝓕.Good t := by simp only [Good, Same, v, line_mul levi]
    rw [Set.mem_ofPred] at m
    have := Located.bump g h l m ((isOpenMap_mul_right a).image_mem_nhds x) e
    simp only [Set.mem_inter_iff, and_assoc, Set.exists_mem_image, Set.mem_ofPred, v, good] at this ⊢
    exact this
  have value (γ l) : 𝒢.emb (B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g) l) = V.lim (𝓕.val g (unlift c (spot s γ)).2 l) := by
    rw [t.emb, unlift_spot, funext (𝓕.val_special g γ.1 l), ← unlift_of, lift_unlift]
    exact congrArg (fun X : Lin.Sub _ Unit => V.point X) (dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit 𝒰 _ _) (special _ l)))
  have each (N b) : Tendsto (· b) (lists C sp s U N) (points C sp s U ⊓ comap (fun γ => (unlift c (spot s γ)).2) (ample _)) :=
    tendsto_inf.2 ⟨(tendsto_eval_pi _ b).mono_left inf_le_right, tendsto_comap_iff.2 ((tendsto_ample (continuous_apply b) (isOpenMap_eval b)).comp (lines N) :)⟩
  refine (𝓕.toLines g).imitated (line := fun γ => (unlift c (spot s γ)).2) (𝒞 := lists C sp s U) flat big remez value each lines
    (mem_inf_of_left (mem_inf_of_right fun γ => sub (spot s γ))) fun l δ d => ?_
  filter_upwards [mem_inf_of_left (((B.generic s g U).tendsto_rk l).eventually_const_lt (sub_lt_self _ (div_pos d three_pos))), mem_inf_of_right ((𝓕.fine_special g l d).comap _)] with γ rank fine
  exact fine γ.1 (unlift_spot ..).symm <| by
    rw [← 𝒢.emb.rk_eq (B.cm _ _), value] at rank
    exact ((V.tendsto_rk _).eventually_const_lt rank).exists.imp fun _ _ => by linarith

theorem Fixed.exists_both {a} (levi : ∀ i j, (unlift c a).2 i j ≠ 0 → (i = 0 ↔ j = 0)) (g) : ∃ U ∈ 𝓝 g,
    𝒢.Imitated B.coord (.of g) (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g)) (lists C sp s U) ∧
    𝒢.Imitated B.coord (.of (g * a)) (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * (g * a))) (lists C sp s U) := by
  have ev (a : SL(n, ℚ_[ℓ])) : ∀ᶠ z in 𝓝 g, κ.symm (((unlift c g).2 * a)⁻¹ * ((unlift c z).2 * a)) ∈ near n 1 :=
    ((κ.symm.continuous.comp (((unlift c).continuous.snd.mul_const a).const_mul ((unlift c g).2 * a)⁻¹)).tendsto' g 1
      ((congrArg κ.symm (inv_mul_cancel _)).trans (map_one _))).eventually (near_mem_nhds 1)
  obtain ⟨U, u, k⟩ := ((ev 1).and (ev (unlift c a).2)).exists_mem
  refine ⟨U, u, 𝓕.imitated_mul t big flat special h (a := 1) (by simp +contextual [Matrix.one_apply]) fun z m => ?_, 𝓕.imitated_mul t big flat special h levi fun z m => ?_⟩
  · simpa only [mul_one] using (k z m).1
  rw [_root_.map_mul (unlift c), Prod.snd_mul]; exact (k z m).2

variable [IsRich E'] (zero : ∀ A, ZeroEntropy B.const.range A)
include zero

set_option maxHeartbeats 400000 in
theorem Fixed.shifts {a : Pos c.𝔭} (levi : ∀ i j, a.2 i j ≠ 0 → (i = 0 ↔ j = 0)) : (B.funs 𝒢).Shifts 𝒢.mean 𝒢.pos (place c) a := by
  obtain ⟨a, rfl⟩ := (unlift c).surjective a
  obtain ⟨τ, const, far⟩ := B.exists_act a⁻¹
  let r (l : Equiv.Perm Site × 𝔰.Coord) : Equiv.Perm Site × 𝔰.Coord := (l.1, l.2.1, ⟨a.1, Model.mem_units a⟩ * l.2.2.1, l.2.2.2)
  have coord (l) : τ (B.coord l) = B.coord (r l) := by
    rw [Change.coord, τ.map_perm, show τ (B.far _) = B.far (𝔰.act _ _) from congr($far _), Scope.act_coord]; simp [Change.coord, r, Scope.ofNormOne]; rfl
  have cm (g l) : 𝒢.emb (B.cm (g * a) l) = 𝒢.emb (B.cm g (r l)) := by
    have e (g l) : 𝒢.emb (B.cm g l) = V.lim (𝓕.val g (unlift c s).2 l) :=
      (t.emb _).trans (congrArg (fun X : Lin.Sub _ Unit => V.point X) (dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit 𝒰 _ _) (special _ l))))
    rw [e, e]; unfold val; simp [Scope.values, shift, r, mul_assoc]
  obtain ⟨m, e⟩ : ∃ m : Position ≃ₜ Position, ∀ g, m (.of (g * a)) = .of g :=
    ⟨Homeomorph.smul (α := NormOneGroup D FullAdeleRing ⧸ (NormOneGroup.of (B := D) FullAdeleRing).range) a, fun g => congrArg QuotientGroup.mk (by simp)⟩
  have sampled : Sampled B.coord (cond · {𝒢 with pos := m ∘ 𝒢.pos} {𝒢 with val y := (𝒢.val y).after τ, val_const y _ _ X := congr(𝒢.val y ($const X)).trans (𝒢.val_const y X)}) := by
    refine ⟨zero, B.adjoin_eq, fun g l => ⟨(g * l.1, l.2), by simp [Change.coord, perm_mul]⟩, (isOpenQuotientMap_place (c := c)).surjective.forall.2 fun z => ?_⟩
    rw [place]; generalize c.lift z = g
    obtain ⟨U, u, first, second⟩ := 𝓕.exists_both t big flat special h levi g
    refine ⟨_, _, points C sp s U, _, B.generic s (g * a) U, fun N => ⟨lists_neBot sp s g u N, fun b => (tendsto_eval_pi _ b).mono_left inf_le_right⟩, ?_⟩
    rintro (_ | _) α _ l ε p
    · simpa [← mul_assoc, cm, Galois.Point.after, coord] using first (r ∘ l) ε p
    filter_upwards [second l ε p] with N k θ z
    exact (k θ z).mono fun _ ⟨A, b, k⟩ => ⟨m '' A, e g ▸ m.isOpenMap.image_mem_nhds b, by simpa using k⟩
  rintro _ ⟨ι, _, _, ⟨α, _, A, R, rfl⟩, θ, p, M, i, Z, j, rfl⟩
  choose l eq using fun k => (A k).2
  refine ⟨_, ⟨ι, ‹_›, _, ⟨α, ‹_›, fun k => ⟨_, r (l k), rfl⟩, R, rfl⟩, θ, p, M, i, Z, j, rfl⟩, fun z => (sampled.exists_tendsto rfl l R p i j (place c z)).imp fun _ k => ⟨?_, ?_⟩⟩
  · simpa only [← coord] using! k false
  have := k true
  simp only [about, cond, place, ← e (c.lift z), ← comap_comap, m.comap_nhds_eq, m.symm_apply_apply] at this
  simpa only [← eq, about, place, lift_eq, _root_.map_mul, ContinuousMulEquiv.symm_apply_apply] using this

theorem Fixed.homogeneous (law : ∀ φ : C(Position, ℝ), 𝒢.mean (φ <| 𝒢.pos ·) = ∫ q, φ q ∂Position.haar) : (B.funs 𝒢).Homogeneous 𝒢.mean 𝒢.pos Position.haar (place c ∘ Cover.Points.flip) := by
  have key {a : Pos c.𝔭} (levi : ∀ i j, a.2⁻¹ j i ≠ 0 → (i = 0 ↔ j = 0)) : (B.funs 𝒢).Shifts 𝒢.mean 𝒢.pos (place c ∘ Cover.Points.flip) a := by
    simp only [FunctionFieldWithConstants.Shifts, Function.comp, _root_.map_mul]
    exact fun u m => (𝓕.shifts t big flat special h zero (a := Cover.Points.flip a) levi u m).imp fun _ k => ⟨k.1, fun _ => k.2 _⟩
  have q := isOpenQuotientMap_place (c := c)
  refine ⟨law, q.continuous.comp Cover.Points.flip.continuous, q.surjective.comp Cover.Points.flip.surjective, fun γ z => (place_eq c).2 ⟨_, ⟨γ, rfl⟩, (_root_.map_mul Cover.Points.flip (c.𝔭.diag γ) z).symm⟩,
    fun g => key (by simp +contextual [Matrix.one_apply]), fun {i j} d x a b => key fun k l => ?_⟩
  rw [inv_eq_of_mul_eq_one_right (b := Matrix.SpecialLinearGroup.transvection d (-x)) (by simp [← Matrix.SpecialLinearGroup.transvection_add])]
  change Matrix.transvection i j _ l k ≠ 0 → _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; grind

end SteinbergForms.Canonical.Types
