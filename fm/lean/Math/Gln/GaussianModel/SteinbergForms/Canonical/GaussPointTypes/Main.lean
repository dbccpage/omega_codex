import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.FixedPoints
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.GaussPointsToLines
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.RationalPointApproximationSample

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open SteinbergForms.Local (Choice)
open SteinbergForms.Cover.Flags (near near_mem_nhds)
open SteinbergForms.Cover.Points (Pos)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

theorem flat_of_framed {k Fn : Lin} [Tensor k] [Complete k] [Tensor Fn] [Complete Fn] [IsRich Fn] {G : DimGroup} {P : Type} [MulAction G P] {V : Variety Fn G P} (v : V.Var) {a : SitedFieldEmbedding k Fn}
    (c : v.const = a.range) (f : v.field = ⊤) (A) : Flat a.range A := fun _ l => c ▸ v.raw_sys_bot_pow_le_geometric (f.ge (X := A) trivial) l

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} (sp : CM.Special) (s g : NormOneGroup D FullAdeleRing) {Q : Type} [TopologicalSpace Q]

def spot (γ : Gamma D × SL(n, ℂ)) : NormOneGroup D FullAdeleRing := NormOneGroup.of FullAdeleRing γ.1 * (realSplit D ∅ CM.place).sl γ.2 * s

variable (C) in
def points (U : Set (NormOneGroup D FullAdeleRing)) : Filter (Gamma D × SL(n, ℂ)) := comap (fun γ => ((NormOneGroup.of FullAdeleRing γ.1)⁻¹).1) (C.genericAt sp) ⊓ 𝓟 (spot s ⁻¹' U)

variable (C) in
def lists (U : Set (NormOneGroup D FullAdeleRing)) (N : ℕ) : Filter (Fin N → Gamma D × SL(n, ℂ)) := comap (spot s ∘ ·) (ample _) ⊓ .pi fun _ => points C sp s U

variable {sp} in
theorem generic_mul {I : Type} {l : Filter I} {g h : I → NormOneGroup D FullAdeleRing} {a} (t : Tendsto (g · |>.1) l (C.genericAt sp)) (u : Tendsto h l (𝓝 a)) :
    Tendsto (fun i => (g i * h i).1) l (C.genericAt sp) := tendsto_iInf.2 fun T => tendsto_comap_iff.2 <| by
  refine (tendsto_comap_iff.1 (tendsto_iInf.1 ((C.tendsto_genericAt sp (h := a.1) (by simp [CM.det])).comp t) T)).congr_dist
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
  have lab (b) : Tendsto (fun i => shift (h i) (T.label b)) l (𝓝 (shift a (T.label b))) :=
    (((continuous_subtype_val.tendsto _).comp u).mul_const _).prodMk_nhds tendsto_const_nhds
  filter_upwards [((tendsto_pi_nhds.2 fun b => (lab b).prodMk_nhds (tendsto_const_nhds (x := (T.degree b).log))).prodMk_nhds
    (tendsto_const_nhds (x := T.order))).eventually (C.countAt_vary T _ e)] with i k
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_dist, dist_comm]
  refine le_of_tendsto' ((C.tendsto_cmCount sp _ T).dist (C.tendsto_cmCount sp _ T)) fun y => ?_
  simpa only [Theta.Test.countAt, Theta.Test.config, Theta.Test.vary, CM.far, shift, Real.exp_log (T.degree_pos _), Function.comp, Subgroup.coe_mul, mul_assoc]
    using k (sp.idele y.2 * (g i).1) sp.frame y.1

theorem lists_neBot {U} (m : U ∈ 𝓝 g) (N) : (lists C sp s U N).NeBot := by
  have one {z} {V} (v : V ∈ 𝓝 z) : ∃ᶠ γ in comap (fun γ => ((NormOneGroup.of FullAdeleRing γ.1)⁻¹).1) (C.genericAt sp), spot s γ ∈ V := by
    have := comap_neBot_iff_frequently.2 (C.frequently_genericAt sp (realSplit D ∅ CM.place))
    obtain ⟨𝒰, le⟩ := exists_ultrafilter_le (comap (fun a => ((realSplit D ∅ CM.place).sl a).1) (C.genericAt sp))
    obtain ⟨K, compact, h⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := D) FullAdeleRing)
    choose γ h using fun a => h ((realSplit D ∅ CM.place).sl a)
    obtain ⟨x, -, t⟩ := compact.ultrafilter_le_nhds (𝒰.map fun a => NormOneGroup.of FullAdeleRing (γ a) * (realSplit D ∅ CM.place).sl a) (le_principal_iff.2 (mem_map.2 (univ_mem' h)))
    obtain ⟨⟨δ, b⟩, i⟩ := ((realSplit D ∅ CM.place).directFactor.denseRange (NormOneGroup.of FullAdeleRing)).mem_nhds
      ((continuous_mul_const (x * s)).tendsto' (z * (x * s)⁻¹) z (by group) (eventually_mem_nhds_iff.2 v))
    obtain ⟨b', e⟩ : ∃ b', (realSplit D ∅ CM.place).sl b * x = x * (realSplit D ∅ CM.place).sl b' :=
      ⟨_, inv_mul_eq_iff_eq_mul.1 (by rw [← mul_assoc]; exact inv_inv x ▸ (realSplit D ∅ CM.place).directFactor.conj x⁻¹ b)⟩
    have lim : Tendsto (fun a => spot s (δ * γ a, a * b')) 𝒰 (𝓝 (NormOneGroup.of FullAdeleRing δ * (realSplit D ∅ CM.place).sl b * (x * s))) := by
      rw [mul_assoc, ← mul_assoc _ x, e]
      simpa only [spot, map_mul, mul_assoc] using (Tendsto.const_mul (NormOneGroup.of FullAdeleRing δ) t).mul_const ((realSplit D ∅ CM.place).sl b' * s)
    refine Tendsto.frequently (f := fun a => (δ * γ a, a * b')) (tendsto_comap_iff.2 ?_) (lim.eventually i).frequently
    refine ((generic_mul (tendsto_comap.mono_left le) (lim.inv.const_mul ((realSplit D ∅ CM.place).sl b' * s))).congr
      fun a => congrArg Subtype.val ?_)
    simp only [spot, map_mul]; group
  refine inf_neBot_iff_frequently_left.2 ?_
  rintro p ⟨W, w, sub⟩
  obtain ⟨z, i, k⟩ := Dense.inter_nhds_nonempty w (set_pi_mem_nhds (x := fun _ : Fin N => g) Set.finite_univ fun _ _ => eventually_mem_nhds_iff.2 m)
  obtain ⟨V, v, le⟩ := isOpen_pi_iff'.1 isOpen_interior z i
  have ne (b) : (points C sp s U ⊓ 𝓟 (spot s ⁻¹' V b)).NeBot :=
    frequently_iff_neBot.1 (frequently_inf_principal.2 (one (inter_mem (k b trivial) ((v b).1.mem_nhds (v b).2))))
  exact (((eventually_pi fun b => mem_inf_of_right (f := points C sp s U) (mem_principal_self (spot s ⁻¹' V b))).frequently).mono
    fun _ h => sub (interior_subset (s := W) (le fun b _ => h b))).filter_mono (pi_mono fun _ => inf_le_left)

variable {sp} (B : Change E' Fn 𝔰 sp)

theorem Change.generic (U) : TendsGeneric B.const B.coord (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g)) (points C sp s U) :=
  B.tendsGeneric (generic_mul (g := fun γ : Gamma D × SL(n, ℂ) => (NormOneGroup.of FullAdeleRing γ.1)⁻¹) (tendsto_comap.mono_left inf_le_left) tendsto_const_nhds)

def Change.Imitates {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒢 : Gauss K Q P B.const) (q : Q) : Prop :=
  ∀ᶠ U in (𝓝 g).smallSets, 𝒢.Imitated B.coord q (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g)) (lists C sp s U)

variable {B s} in
theorem Change.sampled {ι : Type} [Finite ι] {K : ι → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] {P : ι → Type} {𝒢 : ∀ p, Gauss (K p) Q (P p) B.const}
    (zero : ∀ A, ZeroEntropy B.const.range A) (h : ∀ q, ∃ g, ∀ p, B.Imitates s g (𝒢 p) q) : Sampled B.coord 𝒢 where
  zero := zero
  generates := B.adjoin_eq
  perm g l := ⟨(g * l.1, l.2), by simp [coord, perm_mul]⟩
  imitated q := by
    obtain ⟨g, h⟩ := h q
    obtain ⟨U, u, h⟩ := (eventually_all.2 h).exists_mem_of_smallSets
    exact ⟨_, _, points C sp s U, _, B.generic s g U,
      fun N => ⟨lists_neBot sp s g u N, fun b => (tendsto_eval_pi _ b).mono_left inf_le_right⟩, h⟩

variable [SteinbergRankThree.Datum] (c : Choice)

def unlift : NormOneGroup D FullAdeleRing ≃ₜ* Pos c.𝔭 := c.𝔭.sl.trans Cover.Points.flip

@[simp] theorem lift_unlift (g) : c.lift (unlift c g) = g := c.𝔭.removed.sl.injective (by rw [c.sl_lift]; simp [unlift]; rfl)
theorem unlift_of (γ) : unlift c (NormOneGroup.of FullAdeleRing γ) = c.rat γ := by simp [unlift, Choice.rat]; rfl

theorem unlift_spot (γ) : (unlift c (spot s γ)).2 = (c.rat γ.1).2 * (unlift c s).2 := by
  have : c.𝔭.sl ((realSplit D ∅ CM.place).sl γ.2) = (_, 1) := Prod.ext rfl (((c.𝔭.isAt_split _).apart_real CM.place).slAt_sl γ.2)
  rw [spot, map_mul, map_mul, unlift_of, show unlift c ((realSplit D ∅ CM.place).sl γ.2) = _ from (congrArg _ this).trans (Cover.Points.flip_inl _)]; simp

attribute [irreducible] unlift spot

variable {B s c} {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {𝒦 : Ultrafilter ℕ} {I G P : Type} [Group G] {Ω : I → Lin} [∀ i, Tensor (Ω i)]
  [∀ i, ValuedField (Ω i)] {o : Fin n} {𝒰 : Ultrafilter I} {t : SL(n, ℚ_[ℓ])} {κ : SL(n, ℚ_[ℓ]) ≃ₜ* SL(n, ℚ_[ℓ])}

variable (κ) in
def Fixed.Located (𝓕 : Fixed B K 𝒦 Ω c o t) (𝒴 : Fibres n G Q B.const 𝓕.emb 𝒰) (w : Pos c.𝔭) (q : Q) : Prop := ∀ W ∈ 𝓝 w, ∃ A ∈ 𝓝 q, ∃ u ≥ 0, ∀ C, ∀ᶠ i in 𝒰, ∃ e,
  (𝒴.Y i).gauss.Integral (weight n u) e ∧ (∀ᶠ y in (𝒴.Y i).gauss.mean.ae, 𝒴.pos i y ∈ A → (e y).lattice = ball 0) ∧
    ∀ b ∈ near n 1, ∀ S ∈ ae MeasureTheory.volume, ∀ {α : Type} [Fintype α] (l : α → _), ∀ θ > 0, ∀ ε > 0, ∃ g r, Toward r ∧ (translate (𝒴.T i) g b r).prob {y | ¬SteinbergRankThree.Bop.Deep C (e y) ∧
      ¬∃ z ∈ W, z.2 * κ b ∈ S ∧ distMod θ (𝒴.φ i y (.pi (B.coord <| l ·))) (.pi fun a => 𝓕.val (c.lift z) (z.2 * κ b) (l a) i) ≤ ε} ≤ ε

theorem Fixed.Located.bump [Countable I] {𝓕 : Fixed B K 𝒦 Ω c o t} {𝒴 : Fibres n G Q B.const 𝓕.emb 𝒰} {q} (h : 𝓕.Located κ 𝒴 (unlift c g) q) {α : Type} [Fintype α]
    (l : α → Equiv.Perm Site × 𝔰.Coord) {z X} {ε : ℝ} (m : κ.symm ((unlift c g).2⁻¹ * z) ∈ near n 1) (x : X ∈ 𝓝 z) (e : 0 < ε) :
    𝒴.Bump q fun i θ ψ => ∃ z ∈ X ∩ {t | 𝓕.Good t}, distMod θ (ψ (.pi (B.coord <| l ·))) (.pi fun a => 𝓕.val g z (l a) i) ≤ ε := by
  have a : ∀ᶠ p : Pos c.𝔭 × SL(n, ℚ_[ℓ]) in 𝓝 (unlift c g, 1), p.1.2 * κ (κ.symm ((unlift c g).2⁻¹ * z) * p.2) ∈ X := 
    (Continuous.tendsto' (f := fun p : Pos c.𝔭 × SL(n, ℚ_[ℓ]) => p.1.2 * κ (κ.symm ((unlift c g).2⁻¹ * z) * p.2)) (by fun_prop) (unlift c g, 1) z (by simp)).eventually x
  let f (z : Pos c.𝔭) (a) := perm (l a).1 (B.far (𝔰.act (𝔰.ofNormOne (c.lift z)⁻¹) (𝔰.coord (l a).2)))
  have cf (a) : Continuous (f · a) := (perm _).continuous.comp <| B.far.continuous.comp <| by
    simp only [Scope.act_coord]
    refine (𝔰.continuous_coord _).comp (.prodMk (.mul (.inv (.subtype_mk ?_ _)) continuous_const) (by simpa using continuous_const))
    exact continuous_subtype_val.comp c.continuous_lift.inv
  have b : ∀ᶠ z in 𝓝 (unlift c g), ∑ a, dist (f z a) (f (unlift c g) a) ≤ ε / 2 :=
    ((continuous_finsetSum _ fun a _ => (cf a).dist continuous_const).tendsto' _ 0 (by simp)).eventually_le_const (half_pos e)
  obtain ⟨W, w, N, nhd, a⟩ := mem_nhds_prod_iff.1 a
  obtain ⟨A, mA, u, u0, h⟩ := h _ (inter_mem w b)
  refine ⟨A, mA, u, u0, _, m, _, inter_mem nhd (near_mem_nhds 1), fun C => (h C).mono fun i => .imp fun _ ⟨int, unit, k⟩ => ⟨int, unit, fun b mb θ p η q => ?_⟩⟩
  refine (k _ (mul_mem m mb.2) _ 𝓕.ae_good l θ p _ (lt_min q (half_pos e))).imp fun _ => .imp fun r k => ⟨k.1, (Weight.prob_mono _ ?_).trans (k.2.trans (min_le_left ..))⟩
  refine fun y => .imp_right (mt fun ⟨z, w, good, d⟩ => ⟨_, ⟨a (Set.mk_mem_prod w.1 mb.1), good⟩, (distMod_triangle _ _ _ p).trans
    ((add_le_add (d.trans (min_le_right ..)) ((distMod_pi ..).trans_le ((Finset.sum_le_sum fun a _ => (distMod_le_dist _ _ p).trans_eq ?_).trans w.2))).trans (add_halves _).le)⟩)
  obtain ⟨-, ψ, -, e⟩ := good i
  exact (congrArg₂ dist (e ..) (e ..)).trans (by simp only [f, lift_unlift, ψ.dist_eq])

theorem eventually_near (κ : SL(n, ℚ_[ℓ]) ≃ₜ* SL(n, ℚ_[ℓ])) : ∀ᶠ U in (𝓝 g).smallSets, ∀ z ∈ U, κ.symm ((unlift c g).2⁻¹ * (unlift c z).2) ∈ near n 1 :=
  eventually_smallSets_forall.2 (((κ.symm.continuous.comp ((unlift c).continuous.snd.const_mul (unlift c g).2⁻¹)).tendsto' g 1 ((congrArg κ.symm (inv_mul_cancel _)).trans (map_one _))).eventually (near_mem_nhds 1))

theorem Fixed.imitated [Countable I] (𝓕 : Fixed B K 𝒦 Ω c o (unlift c s).2) {𝒴 : Fibres n G Q B.const 𝓕.emb 𝒰} {V : ValuedProd 𝒰 Ω fun i => 𝓕.factor * (𝓕.circle i).M}
    {𝒢 : Gauss V.K Q P B.const} (t : 𝒴.Tends V 𝒢) (big : Tendsto (fun i => (𝓕.circle i).M) 𝒰 atTop) (flat : ∀ A, Flat B.const.range A) {q}
    (special : ∀ g l, Tendsto (fun i => dist (𝓕.emb i (B.cm g l)) (𝓕.val g (unlift c s).2 l i)) 𝒰 (𝓝 0))
    (h : 𝓕.Located κ 𝒴 (unlift c g) q) {U} (sub : ∀ z ∈ U, κ.symm ((unlift c g).2⁻¹ * (unlift c z).2) ∈ near n 1) :
    𝒢.Imitated B.coord q (fun γ => B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g)) (lists C sp s U) := by
  replace big := big.const_mul_atTop 𝓕.factor_pos
  have : Nonempty I := 𝒰.1.nonempty_of_neBot
  have cont : Continuous fun z => (unlift c z).2 := (unlift c).continuous.snd
  have general (N) : Tendsto (fun γ : Fin N → _ => spot s ∘ γ) (lists C sp s U N) (ample _) := tendsto_comap.mono_left inf_le_left
  have op : IsOpenMap fun z => (unlift c z).2 := isOpenMap_snd.comp (unlift c).toHomeomorph.isOpenMap
  have lines (N) := (tendsto_ample (.piMap fun _ : Fin N => cont) (.piMap (fun _ => op) (by simp))).comp (general N)
  intro _ _
  have remez : (𝓕.toLines g).HasRemezBoundOnLines V 𝒢 q {t | κ.symm ((unlift c g).2⁻¹ * t) ∈ near n 1} := by
    intro _ _ _
    refine t.remez (𝓕.toLines g) big fun l z m X x ε e => ?_
    rw [Set.mem_ofPred] at m
    exact Located.bump g h l (z := z) m x e
  have value (γ l) : 𝒢.emb (B.cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g) l) = V.lim (𝓕.val g (unlift c (spot s γ)).2 l) := by
    rw [t.emb, unlift_spot, funext (𝓕.val_special g γ.1 l), ← unlift_of, lift_unlift]
    exact congrArg (fun X : Lin.Sub _ Unit => V.point X) (dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit 𝒰 _ _) (special _ l)))
  have each (N b) : Tendsto (· b) (lists C sp s U N) (points C sp s U ⊓ comap (fun γ => (unlift c (spot s γ)).2) (ample _)) :=
    tendsto_inf.2 ⟨(tendsto_eval_pi _ b).mono_left inf_le_right, tendsto_comap_iff.2 ((tendsto_ample (continuous_apply b) (isOpenMap_eval b)).comp (lines N) :)⟩
  refine (𝓕.toLines g).imitated (line := fun γ => (unlift c (spot s γ)).2) (𝒞 := lists C sp s U) flat big remez value each lines
    (mem_inf_of_left (mem_inf_of_right fun γ => sub (spot s γ))) fun l δ d => ?_
  have rank := (B.generic s g U).tendsto_rk l
  filter_upwards [mem_inf_of_left (rank.eventually_const_lt (sub_lt_self _ (div_pos d three_pos))), mem_inf_of_right ((𝓕.fine_special g l d).comap _)] with γ rank fine
  exact fine γ.1 (unlift_spot ..).symm <| by
    rw [← 𝒢.emb.rk_eq (B.cm _ _), value] at rank
    exact ((V.tendsto_rk _).eventually_const_lt rank).exists.imp fun _ _ => by linarith

end SteinbergForms.Canonical.Types
