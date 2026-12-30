import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.RationalLines
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.LinesOverPosition
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.FunctionFieldEmbedding

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology MeasureTheory SteinbergForms.Theta
open SteinbergForms.Local (Choice Address)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

theorem ConvergesWithoutRankLoss.map {I ι κ : Type} [Finite ι] [Finite κ] {K Ω : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]
    {M : I → ℝ} {f : GaussianFoundations.Mat ι κ} {X : ∀ i, (K i).Sub ι} (h : ConvergesWithoutRankLoss M f X) (pos : ∀ i, 0 < M i) {e : ∀ i, SitedFieldEmbedding (K i) (Ω i)} (s : ∀ i, IsScalingEmbedding (e i) 1) :
    ConvergesWithoutRankLoss M f fun i => e i (X i) := by
  have eq {θ} (p : 0 < θ) (i) := (s i).2 f (X i) (mul_pos p (pos i))
  exact ⟨fun θ p => by simpa [eq p] using h.1 θ p, fun ε p => (h.2 ε p).imp fun D k => ⟨k.1, by simpa only [eq k.1, mul_one, ← Hom.map_map, Emb.rk_eq] using k.2⟩⟩

theorem ConvergesWithoutRankLoss.scale {I ι κ : Type} [Finite ι] [Finite κ] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {f : GaussianFoundations.Mat ι κ} {X : ∀ i, (K i).Sub ι}
    (h : ConvergesWithoutRankLoss M f X) {c : ℝ} (p : 0 < c) : ConvergesWithoutRankLoss (c * M ·) f X := by
  have l : comap (c * M ·) atTop ≤ comap M atTop := ((tendsto_const_mul_atTop_of_pos p).1 tendsto_comap).le_comap
  exact ⟨fun θ q => (h.1 _ (mul_pos q p)).imp fun _ t => by simpa only [mul_assoc] using t.mono_left l,
    fun ε q => let ⟨D, d, k⟩ := h.2 ε q; ⟨D / c, div_pos d p, by simpa only [← mul_assoc, div_mul_cancel₀ _ p.ne'] using k.filter_mono l⟩⟩

theorem Closed.image {I : Type} {K Ω : I → Lin} [∀ i, Tensor (K i)] [∀ i, Tensor (Ω i)] {P : ∀ {ι : Type} [Finite ι], (∀ i, (K i).Sub ι) → Prop} (cl : Closed P)
    (e : ∀ i, SitedFieldEmbedding (K i) (Ω i)) : Closed fun X => ∃ Y, P Y ∧ ∀ i, X i = e i (Y i) :=
  ⟨⟨_, cl.top, by simp⟩, fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, cl.inf a b, by simp [e, f]⟩, fun f _ ⟨_, a, e⟩ => ⟨_, cl.map f a, by simp [e]⟩,
    fun f _ ⟨_, a, e⟩ => ⟨_, cl.comap f a, by simp [e]⟩, fun f _ ⟨_, a, e⟩ => ⟨_, cl.perm f a, by simp [e]⟩⟩

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] (𝔰 : Scope C E)

variable (E' Fn) in
structure Change (sp : CM.Special) where
  const : SitedFieldEmbedding E' Fn
  far : SitedFieldEmbedding 𝔰.Far Fn
  base : SitedFieldEmbedding E E'
  model : Nonempty (Model 𝔰)
  generates : const.range ⊔ far.range = ⊤
  free : IsFree base 𝔰.const const far
  Ek : Lin
  [tensor : Tensor Ek]
  [complete : Complete Ek]
  incl : SitedFieldEmbedding E' Ek
  legs : SitedFieldEmbedding (LegField C.N) Ek
  comm : incl.comp base = legs.comp 𝔰.incl
  value (g : NormOneGroup D FullAdeleRing) (q : 𝔰.Coord) : E'.Sub Unit
  incl_value (g q) : incl (value g q) = legs (C.cmValue sp q.1 (g.1 * q.2.1, q.2.2))

attribute [instance] Change.tensor Change.complete

variable {𝔰} {sp : CM.Special} (B : Change E' Fn 𝔰 sp)

namespace Change

def coord (l : Equiv.Perm Site × 𝔰.Coord) : Fn.Sub Unit := perm l.1 (B.far (𝔰.coord l.2))

def cm (g : NormOneGroup D FullAdeleRing) (l : Equiv.Perm Site × 𝔰.Coord) : E'.Sub Unit := perm l.1 (B.value g l.2)

theorem adjoin_eq : B.const.range.adjoin B.coord = ⊤ := by
  have : ⊤ ≤ (B.const.range.adjoin B.coord).preimage B.far := 𝔰.generates.ge.trans <| SubField.adjoin_le.2
    ⟨𝔰.const.range_le.2 fun _ _ X => B.const.range.le_adjoin _ (B.const.range_apply.2 ⟨_, (B.free.agree X).symm⟩),
      fun q => by simpa [coord] using B.const.range.adjoin_self B.coord (1, q)⟩
  exact top_unique (B.generates.ge.trans (sup_le (B.const.range.le_adjoin _) (B.far.range_le.2 fun _ _ X => this (X := X) trivial)))

theorem tendsGeneric {Γ : Type} {𝒟 : Filter Γ} {g : Γ → NormOneGroup D FullAdeleRing} (t : Tendsto (g · |>.1) 𝒟 (C.genericAt sp)) : TendsGeneric B.const B.coord (B.cm <| g ·) 𝒟 := by
  have sites (l) : ∃ T : Set Site, T.Countable ∧ ∀ γ, On T (B.cm (g γ) l) := let ⟨_, c, o⟩ := exists_on_of_continuous (C.continuous_cmValue sp l.2.1)
    ⟨_, c.image l.1, fun _ => On.image (B.incl.on_iff.1 (B.incl_value .. ▸ B.legs.on (o _))) _⟩
  refine ⟨sites, fun {I} 𝒲 _ γ h => ?_⟩
  have lim (l) : HasLim (K := fun _ => E') fun i => B.cm (g (γ i)) l := let ⟨_, c, o⟩ := sites l; .of_on c fun _ => o _
  obtain ⟨x, a, b⟩ := Scope.exists_limit (t.comp h) B.model.some B.free B.generates B.comm
  replace a {ι : Type} [Finite ι] (X : E'.Sub ι) : x (B.const X) = B.incl.upow 𝒲 (udiag 𝒲 _ X) := by simp [a]
  replace b (l) : x (B.coord l) = B.incl.upow 𝒲 (ulim 𝒲 fun i => B.cm (g (γ i)) l) := by 
    rw [show B.incl.upow 𝒲 (ulim 𝒲 fun i => B.cm (g (γ i)) l) = ulim 𝒲 fun i => B.incl (B.cm (g (γ i)) l) by simp]; simp [coord, cm, b, B.incl_value]
  have le : ⊤ ≤ (B.incl.upow 𝒲).range.preimage x := B.adjoin_eq.ge.trans <| SubField.adjoin_le.2
    ⟨B.const.range_le.2 fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ⟨_, (a X).symm⟩, fun l => (SitedFieldEmbedding.range_apply _).2 ⟨_, (b l).symm⟩⟩
  exact ⟨(B.incl.upow 𝒲).invOn.after x fun _ _ X => le (X := X) trivial, fun X => (congrArg _ (a X)).trans (SitedFieldEmbedding.invOn_apply _),
    fun l => (congrArg _ (b l)).trans (SitedFieldEmbedding.invOn_apply _)⟩

theorem exists_act (g : NormOneGroup D FullAdeleRing) : ∃ τ : SitedFieldEmbedding Fn Fn, τ.comp B.const = B.const ∧ τ.comp B.far = B.far.comp (𝔰.act (𝔰.ofNormOne g)) := by
  obtain ⟨σ, a, b⟩ := B.free.exists_emb (Scope.zeroEntropy B.model.some) (B.free.comp (c' := 𝔰.const) (𝔰.act (𝔰.ofNormOne g)) (by simp [Action.one_apply]))
  exact ⟨σ.after (.id _) fun _ _ _ => B.generates ▸ trivial, SitedFieldEmbedding.ext fun _ _ => a, SitedFieldEmbedding.ext fun _ _ => b⟩

end Change

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {𝒦 : Ultrafilter ℕ} {I : Type} {Ω : I → Lin} [∀ i, Tensor (Ω i)]
  [∀ i, ValuedField (Ω i)] (c : Choice) (o : Fin n) (s : SL(n, ℚ_[ℓ]))

variable (K 𝒦 Ω) in
structure Fixed where
  circle : I → Circle K 𝒦
  const : SitedFieldEmbedding (constants O.L).lin K
  ext (i : I) : SitedFieldEmbedding (circle i).P.V.K (Ω i)
  emb (i : I) : SitedFieldEmbedding E' (Ω i)
  marks : 𝔰.Marks
  scales (i : I) : IsScalingEmbedding (ext i) 1
  off (i : I) : Local.Off (.range (circle i).F.pt) Leaf.Roots.up
  packs (ι : Type) [Finite ι] [Nonempty ι] : ∃ (Ψ : E'.Sub (ι ⊕ Unit)) (Y : K.Sub (ι ⊕ Unit)), IsPacking Ψ ∧ (∀ {κ : Type} [Finite κ] (f : GaussianFoundations.Mat _ κ), rk (Lin.Sub.map f Y) ≤ test 1 f Y) ∧
    ∀ i, emb i Ψ = ext i ((circle i).P.diag Y)
  lines : ∃ (Z : _) (N : GaussianFoundations.Integers.Cover O.codes.Θ Z) (e : _) (φ : _) (y : Sheets.Sheet (σ := σ) (K := K) N e φ 𝒦), y.FromLines
  same (i : I) : ∀ᵐ t, HaveSameType (C.farLegs.emb.comp ((Legs.const C.N).comp marks.k.incl)) (((circle i).P.diag.comp const).comp marks.k.incl) C.tameFamily
    (c.fixed (circle i).P.V o (circle i).F.pt (1, t))
  takes (i : I) : ∀ᵐ z, ∃ ψ : SitedFieldEmbedding Fn (Ω i), ψ.comp B.const = emb i ∧
    𝔰.Takes ((circle i).P.diag.comp const) (c.fixed (circle i).P.V o (circle i).F.pt z) (ext i) (ψ.comp B.far)
  directs : c.IsAlgebraicDirection (sp.frame.1 0) (s.toGL.1 · o)
  factor : ℝ
  factor_pos : 0 < factor

namespace Fixed
variable {B c o s} (𝓕 : Fixed B K 𝒦 Ω c o s) {t : SL(n, ℚ_[ℓ])} {δ : ℝ}

def val (g : NormOneGroup D FullAdeleRing) (t : SL(n, ℚ_[ℓ])) (l : Equiv.Perm Site × 𝔰.Coord) (i : I) : (Ω i).Sub Unit :=
  perm l.1 (𝓕.ext i (𝔰.values ((𝓕.circle i).P.diag.comp 𝓕.const) (line c o (𝓕.circle i) t <| shift g ·) l.2))

def Same (i : I) (t : SL(n, ℚ_[ℓ])) : Prop := HaveSameType (C.farLegs.emb.comp ((Legs.const C.N).comp 𝓕.marks.k.incl))
  (((𝓕.circle i).P.diag.comp 𝓕.const).comp 𝓕.marks.k.incl) C.tameFamily (line c o (𝓕.circle i) t)

def Good (t : SL(n, ℚ_[ℓ])) : Prop := ∀ i, 𝓕.Same i t ∧ ∃ ψ : SitedFieldEmbedding Fn (Ω i), ψ.comp B.const = 𝓕.emb i ∧
  ∀ g l, 𝓕.val g t l i = ψ (perm l.1 (B.far (𝔰.act (𝔰.ofNormOne g⁻¹) (𝔰.coord l.2))))

variable {𝓕} in
theorem Good.generic (h : 𝓕.Good t) (g i) : ∃ ψ : SitedFieldEmbedding Fn (Ω i), ψ.comp B.const = 𝓕.emb i ∧ ∀ l, ψ (B.coord l) = 𝓕.val g t l i := by
  obtain ⟨-, ψ, a, b⟩ := h i
  obtain ⟨τ, u, v⟩ := B.exists_act g⁻¹
  exact ⟨ψ.comp τ, (congrArg ψ.comp u).trans a, fun l => by rw [b, ← SitedFieldEmbedding.comp_apply B.far, ← v]; simp [Change.coord]⟩

variable [Countable I]

theorem ae_good : ∀ᵐ t, 𝓕.Good t := ae_all_iff.2 fun i => by
  obtain ⟨g, h⟩ := (Measure.ae_ae_of_ae_prod (𝓕.takes i)).exists
  filter_upwards [𝓕.same i, h] with t same ⟨ψ, a, b⟩
  obtain ⟨τ, u, v⟩ := B.exists_act (c.lift (g, t))⁻¹⁻¹
  refine ⟨fun T => ?_, ψ.comp τ, (congrArg ψ.comp u).trans a, fun h l => ?_⟩
  · have := (same.relabel (shift (c.lift (1, t))⁻¹) T).symm
    simp only [fixed_eq_line, shift_shift, mul_inv_cancel, shift_one] at this
    rw [this, ← Test.count_relabel _ _ (shift _), Local.count_generic, Local.count_generic]
    exact (Local.genericCount_relabel C (g := (c.lift (1, t))⁻¹.1) (by simp [CM.det]) _).symm
  have := (b.move (c.lift (g, t))⁻¹).move h l.2
  simp only [Function.comp_def, fixed_eq_line, shift, Subgroup.coe_inv, mul_inv_cancel_left] at this
  rw [SitedFieldEmbedding.map_perm, SitedFieldEmbedding.comp_apply, ← SitedFieldEmbedding.comp_apply τ, v]
  exact congrArg _ this.symm

theorem dense : Dense {t | 𝓕.Good t} := Measure.dense_of_ae 𝓕.ae_good

theorem rk_val {i} (h : 𝓕.Same i t) (g l) : rk (𝓕.val g t l i) = rk (B.coord l) := by
  obtain ⟨u, good⟩ := 𝓕.dense.nonempty
  obtain ⟨ψ, -, e⟩ := Good.generic good g i
  obtain ⟨d, κ, fine⟩ := 𝓕.marks.fine
  have := (h.symm.trans (good i).1).rk_values (fun _ : Unit => 𝓕.marks.pat l.2.1) (fun _ => shift g (l.2.2.1, l.2.2.2))
    (fun _ => ⟨d, κ, by rw [← Pattern.map_map, 𝓕.marks.eq]; exact (fine h).regular ..⟩) ⊤
  rw [← ψ.rk_eq, e]; simpa [val, Scope.values, ← 𝓕.marks.eq] using this.symm

theorem exists_fine (g l) (d) {κ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) : ∃ (m : ℕ) (T : Fin m → Theta.Test 𝓕.marks.k.lin CM.Label Address), ∃ η > 0, ∀ t,
    (∀ i, letI j := ((𝓕.circle i).P.diag.comp 𝓕.const).comp 𝓕.marks.k.incl; letI x := line c o (𝓕.circle i) t
      Smooth x ∧ (∀ u, ((𝓕.marks.pat l.2.1).map j).Regular (x u) d κ) ∧ rk (B.coord l) ≤ rk (𝓕.val g t l i) + δ / 3 ∧
        ∀ a, (T a).count j x ≤ (T a).count (C.farLegs.emb.comp ((Legs.const C.N).comp 𝓕.marks.k.incl)) C.tameFamily + η) →
      Fine {t | ∀ i, 𝓕.Same i t} (𝓕.val g · l) δ t := by
  obtain ⟨d', κ', reg⟩ := (Local.sameType_farValue (C := C) (i := (Legs.const C.N).comp 𝓕.marks.k.incl) (fun _ => rfl) (u := .id _) (v := 𝓕.marks.k.incl) rfl).1
  replace reg := reg (𝓕.marks.pat l.2.1) (shift g (l.2.2.1, l.2.2.2))
  obtain ⟨m, T, η, p, H⟩ := Types.exists_fine (𝓕.marks.pat l.2.1) (shift g (l.2.2.1, l.2.2.2)) d d' κ0 reg.pos (div_pos δ0 three_pos)
  refine ⟨m, T, η, p, fun t h i θ θ0 => ?_⟩
  obtain ⟨smooth, r, rank, count⟩ := h i
  rw [eventually_nhdsWithin_iff]
  have key := H (f := comap Subtype.val (𝓝 t)) (y := fun u : {t | ∀ i, 𝓕.Same i t} => line c o (𝓕.circle i) u) (r _)
    (fun u => HaveSameType.regular (u.2 i) (p := 𝓕.marks.pat l.2.1) reg) (line_approaches (𝓕.off i) tendsto_comap smooth _ _) (fun a u => u.2 i (T a) ▸ count a) θ θ0
  refine (eventually_comap.1 key).mono fun u h same => ?_
  have : excMod θ (𝓕.val g t l i) (𝓕.val g u l i) ≤ δ / 3 := by
    simpa [val, (𝓕.scales i).excMod_eq _ _ θ0, Scope.values, ← 𝓕.marks.eq] using h ⟨u, same⟩ rfl
  rw [distMod_comm, distMod_eq_two_excMod _ _ θ0, 𝓕.rk_val (same i)]; linarith

omit [Countable I] in
theorem algebraic (same : ∀ i, 𝓕.Same i t) (g q) :
    Algebraic σ 𝓕.circle fun i => 𝔰.values (Ω := (𝓕.circle i).P.V.K) ((𝓕.circle i).P.diag.comp 𝓕.const) (line c o (𝓕.circle i) t <| shift g ·) q := by
  obtain ⟨d, κ, fine⟩ := 𝓕.marks.fine
  have pos := ((fine (j := C.farLegs.emb.comp (Legs.const C.N)) (x := C.tameFamily) fun _ => rfl).regular q.1 1).pos
  have reg (i) := (fine (same i)).regular q.1 (shift g (q.2.1, q.2.2))
  have smooth (i) := ((Smooth.of_continuous (Local.continuous_tameFamily C ((Legs.const C.N).comp 𝓕.marks.k.incl))).congr (same i)).ker (shift g (q.2.1, q.2.2))
  refine algebraic_value (𝒳 := 𝓕.circle) ((q.1.1.push Scope.toAddress).map 𝓕.const) (f := fun i => line c o (𝓕.circle i) t (shift g (q.2.1, q.2.2))) pos reg fun w p => ?_
  unfold line Choice.family at smooth ⊢
  exact family_problem (c.tame σ) 𝓕.off (fun i => Local.tame_fibre o _ _ (𝓕.off i)) _ smooth p

def toLines (g : NormOneGroup D FullAdeleRing) : Lines SL(n, ℚ_[ℓ]) B.const B.coord 𝓕.emb fun i => 𝓕.factor * (𝓕.circle i).M where
  val := 𝓕.val g
  sites l := let ⟨_, c, o⟩ := (l.2.1.1.push Scope.toAddress).exists_on
    ⟨_, c.image l.1, fun _ i => On.image ((𝓕.ext i).on (Pattern.on_value _ (Scope.on_map o _))) _⟩
  pos i := mul_pos 𝓕.factor_pos (𝓕.circle i).pos
  regular := {t | ∀ i, 𝓕.Same i t}
  residual := eventually_countable_forall.2 fun i => residual_line (𝓕.off i) (Local.continuous_tameFamily C _) (𝓕.dense.mono fun _ h => (h i).1) 𝓕.marks.small
  settles := by
    have cl := closed_algebraic (σ := σ) (𝒳 := 𝓕.circle)
    refine ⟨fun X => ∃ Y, Algebraic σ 𝓕.circle Y ∧ ∀ i, X i = 𝓕.ext i (Y i), cl.image 𝓕.ext,
      fun t same l => ?_, fun f _ ⟨_, a, e⟩ => by rw [funext e]; exact ((a.settles f).map (fun i => (𝓕.circle i).pos) 𝓕.scales).scale 𝓕.factor_pos, fun ι _ _ => ?_⟩
    · exact ⟨_, cl.perm l.1 (𝓕.algebraic same g l.2), fun i => (SitedFieldEmbedding.map_perm ..).symm⟩
    obtain ⟨Ψ, Y, p, u, e⟩ := 𝓕.packs ι
    refine ⟨Ψ, ⟨_, algebraic_const _, e⟩, fun i => ?_⟩
    have le {κ : Type} [Finite κ] (f : GaussianFoundations.Mat (ι ⊕ Unit) κ) : rk ((𝓕.emb i Ψ).map f) ≤ test 1 f (𝓕.emb i Ψ) := by
      simp only [e, ← Hom.map_map, Emb.rk_eq]
      exact (u f).trans (by simpa using (((𝓕.circle i).P.V.isScalingEmbedding₂ one_pos).comp (𝓕.scales i)).2 f Y one_pos |>.ge)
    exact ⟨p.hom (𝓕.emb i).toHom, le .., le ..⟩
  good := {t | 𝓕.Good t}
  dense := 𝓕.dense
  fine t h l δ p := by
    replace h (i) : 𝓕.Same i t := h.elim (· i) (· i |>.1)
    obtain ⟨d, κ, fine⟩ := 𝓕.marks.fine
    obtain ⟨m, T, η, q, H⟩ := 𝓕.exists_fine g l d ((fine (j := C.farLegs.emb.comp (Legs.const C.N)) (x := C.tameFamily) fun _ => rfl).regular l.2.1 1).pos p
    exact H t fun i => ⟨(Smooth.of_continuous (Local.continuous_tameFamily C ((Legs.const C.N).comp 𝓕.marks.k.incl))).congr (h i), by rw [← Pattern.map_map, 𝓕.marks.eq]; exact (fine (h i)).regular _,
      by linarith [𝓕.rk_val (h i) g l], fun a => by linarith [h i (T a)]⟩
  generic _ h := Good.generic h g

theorem special_line (i γ) :
    HaveSameType (.id _) (.id _) (fun l => line c o (𝓕.circle i) s (shift (c.lift (c.rat γ))⁻¹ l)) (line c o (𝓕.circle i) ((c.rat γ).2 * s)) :=
  let ⟨_, _, _, _, _, l⟩ := 𝓕.lines; special_rat (𝓕.off i) l 𝓕.directs γ

theorem val_special (g γ l i) : 𝓕.val g ((c.rat γ).2 * s) l i = 𝓕.val ((c.lift (c.rat γ))⁻¹ * g) s l i := by
  rw [val, val, Scope.values, Scope.values, ← shift_shift, Pattern.value_congr _ fun _ => (𝓕.special_line i γ).sameCounts _]

theorem fine_special [Nonempty I] (g l) (p : 0 < δ) : ∀ᶠ t in ample _, ∀ γ, (c.rat γ).2 * s = t →
    (∃ i, rk (B.coord l) ≤ rk (𝓕.val g t l i) + δ / 3) → Fine {t | ∀ i, 𝓕.Same i t} (𝓕.val g · l) δ t := by
  obtain ⟨u⟩ := ‹Nonempty I›
  obtain ⟨_, _, _, _, _, lines⟩ := 𝓕.lines
  obtain ⟨d, κ, reg⟩ := Choice.regular_fixed (𝓕.off u) lines 𝓕.directs
  replace reg (v) := reg ((𝓕.marks.pat l.2.1).map (𝓕.const.comp 𝓕.marks.k.incl)) 1 (shift (c.lift (1, s))⁻¹ v)
  simp only [fixed_eq_line, shift_shift, mul_inv_cancel, shift_one] at reg
  obtain ⟨m, T, η, q, H⟩ := 𝓕.exists_fine g l d (reg 1).pos p
  filter_upwards [eventually_all.2 fun a => ample_count (𝓕.off u) (Local.continuous_tameFamily C _) (𝓕.dense.mono fun _ h => (h u).1) (T a) q]
  rintro _ count γ rfl ⟨k, rank⟩
  have same (i) := ((special_fibres (𝓕.off u) lines 𝓕.directs (𝓕.off i)).relabel (shift (c.lift (c.rat γ))⁻¹)).trans
    ((𝓕.special_line i γ).restrict (𝓕.circle i).P.diag) |>.restrict (𝓕.const.comp 𝓕.marks.k.incl)
  have e (i) : rk (𝓕.val g ((c.rat γ).2 * s) l i) = rk (𝓕.val g ((c.rat γ).2 * s) l k) := by
    simpa [val, Scope.values, ← 𝓕.marks.eq] using! ((same k).symm.trans (same i)).rk_values (fun _ : Unit => 𝓕.marks.pat l.2.1) (fun _ => shift g (l.2.2.1, l.2.2.2))
      (fun _ => ⟨d, κ, (same k).regular (p := 𝓕.marks.pat l.2.1) (reg _)⟩) ⊤
  exact H _ fun i => ⟨Smooth.congr (fun _ => smooth_special (𝓕.off u) lines 𝓕.directs _) (same i), fun _ => (same i).regular (p := 𝓕.marks.pat l.2.1) (reg _),
    by rwa [e], fun a => (((same i).symm.trans (same u) (T a)).trans_lt (count a)).le⟩

end Fixed
end SteinbergForms.Canonical.Types
