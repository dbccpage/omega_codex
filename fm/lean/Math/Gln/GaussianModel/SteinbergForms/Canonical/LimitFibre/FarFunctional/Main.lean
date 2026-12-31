import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.ImageConvergence
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.ScaleFunctional

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.FilledFibreForms Lifting Filter Topology Finset Nets
open SteinbergRankThree (Bop)
open Divisor (hodge)
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem long_mono {A : Nets (Fin 2) n} {S : Unit → A.Parts} {ν V W} {F : Functional S ν V} (h : F.IsLong) (l : V ≤ W) : (F.mono l).IsLong := fun C k N P t e =>
  (h C k N P t e).trans (by gcongr; exacts [add_nonneg (defect_nonneg ..) (sum_nonneg fun _ _ => defect_nonneg ..), A.defect_mono _ l, A.defect_mono _ l])

variable (n) in
theorem exists_meter (q W : ℕ) [NeZero q] : ∃ C : ℕ, ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z S} (G : Gauge Y Z S) (b : Y.Arrow S)
    {F : Functional G.sides (farSides n q) W}, S.Countable → F.IsLong → Nonempty (Y.ImageMeasurementData Z q b.source b.target b.form) → ∀ U ≥ C,
      |Y.unit * Y.number Z q b.source b.target b.form - (G.image b).number F| ≤ U * (Y.unit * Y.defect Z q b.source b.target b.form U) := by
  refine (Gauge.exists_near n (Scheme.Cut.bound n q + W)).imp fun C near _ K _ _ _ Y Z S G b F c long h U l => ?_
  simp only [Fibre.number, Fibre.defect, h, ↓reduceDIte, Fibre.ImageMeasurementData.number, Fibre.ImageMeasurementData.defect, mul_div_cancel₀ _ Y.unit_pos.ne']
  generalize h.some = m
  have le := Set.subset_inter m.G.le G.le
  exact (near (G := m.G.narrow le Set.inter_subset_left) (G' := G.narrow le Set.inter_subset_right) ⟨_, _, _, b.mem, b.off, fun y => On.inter (m.on y) (b.on y)⟩
    (c.mono Set.inter_subset_right) (long_mono m.long le_self_add) (long_mono long le_add_self)).2.trans (defect_le l _)

variable [SteinbergRankThree.Datum]

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site}

abbrev scale (b : Y.Arrow S) (t : ℝ) : Y.Arrow S := ⟨b.source, b.target, pw t * b.form, Y.mul_mem' (Y.const_mem _) b.mem, Off.pw.mul b.off, fun y => (Bop.on_power ..).mul (b.on y)⟩

theorem image_scale (G : Gauge Y Z S) (b : Y.Arrow S) (t) : G.image (scale b t) = G.image b := by
  have this (a) : (G.image (scale b t)).V a = (G.image b).V a := by
    simpa using congr(span (($((b.acts a).act_power_mul t)).act (sub (Y.frame _))))
  unfold Gauge.image Piece.Hom.image; congr 1; exact funext this

theorem ranks_hom (G : Gauge Y Z S) (b : Y.Arrow S) (θ int) (m : G.A.degrees.Block) {s : _ → _ → Y.Pt → Bop K}
    (h : ∀ x y, Y.Acts (b.source + hodge n (m.src x)) (b.source + hodge n (m.tgt y)) (s x y) ∧ (G.rep b.source).act (m.src x) (m.tgt y) (m.entry x y) = Y.act _ _ (s x y)) :
    (coimage (G.hom b) θ int).mod.ranks m =
      len ((blockMap fun x y => Y.act (b.source + hodge n (m.src x)) (b.target + hodge n (m.tgt y)) (b.form * s x y)).act (ball 0)) (ball θ) := by
  rw [ranks_coimage _ _ _ fun a => ((congrArg (·.act (ball 0)) (G.rep_one b.source a)).trans ((Plain.proj_ball _).trans (Y.gauss_lattice _))).le]
  simp only [fun x y => (b.acts _).act_mul (h x y).1, ← (h _ _).2]

theorem act_scalar {q c u} {A : Cox n} {γ : Marked A q} (ρ : γ.Action Y Z S c) (w) (p : 0 < u) (D d X) :
    (((ρ.gauge w p).rep D).act d d (ρ.gauge w p).parts.ϖ).act X ≤ twist (u * c) ((((ρ.gauge w p).rep D).act d d 1).act X) := by
  have k := Frames.Acts.one (Y := Y.toFrames) (le_refl (D + hodge n d))
  have : ρ.eval (.single 0 (γ.ϖ u)) = Germ.ofFun (pw (u * c) * 1) := by simp [ρ.scalar]
  exact ((congrArg (·.act X) (((congrArg _ this).trans (Fibre.actGerm_coe (k.acts_power_mul _))).trans ((k.act_power_mul _).trans
    (congrArg _ ((ρ.gauge w p).rep_one ..).symm)))).trans ((act_comp ..).trans (act_scalarMap ..))).le

theorem len_cast {α β : Type} [Fintype α] [Fintype β] {d e : Divisor n → ℕ} (h : d = e) {D : α → _} {E : β → _} (f : ∀ x y, K.Map (Fin (d (D x))) (Fin (d (E y)))) (θ) :
    len ((blockMap fun x y => (h ▸ f x y : K.Map (Fin (e (D x))) (Fin (e (E y))))).act (ball 0)) (ball θ) = len ((blockMap f).act (ball 0)) (ball θ) := by subst h; rfl
end
end SteinbergForms.Canonical.Limit

namespace SteinbergForms.Canonical.Sequence.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.FilledFibreForms Lifting Filter Topology Finset Nets Canonical.Limit
open SteinbergRankThree (Bop)
open Divisor (hodge)
open scoped NNRat

theorem tends_coimage [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
    {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit) {Z : ∀ i, _} {Z' S} {c : I → ℝ} {c' w u} (p : 0 < u) {A : Cox n} {γ : Marked A q}
    {ρ : ∀ i, γ.Action (𝒴.Y i) (Z i) S (c i)} {σ : γ.Action L.toFibre Z' S c'} (lim : ∀ s, L.Lim (ρ · |>.eval s) (σ.eval s)) (b : L.Arrow S) {a : 𝒴.Fun}
    (z : ∀ i, (𝒴.Y i).gauss.height (b.target - b.source) = 0) (v : ∀ i, (𝒴.Y i).gauss.Vanishes (b.target - b.source) 0 (a i)) (o : ∀ i, Off L.sites (a i)) (o' : ∀ i, _) (lies : ∀ i, _)
    (g : ∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (b.form x)) (int : ∀ i, _) (int' θ) :
    Degrees.Mod.Tends (A := A.scheme.nets.degrees) (fun i => (coimage (((ρ i).gauge w p).hom ⟨_, _, _, (v i).mem, o' i, lies i⟩) (θ * M i) (int i)).mod) M 𝒰
      (coimage ((σ.gauge w p).hom b) θ int').mod := fun m => by
  choose s es os hs using fun i x y => ((ρ i).gauge w p).exists_form (m.mem x y)
  choose t et ot ht using fun x y => (σ.gauge w p).exists_form (m.mem x y)
  have zero (i d) : (𝒴.Y i).gauss.height (hodge n d) = 0 := by simpa using (𝒴.Y i).height_gap d 0
  have T (x y) := L.tends_act (t := 0) (a := fun i => a i * s i x y) (fun i => by simpa [zero] using z i)
    (fun i => ⟨((v i).mul (Fibre.integral_iff.2 (hs i x y b.source).1).vanishes).mono (by simp) (by abel), (o i).mul ((os i x y).mono σ.le)⟩)
    ((b.acts _).mul (ht x y b.source).2.1) (by
      obtain ⟨s', t', e, f, h⟩ := lim (m.entry x y)
      filter_upwards [g, L.gauss.ae_le h, L.gauss.ae_le (Germ.coe_eq.1 (f.trans (et x y).symm)),
        L.gauss.ae_le (L.large_of fun i => Germ.coe_eq.1 ((congrFun e i).trans (es i x y).symm))] with z g h f e
      have := 𝒴.countable
      exact g.mul (tends_of_rank (f ▸ h) (Canonical.Limit.tame (t := h.le.choose) ((h.le.choose_spec.and e).mono fun _ h => by dsimp only; rw [← h.2]; exact h.1))
        (tendsto_const_nhds.congr' (Eventually.mono e fun _ e => by simp [e]))))
  rw [ranks_hom (σ.gauge w p) b θ int' m fun x y => (ht x y _).2]
  have := Tends.tendsto_len 𝒴.scaled (show Tends V (fun i => blockMap fun x y => _) (blockMap fun x y => _) from
    .sum _ fun x _ => .sum _ fun y _ => ((Tends.ofMat _).comp (T x y)).comp (.ofMat _)) θ
  exact this.congr fun i => congrArg (· / M i) ((len_cast (L.dim_eq i) (fun x y => (𝒴.Y i).act (b.source + hodge n (m.src x)) (b.target + hodge n (m.tgt y)) (a i * s i x y)) _).trans
    (ranks_hom ((ρ i).gauge w p) ⟨_, _, _, (v i).mem, o' i, lies i⟩ _ (int i) m fun x y => (hs i x y _).2).symm)

variable (n q : ℕ) [NeZero n] [NeZero q]

theorem eventually_near (U : ℕ) : ∀ᶠ W : ℕ in atTop, ∀ [SteinbergRankThree.Datum] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
    [∀ i, HasRationals (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit) {Z : ∀ i, _} {Z' S c} (x) {u} (p : 0 < u) {A : Cox n} {γ : Marked A q}
    {ρ : ∀ i, γ.Action (𝒴.Y i) (Z i) S (c * M i)} {σ : γ.Action L.toFibre Z' S c} {F : Functional (σ.gauge x p).sides (farSides n q) U},
    (∀ s, L.Lim (ρ · |>.eval s) (σ.eval s)) → S.Countable → F.IsLong → ∀ (a : 𝒴.Fun) (b : L.Arrow S) (t : ℝ), (∀ i, (𝒴.Y i).gauss.height (b.target - b.source) = 0 ∧
    (𝒴.Y i).gauss.Vanishes (b.target - b.source) (t * M i) (a i) ∧ Off L.sites (a i) ∧ (∀ y, (a i y).On S) ∧ Nonempty ((𝒴.Y i).ImageMeasurementData (Z i) q b.source b.target (a i))) →
    (∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (b.form x)) → ∀ ε > 0, ∀ᶠ i in 𝒰,
      |L.unit * (𝒴.Y i).number (Z i) q b.source b.target (a i) - ((σ.gauge x p).image b).number F| ≤
        W * (((σ.gauge x p).image b).defect W + L.unit * (𝒴.Y i).defect (Z i) q b.source b.target (a i) W + ∑ d ∈ window (Fin 2) W,
        |rk ((𝒴.Y i).act (b.source + hodge n d) (b.target + hodge n d) (a i)).range - rk (b.map d).range|) + ε := by
  obtain ⟨C, conv⟩ := exists_converge n U
  obtain ⟨B, meter⟩ := exists_meter n q U
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop B] with W lC lB _ I 𝒰 K _ _ _ M V 𝒴 L Z Z' S c x u p A γ ρ σ F lim cS long a b t H g ε pε
  choose z v o lies m using H
  have o' (i) := (o i).mono ((Set.subset_iUnion _ i).trans L.sites_eq.ge)
  let a' (i) : (𝒴.Y i).Arrow S := ⟨_, _, _, (v i).mem, o' i, lies i⟩
  have v' (i) : (𝒴.Y i).gauss.Vanishes _ 0 (scale (a' i) (-t * M i)).form := ((v i).vanishes_power_mul _).mono (by linarith)
  have w : L.gauss.Vanishes (b.target - b.source) t b.form := (L.gauss.vanishes_iff_ae b.mem).2 (by
    filter_upwards [g, L.ae_of fun i => (v i).ae] with x g l
    simpa [L.height_eq] using Bop.deep_iff.1 (g.deep 𝒴.scaled (t := t) (l.mono fun i l => Bop.deep_iff.2 (by rwa [z, sub_zero] at l))))
  have int {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {b : Y.Arrow S} (h : Y.gauss.Vanishes (b.target - b.source) 0 b.form) (d) : (b.map d).act (ball 0) ≤ ball 0 :=
    Y.act_le (by simpa [Fibre.integral_iff] using h.integral) b.off
  filter_upwards [conv (fun i => ((ρ i).gauge x p).hom (scale (a' i) (-t * M i))) ((σ.gauge x p).hom (scale b (-t))) (fun i => int (v' i))
    (int (b := scale b (-t)) ((w.vanishes_power_mul _).mono (by simp))) long (σ.gauge x p).pos 𝒴.scaled.pos (fun i d X => mul_assoc (u : ℝ) c (M i) ▸ act_scalar (ρ i) x p _ d X)
    (L.tends_coimage p lim (scale b (-t)) z v' (fun i => Off.pw.mul (o i)) _ _ (g.mono fun _ => (Goes.power 𝒴.scaled _).mul) _ _) ε pε] with i near
  have e := meter ((ρ i).gauge x p) (a' i) cS long (m i) W lB
  replace near := (congrArg₂ (fun (P : Piece (K i) (σ.gauge x p).sides) (Q : Piece V.K (σ.gauge x p).sides) => |P.number F - Q.number F| ≤
    C * (Q.defect C + ∑ a ∈ window (Fin 2) C, |rk (P.V a) - rk (Q.V a)|) + ε) (image_scale ((ρ i).gauge x p) (a' i) _) (image_scale (σ.gauge x p) b _)).mp near
  have d : C * ((σ.gauge x p).image b).defect C ≤ W * ((σ.gauge x p).image b).defect W := defect_le lC _
  have s : C * ∑ d ∈ window (Fin 2) C, |rk (((a' i).map d).image ((𝒴.Y i).frame _)) - rk ((b.map d).image (L.frame _))| ≤
      W * ∑ d ∈ window (Fin 2) W, |rk ((a' i).map d).range - rk (b.map d).range| := by
    simp only [((a' i).acts _).image_frame, (b.acts _).image_frame]; gcongr; exact fun a m => mem_window.2 fun k => (mem_window.1 m k).trans lC
  rw [𝒴.unit_eq, ← L.unit_eq] at e
  exact (abs_sub_le ..).trans ((add_le_add e near).trans (by linarith))

variable [n.AtLeastTwo]

theorem exists_far : ∀ᶠ W in atTop, ∀ [SteinbergRankThree.Datum] {I G : Type} [Group G] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
    [∀ i, HasRationals (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} [HasRationals V.K] {𝒴 : Sequence n V} (L : 𝒴.Limit) {𝒯 : ∀ i, (𝒴.Y i).Toric G} {Z : ∀ i, _} {c S},
    0 < c → S.Countable → L.sites ⊆ S → (∀ i, (𝒯 i).Separated (Z i) q (3 * q * c * M i)) →
      Nonempty (L.Far Z q W c S) ∧ ∀ T > 0, Nonempty (L.Wide (L.side Z) S q W c T) := by
  obtain ⟨U, side⟩ := Canonical.Limit.exists_side n q
  filter_upwards [side, exists_wide n q, eventually_near n q U, eventually_ge_atTop U] with W side wide near lU _ I G _ 𝒰 K _ _ _ M V _ 𝒴 L 𝒯 Z c S pc cS le sep
  obtain ⟨A, γ, ρ, σ, lim⟩ := L.exists_actions Z (q := q) (𝒯 := 𝒯) pc cS le sep
  have p : 0 < (Canonical.Limit.degree n q : ℚ≥0)⁻¹ := by positivity
  refine ⟨?_, fun T pT => have := NeZero.of_pos pT; wide σ cS T⟩
  obtain ⟨F, long, h⟩ := side γ
  exact ⟨σ.gauge _ p, F.mono lU, long_mono long lU, (σ.eval_single ..).trans (by simp [σ.scalar]),
    h _ pc.le fun {s d _} m => by convert (σ.gauge _ p).low (p := s) (a := d) m using 3; exacts [by push_cast; ring, rfl], near L _ p lim cS long⟩

end SteinbergForms.Canonical.Sequence.Limit
