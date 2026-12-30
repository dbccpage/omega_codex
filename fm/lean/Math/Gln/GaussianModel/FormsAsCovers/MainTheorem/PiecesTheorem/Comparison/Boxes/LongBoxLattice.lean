import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.SaturatedImageLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.BalancedSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.BaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.FixingAllFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over
open Grand.Limit (Divisors)
open Grand.Volume (Exact ofMap)
open OpHom (ofFEmb)
open Fintype (card)
open scoped Grand.Volume

local notation "I" => ℕ × ℕ × ℕ

section
variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {u θ : ℝ × ℝ} {μ ε : ℝ} [Consts Y.C F]

def Degrees.Follows (D : Degrees H) (L : Flat fun _ => M) (Q : Boxed Y.C F) (ι : F → Y.Fn) (y : Y.Ring) (θ : ℝ × ℝ) (m : ℕ) (u v : ℝ × ℝ) (ℓ δ : ℝ) : Prop :=
  ∀ {α β β' : Type} [Fintype α] [Fintype β] [Fintype β'] {z : Matrix α β Y.flat.Fn} {z' : Matrix α β' Y.flat.Fn} {π π' : I → Matrix α α Q.ring} {r},
    (∀ k l, z k l ∈ Y.wideSec (D.deg u)) → (∀ k l, z' k l ∈ Y.wideSec (D.deg u)) → Projects (ι ·.1) π z → Projects (ι ·.1) π' z' →
      Tendsto (fun q => (Rk (Mx.img ((π q).map Q.ρ)) (Mx.img ((π' q).map Q.ρ))).toReal) tripleUltrafilter (𝓝 r) →
        |(Rk (D.reduced L (Y.steady y) θ m z u v) (D.reduced L (Y.steady y) θ m z' u v)).toReal - r * ℓ| ≤ card α * δ ∧
          (Rk ⊤ (D.reduced L (Y.steady y) θ m z' u v)).toReal ≤ (card α - Mx.rk z') * ℓ + card α * δ

private theorem near_of {n r s t k l δ ε x y : ℝ} (n0 : 0 ≤ n) (a : r ∈ Set.Icc 0 n) (b : s ∈ Set.Icc 0 n) (c : s ≤ t) (k0 : 0 ≤ k) (h : |x - r * k| ≤ n * δ ∧ y ≤ (n - t) * k + n * δ)
    (e : δ + |k - l| ≤ ε) : |x - r * l| ≤ n * ε ∧ y ≤ (n - s) * l + n * ε := by
  grw [← e]; constructor
  · grw [abs_sub_le _ (r * k), h.1, ← mul_sub, abs_mul, abs_of_nonneg a.1, a.2, mul_add]
  · nlinarith [h.2, mul_le_mul_of_nonneg_left (le_abs_self (k - l)) (sub_nonneg.2 b.2), mul_nonneg b.1 (abs_nonneg (k - l))]

theorem NearSectionPair.IsBoxed.exists_follows [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {Q y} (h : T.IsBoxed L θ μ Q y) (u0 : 0 ≤ u) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ s : ℝ, N ≤ s → ∀ᶠ p in atTop, T.Follows L Q T.ι y θ m u (p, s) (p * μ) (p * (2 * |θ.2 - μ| + ε)) := by
  have μ0 := h.bal.pos; have θ0 : 0 ≤ θ.1 ∧ 0 ≤ θ.2 := h.nonneg
  have near {f : ℝ → ℝ} {b} (c : ContinuousAt f 0) (l : f 0 < b) : ∀ᶠ x in atTop, f x⁻¹ < b := (c.tendsto.comp tendsto_inv_atTop_zero).eventually_lt_const l
  obtain ⟨c, one, c0, high⟩ := ((near (b := 2 * |θ.2 - μ| + ε) (f := fun x => θ.2 - (μ⁻¹ + x)⁻¹ + |θ.2 - (μ⁻¹ + x)⁻¹| + |(μ⁻¹ + x)⁻¹ - μ|) (by fun_prop (disch := positivity))
    (by simp; linarith [le_abs_self (θ.2 - μ)])).and ((eventually_gt_atTop 0).and (eventually_ge_atTop u.2))).exists
  generalize eκ : (μ⁻¹ + c⁻¹)⁻¹ = κ at one
  obtain ⟨N, two, N0⟩ := ((tendsto_natCast_atTop_atTop.eventually (near (b := 2 * |θ.2 - μ| + ε) (f := fun x => θ.2 - κ + |c * x + θ.2 - κ| + |u.2| * x + |κ - μ|) (by fun_prop)
    (by simpa using one))).and (eventually_gt_atTop 0)).exists
  refine ⟨N ⊔ ⌈c + N * θ.2⌉₊, fun m more s large => ?_⟩
  replace large : c + N * θ.2 ≤ s := (Nat.le_ceil _).trans ((Nat.cast_le.2 le_sup_right).trans large)
  filter_upwards [near (b := 2 * |θ.2 - μ| + ε) (f := fun x => letI k := (1 - N * θ.1 * x) * κ
    θ.2 + θ.1 * (s - θ.2) * x - k + |c * (N : ℝ)⁻¹ + θ.2 - k| + |u.2 + u.1 * (c + N * θ.2 - u.2) * x| * (N : ℝ)⁻¹ + |k - μ|) (by fun_prop) (by simpa using two),
    eventually_gt_atTop (N * θ.1), eventually_ge_atTop u.1] with p three long wide α β β' _ _ _ z z' π π' r mz mz' proj proj' lim
  have pad {β β' : Type} [Fintype β] [Fintype β'] (a : Matrix α β Y.flat.Fn) (b : Matrix α β' _) : Mx.rk a ≤ Mx.rk (a.fromCols b) ∧ Mx.rk b ≤ Mx.rk (a.fromCols b) :=
    ⟨Mx.rk_submatrix_le (a.fromCols b) id .inl, Mx.rk_submatrix_le (a.fromCols b) id .inr⟩
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  have a := le_mul_of_one_le_left θ0.1 N1; have b := le_mul_of_one_le_left θ0.2 N1; have p0 : 0 < p := by linarith
  have key := h.abs_le (z := (cond · (z.fromCols 0) (Matrix.fromCols 0 z'))) (π := (cond · π π')) (a := (p - N * θ.1, c)) (w := (p, c + N * θ.2)) (v := (p, s)) (u := u) (m := m)
    (by simp [mz, mz']) (Bool.rec ⟨(Matrix.mul_fromCols ..).trans (congrArg₂ _ (Matrix.mul_zero _) proj'.1), proj'.2.trans (pad ..).2⟩
      ⟨(Matrix.mul_fromCols ..).trans (congrArg₂ _ proj.1 (Matrix.mul_zero _)), proj.2.trans (pad ..).1⟩) lim (sub_pos.2 long) c0 u0 N0
    ⟨by simp [Prod.le_def], ⟨wide, by dsimp; linarith⟩, ⟨le_rfl, large⟩, le_sup_left.trans more⟩
  beta_reduce at key
  rw [show T.reduced L (Y.steady y) θ m (cond true (z.fromCols 0) (Matrix.fromCols 0 z')) u (p, s) = T.reduced L (Y.steady y) θ m z u (p, s) from
      congrArg (Submodule.comap _ · ⊔ _) (Degrees.range_pad z).1,
    show T.reduced L (Y.steady y) θ m (cond false (z.fromCols 0) (Matrix.fromCols 0 z')) u (p, s) = T.reduced L (Y.steady y) θ m z' u (p, s) from
      congrArg (Submodule.comap _ · ⊔ _) (Degrees.range_pad z').2] at key
  have mem : r ∈ Set.Icc 0 (card α : ℝ) := isClosed_Icc.mem_of_tendsto lim (.of_forall fun _ => ⟨by positivity,
    (ENNReal.toReal_le_of_le_ofReal (Mx.rk_nonneg _) ((Rk.anti_right bot_le).trans (Mx.Rk_img _).le)).trans (Mx.rk_le_rows _)⟩)
  refine near_of (Nat.cast_nonneg _) mem ⟨Mx.rk_nonneg z', Mx.rk_le_rows z'⟩ (pad 0 z').2 (inv_pos.2 (weight_pos μ0 (sub_pos.2 long) c0)).le key
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left three.le p0.le))
  have scale (x) : p * |x| = |p * x| := by rw [abs_mul, abs_of_pos p0]
  rw [show (weight μ (p - N * θ.1, c))⁻¹ = (p - N * θ.1) * κ by have := sub_pos.2 long; rw [← eκ, weight]; field_simp,
    area_of (by constructor <;> dsimp <;> linarith), area_of (by constructor <;> dsimp <;> linarith), area_of (by constructor <;> dsimp <;> linarith),
    area_of (by constructor <;> dsimp <;> linarith), mul_add p _ |_|, mul_add p _ (|_| * _), mul_add p _ |_|, ← mul_assoc p |_|, scale, scale, scale, div_eq_mul_inv |_|]
  refine congrArg₂ (· + |·|) (congrArg₂ (· + |·| * (N : ℝ)⁻¹) (congrArg₂ (· + |·|) ?_ ?_) ?_) ?_ <;> (try dsimp) <;> field_simp <;> ring

end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [Closed.IsCover F] {𝓣 : F.Two} {S : Set (Op F.lin)} {P : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] {W : Counted P}
  {H : Marked F W} {B : Diagonal.Base 𝓣 S} {A : W.Atlas} {χ : W.E} {x : ℕ → InvertibleMatrixClass F.Sq} {L₂ Ω : Lin} [World L₂] [Sheaves L₂] [Places L₂] [Tensor Ω] [Complete Ω] [Products Ω]
  {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {hosts : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {z : Zone (Weil L) G} {ρ : (hosts.banded z).ring →+* Op Ω} {μ ε : ℝ} {u θ : ℝ × ℝ}

theorem ofAuto_mul_inv (a : Auto Ω) : ofMap a.1 * ofMap a⁻¹.1 = 1 := by rw [← map_mul, a.mul_inv, map_one]

theorem isUnit_ofAuto (a : Auto Ω) : IsUnit (ofMap a.1) := .of_mul_eq_one _ (ofAuto_mul_inv a)

theorem _root_.FormsAsCovers.Summit.Prime.ContainsCurveConstants.Kills.rep (h : hosts.Kills ρ x) (pos : 0 < ε) : ∀ᶠ i in atTop, ∀ b, matrixClass b = x i → ∃ q g h : (hosts.banded z).ring,
    ofFEmb (turned F σ) (ofMap b.1) * g = h ∧ q * g - h = 1 ∧ ‖ρ h‖ ≤ ε := (h ε pos).mono fun i ⟨a, same, q, g, h, e, one, small⟩ b other => by
  obtain ⟨π, eq⟩ := matrixClass_eq_iff.1 (same.trans other.symm)
  obtain ⟨_, ⟨o, rfl⟩, -, conj⟩ := Serves.out (K := Op k.lin) π ∅ (fun _ => ofFEmb (turned F σ) (ofMap a.1)) Set.countable_empty nofun
  let θ := o.map ((emb (Op k.lin) (Op Ω)).toRingHom.codRestrict (hosts.banded z).ring fun a => hosts.fast_mem (SubField.sup_left ((Volume.const_iff k).2 ⟨a, rfl⟩))).toMonoidHom
  replace conj : θ.1.1 * ofFEmb (turned F σ) (ofMap a.1) = ofFEmb (turned F σ) (ofMap b.1) * θ.1.1 :=
    (conj 0).trans (congrArg (· * _) ((map_smul ..).symm.trans (congrArg _ (Op.graph_inj.1 (by
      rw [Op.graph_smul, Volume.graph_ofMap, Volume.graph_ofMap, eq])))))
  refine ⟨θ * q * θ⁻¹.1, θ * g * θ⁻¹.1, θ * h * θ⁻¹.1, by simp only [Subring.coe_mul, ← mul_assoc, ← conj, ← e], ?_, ?_⟩
  · simpa [mul_sub, sub_mul, mul_assoc] using congrArg (θ.1 * · * θ⁻¹.1) one
  · rw [map_mul, map_mul]; exact ((Laurent.rank_mul_le_left ..).trans (Laurent.rank_mul_le_right ..)).trans small

variable (H A χ x) in
def Absorbs : Prop := ∃ n, χ ∈ (A.piece n).V ∧ ∀ Y : A.model.Over, Tendsto (fun i => Y.embed (Y.change.hom (H.hom (ofMap (x i).rep.1)))) Variety.late (Y.nearby (W.val · χ))

omit [Closed.IsCover F] in
theorem Absorbs.hasMatrices {H₀ : W.Holds 𝓣} {t} (h : Absorbs (marked H₀) A χ x) (scales : H.Scales H₀ t) (fixes : ∀ s, Fixes B s) :
    HasMatrices H B A χ fun i => ofFEmb (F.flows (-.log (t 0)) (-.log (t 1))) (ofMap (x i).rep.1) :=
  ⟨fun i => IsUnit.map _ (isUnit_ofAuto _), fun _ => fixes _, fun _ _ Y => (h.choose_spec.2 Y).congr fun i => congrArg (Y.embed <| Y.change.hom ·) <|
    .symm ((scales.hom _).trans (congrArg H₀.hom (Op.graph_inj.1 (by generalize ofMap (x i).rep.1 = a; simp))))⟩

set_option maxHeartbeats 800000 in
theorem IsBase.isBoxed (h : IsBase H B A) (fixes : ∀ s, Fixes B s) (bal : hosts.Balances ρ B μ) (μ0 : 0 < μ) (kills : hosts.Kills ρ x) {H₀ : W.Holds 𝓣} {t}
    (scales : H.Scales H₀ t) (absorbs : Absorbs (marked H₀) A χ x)
    {P' : Type} [Divisors P'] {d'} {X : Model P' d'} {pull} {f : A.model.Lower X pull} {Y : X.Over} (U : ConstantCompositum (toFn H f Y)) (𝒪 : Order Y.C U.F) {ψ}
    (guest : IsLegSwappedEmbedding U.change k σ t ψ) {K : (convex P).Convex} (dom : ∀ v, poles H v ∈ Deg K) (big : A.model.IsBig K) {E : (f.under Y).Sheaf K} {r}
    (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (fair : HasSectionRanks E r) (size : ∀ {v}, 0 ≤ v → r * A.model.vol (poles H v) = area v) (flat : Flat fun _ => E.M)
    {y : Subring.center (f.under Y).Ring} (unit : IsUnit y) {D : P → ℝ} (sec : y.1 ∈ (f.under Y).all.sec (poles H θ - D)) (θ0 : 0 ≤ θ)
    (le : ∀ p, 0 ≤ D p ∧ -W.val p χ ≤ D p) (Λ : (thin U.change B).Layout) : (h.baseComparison U Λ dom).IsBoxed flat θ (μ / t 1) (guest.boxed ρ) y := by
  obtain ⟨line, even⟩ := (h.lowPencils U Λ dom).isLine flat big h.big tidy fair size
  obtain ⟨⟨R⟩, n, mem, -⟩ := And.intro (line.nonempty_trivial 𝒪) absorbs
  replace bal := (guest.isBalanced ρ bal μ0).pads (div_pos μ0 (mod_cast guest.pos 1)) Λ
  have low := (f.under Y).sec_le (sub_le_self _ (le · |>.1)) sec
  have sub : Λ.A ∪ Λ.B ⊆ (h.baseComparison U Λ dom).reserved := Set.subset_union_left
  refine ⟨⟨R, fun Z jets δ p => ?_⟩, even, mem_of_generates U.generates (Exchange.const_mem_fixedElements sub)
    (fun s g => Exchange.smul_mem_fixedElements g (fixes s U.change Λ sub)) (fun _ => Exchange.inv_mem_fixedElements sub) Exchange.isClosed_fixedElements, h.big, bal, unit, θ0, low⟩
  have mats := h.lowMatrices U Λ dom R even (absorbs.hasMatrices scales fixes) mem
  obtain ⟨i, terms, mono⟩ := mats (Nat.hyperfilter_le_atTop (kills.rep p))
  obtain ⟨ν, poly, rfl⟩ := mono.jets_eq (T := h.baseComparison U Λ dom) even h.big ⟨θ0, le_rfl⟩
    ((f.under Y).sec_le (fun p => show poles H θ p - D p ≤ W.val p χ + poles H θ p by linarith [le p]) sec) low jets
  refine ⟨fun q => QuaternionForms.move (h.baseComparison U Λ dom).free (U.hom (ofFEmb (F.flows (-.log (t 0)) (-.log (t 1))) (ofMap (x (i q)).rep.1))), fun q => ?_, fun v ξ m => ⟨_, bal.mem_vecs (poly m), by rw [mul_smul, move_mk₃]⟩⟩
  obtain ⟨_, _, _, e, one, small⟩ := terms q _ (InvertibleMatrixClass.matrixClass_rep _)
  exact Boxed.Vanishes.move (guest.vanishes ρ ((congrArg (· * _) ((guest.same _).trans (Op.graph_inj.1 (by generalize ofMap (x (i q)).rep.1 = a; simp)))).trans e) one small) _

end FormsAsCovers.Summit.Prime.Yoneda
