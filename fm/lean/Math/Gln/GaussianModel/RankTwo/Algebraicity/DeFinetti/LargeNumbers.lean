import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Module
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.TensorPowers
import Gln.GaussianModel.MaassForms.RichFields.Stack

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Finset Filter Topology Surf
open Remote.Good (chance exists_event)
open scoped RealInnerProductSpace

theorem exists_test {L : Lin} [Tensor L] (P : Spins) {d n : ℕ} (l : d ≤ n) (Z : L.Sub Unit) : ∃ Z', On (P.sites (Set.Ici n))ᶜ Z' ∧
    ∀ {M : Lin} [Tensor M] [Complete M] (f : SitedFieldEmbedding L M) {ρ}, IsState (P.sites {0}) ρ → (P.statePower ρ n).meanOn (f Z') = (P.statePower ρ d).meanOn (f Z) := by
  obtain ⟨S, s, o⟩ := exists_on Z
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint (P.countable_sites (.Iio d)) s (P.countable_sites (.Ici d)) (P.disjoint_sites (by simp))
  replace o := On.compl (On.image o g) off
  refine ⟨_, P.off_mono o, fun f ρ h => ?_⟩
  rw [← pair_ind, P.pair_statePower h ⟨(isLat_class _).ind (f.on o), _, _, Shadow.lawSupportedIn_ind _⟩ l, pair_ind, f.map_perm,
    Shadow.meanOn_perm (P.isState_statePower h d).on fix]

theorem exists_stack {K N L : Lin} [Tensor K] [Tensor N] [Tensor L] [Complete K] [Complete N] [Complete L] [IsRich K] {j : SitedFieldEmbedding K N} {d : SitedFieldEmbedding K L}
    {φ : SitedFieldEmbedding N (MatrixExtension L)} (h : ∀ X : K.Sub Unit, φ (j X) = MatrixExtension.scalar L (d X)) {y : RankOneConstantFlag N} (w : IsWeight y) {S : Set Site} (s : S.Countable) :
    ∃ X, ∃ c > 0, (∀ Z, On S Z → (img φ.toEmb y).meanOn Z = c * rk (φ X ⊓ Z)) ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (σ : SitedFieldEmbedding N Ω) Z, On S Z → (img σ.toEmb y).meanOn Z = c * rk (σ X ⊓ Z) := by
  obtain ⟨c, c0, sc⟩ := w.exists_pos
  obtain ⟨U, -, n, o⟩ := Shadow.exists_countable fun t => on_univ ((c⁻¹ • y) t)
  obtain ⟨u, T, w, -, -, dj, ou⟩ := (rich_top (Ω := K)).packings.exists_isUniform (s.union n)
  replace o t : On (S ∪ U) _ := On.inr (o t)
  have X := Label.hasIntegral_flag (u := u.image j.toEmb) fun t V => On.indep (o t) (j.on (ou V)) dj
  have key {Ω : Lin} [Tensor Ω] [Complete Ω] (σ : Emb N Ω) Z a b := ((w.image j.toEmb).image σ).rk_inf_eq_meanOn (y := img σ (c⁻¹ • y)) (Z := Z) (X.of_emb σ a)
    (.map _ (by simpa [c0.ne'] using lawSupportedIn_smul sc (inv_pos.2 c0).le)) b
  simp only [img, Flag.map_smul, meanOn_smul (inv_pos.2 c0).le, eq_inv_mul_iff_mul_eq₀ c0.ne'] at key
  refine ⟨_, c, c0, fun Z z => ?_, fun σ Z z => (key σ.toEmb Z (fun t V => On.indep (σ.on (o t)) (σ.on (j.on (ou V))) dj)
    fun V => On.indep (On.inl z) (σ.on (j.on (ou V))) dj).symm⟩
  have i {A : (MatrixExtension L).Sub Unit} (a : On (S ∪ U) A) V : Indep (MatrixExtension.down A) (MatrixExtension.down (φ (j (u V)))) := by
    obtain ⟨R, -, l, a⟩ := MatrixExtension.on_down a
    rw [h, MatrixExtension.scalar_apply, MatrixExtension.down_up]
    exact On.indep a (MatrixExtension.on_shift _ (d.on (ou V))) (Set.disjoint_image_right.2 (dj.mono_left l))
  rw [← MatrixExtension.down.rk_eq, Hom.map_inf, ← (Map.isEmb_ofEmb MatrixExtension.down).meanOn]
  exact (key (MatrixExtension.down.comp φ.toEmb) _ (fun t => i (φ.on (o t))) (i (On.inl z))).symm

variable {K F C M : Ground} {e : K.Hom F} {i : K.Hom C} {τ : C.Hom M} {j : F.Hom M} {D : M.S.Prim} {E : C.S.Prim}
  {Ω : Lin} [Tensor Ω] [Complete Ω] {f : SitedFieldEmbedding F.k Ω} {Y : Ω.Sub Unit}

theorem square (τ : C.Hom M) {I : Type} (𝒰 : Ultrafilter I) : (τ.upow 𝒰).comp (C.diag 𝒰) = (M.diag 𝒰).comp τ := Ground.Hom.ext (by simp)

theorem square_prim (τ : C.Hom M) {I : Type} (𝒰 : Ultrafilter I) (E) : (τ.upow 𝒰).prim ((C.diag 𝒰).prim E) = (M.diag 𝒰).prim (τ.prim E) := by
  rw [← Ground.Hom.prim_comp, square, Ground.Hom.prim_comp]

variable (τ D E) in
structure Component : Prop where
  closed : IsClosure (⊤ : SubField C.k) ⊤
  isTrue : IsTrue D
  orth (V) : ⟪τ.prim V, D - τ.prim E⟫ = 0

local notation "𝒱" => hyperfilter ℕ

theorem exists_state [BlindUltrapowerModulePoints] (comm : τ.comp i = j.comp e) (cmp : Component (τ.upow 𝒱) ((M.diag 𝒱).prim D) ((C.diag 𝒱).prim E))
    (h : Averaged e.emb f Y) (big : 1 / 2 ≤ rk Y) :
    ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (ℕ × F.k.Sub Unit)), ∀ δ > 0, ∀ ε > 0,
      ∃ (Q : Residue τ) (ρ : RankOneConstantFlag Q.N.k), Q.BlindNearClassesOrthogonal (D - τ.prim E) ∧ IsState (P.sites {0}) ρ ∧ (∀ t, ρ t = ⊥ ∨ ρ (t / (1 + δ)) = ⊤) ∧ ∀ t ∈ tests,
        (P.statePower (state (1 + δ * rk Y)⁻¹ δ (ind Y)) t.1).meanOn (f t.2) - ε ≤ (P.statePower (img Q.near.emb.toEmb ρ) t.1).meanOn (Q.far.emb (j.emb t.2)) := by
  classical
  obtain ⟨S, s, h⟩ := h; obtain ⟨T, t, o⟩ := exists_on Y
  refine ⟨_, s.union t, fun P l tests δ δ0 ε ε0 => ?_⟩
  replace o := On.mono (On.inr o) l
  have a0 : 0 < (1 + δ * rk Y)⁻¹ := by positivity
  have sum : (1 + δ * rk Y)⁻¹ * (1 + δ * rk Y) = 1 := inv_mul_cancel₀ (by positivity)
  generalize (1 + δ * rk Y)⁻¹ = a at *
  have y := isState_state o a0 δ0 sum
  obtain ⟨d, deg⟩ := Finite.exists_le fun t : tests => t.1.1
  choose Z oZ same using fun t => exists_test P (deg t) t.1.2
  obtain ⟨π, π0, h⟩ := h P (Set.subset_union_left.trans l) ({range d} ×ˢ range (d + 1) ×ˢ univ.image Z) (ε / 2 / (a ^ d * (1 + δ) ^ d)) (by positivity)
  obtain ⟨N, W, oW, event⟩ := exists_event oZ (fun t => (P.statePower (state a δ (ind Y)) d).meanOn (f (Z t)) - ε / 2) one_pos (half_pos ε0) (half_pos (half_pos π0))
  simp only [one_pow, mul_one] at event
  choose u th le using fun m => h m {W}
  obtain ⟨v, th, lim⟩ := exists_thresholds (u := fun m A k => img i.emb.toEmb (u m A k)) τ.emb fun m =>
    ⟨fun k t l => i.emb.on ((th m).on k t l), fun k l => ((th m).scoresIn k l).map _, fun k l => ((Map.isEmb_ofEmb _).mean _).trans ((th m).mean k l),
      fun k l => Flag.map_mono _ ((th m).le_insert k l), fun k l => Flag.map_mono _ ((th m).insert_le k l), fun k t f l => by simp [← (th m).symm k t f l]⟩
  obtain ⟨σ, sys, ge⟩ := exists_system (τ.emb.upow _) th a0 δ0 sum big (rk_le_one Y)
  obtain ⟨Θ, p, off, old⟩ := exists_swap sys
  obtain ⟨B, _, ρ, I, 𝒰, _, A, const, st, ratio, l⟩ := exists_module (θ := π * (1 / 2)) sys p off old (by positivity) (by positivity)
      ((udiag 𝒱 _).on (j.emb.on oW)) fun n l => by
    refine le_trans (ge_of_tendsto (tendsto_finsetSum _ fun k _ => (lim ..).const_mul _) ?_) (ge ..)
    filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with m big
    refine (le m _ (range_mono big) W (by simp) (a ^ #(range n) * weight δ ·) _ (fun k => by have := weight_pos δ0 k; dsimp; positivity) fun L X o r k => ?_).trans_eq
      (sum_congr rfl fun k _ => ?_)
    · have x := isState_state o a0 δ0 (r ▸ sum)
      rw [card_range, ← meanOn_statePower x a0 δ0, ← pair_ind, P.pair_statePower x ⟨(isLat_class _).ind (L.j.on oW), _, _, Shadow.lawSupportedIn_ind _⟩ l, pair_ind]
      refine ((event L.j.toPoint x.bounded x.on x.mean).1 fun t => ?_).le
      rw [chance, meanOn_statePower x a0 δ0, meanOn_statePower y a0 δ0]
      refine le_trans (Eq.le ?_) (sum_le_sum fun b m => mul_le_mul_of_nonneg_left (k (range d, b, Z t) (by simp only [mem_product, mem_singleton, m, mem_image_of_mem Z (mem_univ t), and_self]))
        (by have := weight_pos δ0 b; positivity))
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_weight]; congr 1; field_simp
    rw [← (Map.isEmb_ofEmb j.emb.toEmb).meanOn]; congr 2
    exact GaussianFoundations.Flag.ext fun t => congrArg (·.emb (u m (range n) k t)) comm.symm
  obtain ⟨U, c, oW⟩ := exists_on (udiag 𝒱 _ (j.emb W))
  obtain ⟨X, c, c0, mod, point⟩ := exists_stack (j := B.j) (d := (udiag 𝒰 _).comp (τ.emb.upow 𝒱)) (φ := (MatrixExtension.map ((τ.emb.upow 𝒱).upow 𝒰)).comp A)
    (fun X => by simp [show A (B.j X) = _ from fEmb_congr const X]) (P.isWeight_statePower st.bounded N) c
  rw [mod _ (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ oW))] at l
  obtain ⟨Ω', near, far, comm, blind, l⟩ := BlindUltrapowerModulePoints.out (τ.upow 𝒱) ((C.upow 𝒱).toMap B.j) 𝒰 A X (udiag 𝒱 _ (j.emb W)) (θ := π / 2 / 2 / c)
    cmp.closed cmp.isTrue cmp.orth const ((div_lt_iff₀' c0).2 (lt_of_lt_of_le (by linarith) l))
  refine ⟨⟨_, Ω', ((C.upow 𝒱).toMap B.j).comp (C.diag 𝒱), near, far.comp (M.diag 𝒱), (congrArg (·.comp (C.diag 𝒱)) comm).trans (congrArg far.comp (square τ 𝒱))⟩,
    ρ, fun V => .trans (congrArg _ ?_) (blind V), st, fun t => by convert ratio t using 3; field_simp, fun t m => ?_⟩
  · simp only [Ground.Hom.prim_comp, map_sub]; rw [square_prim]
  have st' : IsState (P.sites {0}) (img near.emb.toEmb ρ) := ⟨fun t => near.emb.on (st.on t), IsWeight.map st.bounded _, ((Map.isEmb_ofEmb _).mean _).trans st.mean⟩
  rw [div_le_iff₀' c0, ← point near.emb _ (far.emb.on oW), P.img_statePower st.bounded] at l
  let g := (far.emb.comp (udiag 𝒱 _)).comp j.emb
  refine le_trans ?_ (((event g.toPoint st'.bounded st'.on st'.mean).2 l ⟨t, m⟩).trans_eq (same _ g st'))
  rw [same _ f y]; linarith

end RankTwoForms.Algebraicity₂.DeFinettiTheory
