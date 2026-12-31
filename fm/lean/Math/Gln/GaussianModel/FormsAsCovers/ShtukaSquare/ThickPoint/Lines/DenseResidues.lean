import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.ResiduePermutation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss RankTwoForms.Planes
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar on_redAt rk_inf_pow_redAt redAt_sup_iff redAt_inf_pow)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R ε δ c Λ : ℝ}
  {p : Nat.Primes} {A N : (Sht (matrices L) n).Sub ι} {f f' : FarPoint n → L.Sub ι} {T : Set Site} {K : L.Sub Unit}

section
variable (d : Depth (matrices L) p) {U V W : L.Sub ι} (off : On Tᶜ K)
include off

theorem corank_sup_red_pow {X} (o : On T X) : Gauss.corank₃ (X ⊔ (d.red K).pow ι) = Gauss.corank₃ K * Gauss.corank₃ X := by
  rw [Gauss.corank₃, Gauss.corank₃, Gauss.corank₃, Gauss.rk_sup_eq, rk_inf_pow_redAt o off, rk_pow, Spec.rk_eq]; simp; ring

theorem excess_sup_pow_eq_corank_mul (u : On T U) (v : On T V) : exc (d.red U) (d.red V ⊔ (d.red K).pow ι) = Gauss.corank₃ K * exc (d.red U) (d.red V) := by
  have a := corank_sup_red_pow d off (on_redAt v); have b := corank_sup_red_pow d off (Class.sup _ (on_redAt u) (on_redAt v))
  generalize Gauss.corank₃ K = q at a b
  simp only [Gauss.corank₃, exc, sup_assoc, Depth.red] at a b ⊢; linarith

theorem excess_pow_sup_le_dist_add (u : On T U) (v : On T V) (X) : exc (d.red U) ((d.red K).pow ι ⊔ X) ≤ Gauss.corank₃ K * dist U V + exc (d.red V) ((d.red K).pow ι ⊔ X) := by
  have := Gauss.corank_nonneg₃ K
  grw [excess_triangle₄ _ (d.red V ⊔ (d.red K).pow ι), excess_sup_pow_eq_corank_mul d off u v, Spec.excess_spec_le, excess_le_dist₂ U]; simp [exc, sup_assoc]

theorem miss_eq (u : On T U) (X) : d.miss (U ⊔ K.pow ι) X = Gauss.corank₃ (d.red U ⊔ ((d.red K).pow ι ⊔ d.red X)) := by
  have e : d.red (U ⊔ K.pow ι) = d.red U ⊔ d.red (K.pow ι) := redAt_sup_iff.2 (by rw [redAt_inf_pow (by sites), Lax.map_pow])
  rw [Depth.miss, e, Lax.map_pow, sup_assoc]

theorem miss_move (u : On T U) (v : On T V) (X) : d.miss (U ⊔ K.pow ι) X ≤ d.miss (V ⊔ K.pow ι) X + Gauss.corank₃ K * dist U V := by
  have := excess_pow_sup_le_dist_add d off v u (d.red U ⊔ d.red X)
  rw [excess_eq_zero₂.2 (show d.red U ≤ _ by order), dist_comm, exc] at this
  rw [miss_eq d off u, miss_eq d off v, sup_left_comm (d.red U)]
  generalize Gauss.corank₃ K = q at this
  simp only [Gauss.corank₃]; linarith [rk_mono (show d.red V ⊔ ((d.red K).pow ι ⊔ d.red X) ≤ d.red V ⊔ ((d.red K).pow ι ⊔ (d.red U ⊔ d.red X)) by order)]

theorem miss_step (u : On T U) (v : On T V) (w : On T W) (X) : d.miss (V ⊔ K.pow ι) X + exc (d.red W) ((d.red K).pow ι ⊔ d.red X) ≤
    exc (d.red U) ((d.red K).pow ι ⊔ d.red X) + Gauss.corank₃ K * (Gauss.corank₃ V - exc (d.red U) (d.red V) + exc (d.red W) (d.red V) + exc (d.red W) (d.red U)) := by
  have a := corank_sup_red_pow d off (Class.sup _ (on_redAt u) (on_redAt v))
  have r := d.red.rk_eq V
  rw [miss_eq d off v, mul_add, mul_add, ← excess_sup_pow_eq_corank_mul d off w v, ← excess_sup_pow_eq_corank_mul d off w u]
  change Gauss.corank₃ (d.red U ⊔ d.red V ⊔ _) = _ * Gauss.corank₃ (d.red U ⊔ d.red V) at a
  generalize Gauss.corank₃ K = q, d.red U = U', d.red V = V', d.red W = W', (d.red K).pow ι = K', d.red X = X' at a r
  have b := excess_triangle₄ W' ((V' ⊔ (K' ⊔ X')) ⊓ (U' ⊔ (K' ⊔ X'))) (K' ⊔ X')
  grw [excess_inf_le₂ W', excess_mono₃ le_rfl (show V' ⊔ K' ≤ V' ⊔ (K' ⊔ X') by order), excess_mono₃ le_rfl (show U' ⊔ K' ≤ U' ⊔ (K' ⊔ X') by order)] at b
  rw [show exc ((V' ⊔ (K' ⊔ X')) ⊓ (U' ⊔ (K' ⊔ X'))) (K' ⊔ X') = rk ((V' ⊔ (K' ⊔ X')) ⊓ (U' ⊔ (K' ⊔ X'))) - rk (K' ⊔ X') by
    rw [exc, sup_eq_left.2 (le_inf le_sup_right le_sup_right)]] at b
  simp only [Gauss.corank₃, exc, ← r] at a b ⊢
  linarith [Gauss.rk_sup_eq (V' ⊔ (K' ⊔ X')) (U' ⊔ (K' ⊔ X')), rk_mono (show U' ⊔ V' ⊔ K' ≤ V' ⊔ (K' ⊔ X') ⊔ (U' ⊔ (K' ⊔ X')) by order)]

end

variable (σ β γ C R) in
theorem exists_sites (v : Sht.HasValues A f) : ∃ T : Set Site, T.Countable ∧ ∀ᶠ b in batchFilter L σ β γ C R, ∀ x, On T (frob L b.scale (f (b.S.Y.point x))) := by
  choose T count on using fun x : ℕ × (Fin n → Qbar) => exists_on (f ⟨γ * shrink n x.1, x.2⟩)
  refine ⟨_, Set.countable_iUnion count, (eventually_stages.2 (stages_side (P := fun X => ∃ k : ℕ, k = X) (by simp))).mono fun b ⟨k, e⟩ x => (frob L _).toPPoint.on (v.mem _) ?_⟩
  rw [Gauss.Cycle.point, b.S.lattice, ← e]; exact On.mono (on (k, _)) (Set.subset_iUnion ..)

theorem exists_translate (lin : γ ∈ linearGL n) (m : Dense.legFunctions _ n N) (p : 0 < Λ) (c0 : 0 < c) (many : ∀ X, Dense.legFunctions _ n X → exc N X ≤ Λ → 1 - c ≤ exc X A)
    {P} (l : exc N P < c * Λ) : ∃ δ, 1 - 2 * c ≤ exc P (Sht.act _ (γ * resGL n (RamanujanBound.Cusp.global δ) * γ⁻¹) A) := by
  by_contra! no
  have sq := Dense.SquareField.isSquare (L := L) (n := n)
  have k := Dense.legFunctions_act m γ⁻¹
  have few := Dense.exc_point_le_of_orbit (fun _ m => sq.same m) (C := Sht.act _ γ⁻¹ P) (A := Sht.act _ γ⁻¹ A) fun δ => le_of_eq_of_le (by
    rw [← (Sht.act (matrices L) γ).excess_hom_eq, ← Sht.act_act _ (mul_mem lin (restrictScalarsGL_mem ..)) (inv_mem lin), ← Sht.act_act _ lin (restrictScalarsGL_mem ..)]; simp) (no δ).le
  have low : Λ * (1 - c) ≤ rawHull (Dense.legFunctions _ n) Λ (Sht.act _ γ⁻¹ N) (Sht.act _ γ⁻¹ A) := le_rawHull fun X x => by
    have := many _ (Dense.legFunctions_act x γ)
    rw [← (Sht.act (matrices L) γ).excess_hom_eq, ← (Sht.act (matrices L) γ).excess_hom_eq X]; simp only [Sht.act_act_inv]
    obtain l | l := le_total (exc N (Sht.act _ γ X)) Λ
    exacts [by nlinarith [this l, exc_nonneg N (Sht.act _ γ X)], by nlinarith [exc_nonneg (Sht.act _ γ X) A]]
  grw [← sq.rawHull_eq p.le k, rawHull_le p.le (SitedFieldEmbedding.range_self _ (Sht.act _ γ⁻¹ P)), few, sq.same k, Emb.excess_hom_eq, Emb.excess_hom_eq] at low
  linarith

theorem exists_dense (card : Fintype.card σ + 1 = frank n) (lin : γ ∈ linearGL n) (m : Dense.legFunctions _ n N) (one : Gauss.corank₃ A = 1) (p : 0 < Λ) (c0 : 0 < c)
    (many : ∀ X, Dense.legFunctions _ n X → exc N X ≤ Λ → 1 - c ≤ exc X A) (v : Sht.HasValues A f) (v' : Sht.HasValues N f') (θ) :
    ∃ T : Set Site, T.Countable ∧ ∀ᶠ b in batchFilter L σ β γ C R, ∀ K : L.Sub Unit, On Tᶜ K → ∀ X ω₀, 𝔼 ω, (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X ≤
      9 * c * Gauss.corank₃ K + exc ((b.v.depth θ).red (b.value f' ω₀)) (((b.v.depth θ).red K).pow ι ⊔ (b.v.depth θ).red X) / (c * Λ) := by
  let G (f : FarPoint n → L.Sub ι) (b : Batch L σ β γ C R) (K : L.Sub Unit) (X) := 𝔼 ω, exc ((b.v.depth θ).red (b.read f ω)) (((b.v.depth θ).red K).pow ι ⊔ (b.v.depth θ).red X)
  have key (J : ℕ) (l : J < c * Λ + 1) : ∃ P g, Sht.HasValues P g ∧ exc N P ≤ J ∧ ∃ T : Set Site, T.Countable ∧ ∀ᶠ b in batchFilter L σ β γ C R, ∀ K, On Tᶜ K → ∀ X,
      J * 𝔼 ω, (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X + G g b K X ≤ G f' b K X + J * (8 * c * Gauss.corank₃ K) := by
    induction J with
    | zero => exact ⟨N, f', v', by simp, ∅, by simp⟩
    | succ J ih =>
    push_cast at l ⊢
    obtain ⟨P, g, u, small, T, count, ih⟩ := ih (by linarith)
    obtain ⟨δ, big⟩ := exists_translate lin m p c0 many (P := P) (by linarith)
    obtain ⟨M, det, mim⟩ := exists_mimics lin δ
    generalize γ * _ * γ⁻¹ = h at big mim
    have w := hasValues_val (P ⊓ Sht.act _ h A)
    generalize val (P ⊓ _) = g' at w
    obtain ⟨T₁, c₁, o₁⟩ := exists_sites σ β γ C R u; obtain ⟨T₂, c₂, o₂⟩ := exists_sites σ β γ C R v; obtain ⟨T₃, c₃, o₃⟩ := exists_sites σ β γ C R w
    refine ⟨_, _, w, (excess_inf_le₂ ..).trans (add_le_add small ((excess_mono₃ le_top le_rfl).trans_eq (by rwa [← Gauss.corank_eq_exc_top, Gauss.corank₃, Emb.rk_eq]))), _, count.union (c₁.union (c₂.union c₃)), ?_⟩
    filter_upwards [ih, o₁, o₂, o₃, eventually_turn card u v M h θ c0, eventually_turn card w v M h θ c0, eventually_turn card w u 1 1 θ c0, eventually_lift card (eventually_rk v c0),
      eventually_stages.2 (stages_prime.eventually ((eventually_unit det).and (tendsto_prime.eventually_ge_atTop (Nat.card ι / c))))] with b ih o₁ o₂ o₃ x y z rank ⟨unit, large⟩ K off X
    replace mim := b.S.lattice ▸ mim b.S.X
    obtain ⟨τ, few⟩ := exists_permutation_defect_le_inv_prime card _ mim unit
    replace few : Nat.card ι * disagreementProportion M b.S.Y τ ≤ c := by grw [few, mul_one_div]; exact (div_le_comm₀ c0 (mod_cast b.S.p.2.pos)).1 large
    replace x := x mim τ; replace y := y mim τ; replace z := z (mimics_one _) 1
    simp only [permutation_defect_one, Sht.act_one, excess_eq_zero₂.2 inf_le_left, excess_eq_zero₂.2 inf_le_right, sub_zero, abs_of_nonneg (exc_nonneg ..), Equiv.Perm.one_apply] at y z
    replace x := (expect_le_expect fun _ _ => neg_le_abs _).trans x
    have r (ω) : Gauss.corank₃ (b.read f ω) ≤ 1 + c := by have : -c ≤ rk (b.read f ω) - rk A := neg_le_of_abs_le (rank ω _); rw [Gauss.corank₃] at one ⊢; linarith
    have q := Gauss.corank_nonneg₃ K
    have step := expect_le_expect (s := univ) fun (ω : b.Res) _ => miss_step (b.v.depth θ) off (U := b.read g ω) (V := b.read f (τ ω.1, ω.2)) (W := b.read g' ω)
      (On.inr (On.inl (o₁ _))) (On.inr (On.inr (On.inl (o₂ _)))) (On.inr (On.inr (On.inr (o₃ _)))) X
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, neg_sub, Fintype.expect_const] at step x
    rw [Fintype.expect_equiv (τ.prodCongr (.refl _)) _ (fun ω : b.Res => (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X) fun _ => by rfl] at step
    replace step := step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (c := 8 * c) (by linarith [expect_le univ_nonempty fun (ω : b.Res) _ => r (τ ω.1, ω.2)]) q))
    have := ih K (On.mono off (Set.compl_subset_compl.2 Set.subset_union_left)) X
    simp only [G] at this ⊢; linarith
  have z := mul_pos c0 p
  obtain ⟨P, g, -, -, T, count, h⟩ := key ⌈c * Λ⌉₊ (Nat.ceil_lt_add_one z.le)
  obtain ⟨T₁, c₁, o₁⟩ := exists_sites σ β γ C R v'
  refine ⟨_, count.union c₁, ?_⟩
  filter_upwards [h, o₁, eventually_read card m v' (mul_pos c0 z)] with b h on near K off X ω₀
  replace h := h K (On.mono off (Set.compl_subset_compl.2 Set.subset_union_left)) X
  have q := Gauss.corank_nonneg₃ K
  have a : 0 ≤ G g b K X := expect_nonneg fun _ _ => exc_nonneg ..
  have e : G f' b K X ≤ _ := expect_le univ_nonempty fun ω _ => (excess_pow_sup_le_dist_add _ off (V := b.value f' ω₀) (On.inr (on _)) (On.inr (on _)) _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (near ω ω₀) q) le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀ z]
  obtain l | l := le_total (𝔼 ω, (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X) (8 * c * Gauss.corank₃ K)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) z.le).trans (exc_nonneg ..)
  · linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (c * Λ)) (sub_nonneg.2 l)]

end FormsAsCovers.Blur.Thick.Lines
