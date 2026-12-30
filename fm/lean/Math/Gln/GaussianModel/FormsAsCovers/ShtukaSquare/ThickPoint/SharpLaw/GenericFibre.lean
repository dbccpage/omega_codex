import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.StrongEquation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.ApproximateCombination

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Powers OpHom
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Volume (sp Apt single Rep vol tail)
open FormsAsCovers.Blur.True (ground)
open FormsAsCovers.Blur.Contact (value)
open FormsAsCovers.Blur.Dense (SquareField SameFibre)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {t ε δ c η : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕂" => Op (SubField.lin (True.Ground.k (ground 𝓖)))
local notation "𝓚" => True.Ground.fibre (ground 𝓖) 𝓖
local notation "𝓣" => Compositum.smallness 𝓚

theorem tiny_mul {A B : Set 𝔽} (a : (𝓣).TinySet (δ / 3) A) (b : (𝓣).TinySet (δ / 3) B) (off : ∀ x ∈ A, ∀ y ∈ B, x ⫫ y) : (𝓣).TinySet δ (A * B) := by
  lift A to Finset 𝔽 using a.finite; lift B to Finset 𝔽 using b.finite
  obtain ⟨g, e, o⟩ := Volume.Sep.exists_halves (S := A) (T := B) off
  refine ((a.tens b).copy g⁻¹).subset ?_
  rintro _ ⟨x, i, y, j, rfl⟩
  exact ⟨_, mul_mem_tens i j, by rw [← e x i, ← o y j]; simp⟩

theorem tiny_flow {A : Set 𝔽} (a : (𝓣).TinySet δ A) (p : 0 < t) (l : t ≤ 1) : (𝓣).TinySet δ (flow t '' A) :=
  (True.tinySet_flow 𝓚 p a).mono (by simp [l])

theorem sized_mul {A B : Set 𝔽} (a : Sized 𝓖 (δ / 3) t A) (b : Sized 𝓖 (δ / 3) t B) (off : ∀ x ∈ A, ∀ y ∈ B, x ⫫ y) : Sized 𝓖 δ t (A * B) := by
  rw [Sized, Set.image_mul]
  exact tiny_mul a b (Set.forall_mem_image.2 fun x i => Set.forall_mem_image.2 fun y j =>
    (((off x i y j).of fun g e => by rw [← map_smul, e]).symm.of fun g e => by rw [← map_smul, e]).symm)

variable {R : Unit → 𝓖.factor.Ruler} (𝓢 : ((ground 𝓖).fibre 𝓖).smallness.Stable late (((ground 𝓖).fibre 𝓖).ruler R)) {d : ℕ}

theorem le_dim (two : 2 ≤ frank n) (h : 𝓢.D = d) : 2 * (frank n - 1) ≤ d := by
  obtain ⟨B, x, ⟨V, v, q, q1, -, η, p, b, fast⟩, le⟩ := (ground 𝓖).below
  have : (2 * frank n - 2 : ℝ) - 1 / 2 ≤ 𝓢.D := Shtuka.le_dim_of_fast (fun _ => 𝓖.isSharp) 𝓢 ⟨V, v⟩ q1 ⟨η, p, b, fast.mono fun a l => by
    dsimp only at l; rw [Fintype.prod_unique, Fintype.sum_unique] at l
    dsimp only; rw [True.Ground.prod_eq]; exact l.trans (True.above_map_le le ..)⟩
  have : 2 * frank n < d + 3 := by exact_mod_cast (by linarith : (2 * frank n : ℝ) < d + 3)
  omega

theorem frequently_tiny (p : 0 < δ) : ∃ᶠ j in terms 𝓢.counter, 1 ∈ j.P ∧ (𝓣).TinySet δ (j.P : Finset 𝔽) := fun ⟨s, h⟩ => by
  obtain ⟨Y, κ, Z, r, o, neg, reads⟩ := 𝓢.exists_base s.get
  obtain ⟨i, a, b⟩ := ((h Z κ (List.forall_iff_forall_mem.2 (List.forall_mem_iff_get.2 reads))).and (neg δ p)).exists
  exact a ⟨Finset.one_subset.1 (o i), _, _, r i, Finset.one_subset.1 (o i), subset_rfl, b⟩

variable {𝓢} {P : Set (Unit → 𝓖.factor.E)} {X : ℕ → Sys (Sht (matrices L) n)} (rungs : Rungs (((ground 𝓖).fibre 𝓖).monos 𝓢) P d)
  (bounded : ((ground 𝓖).fibre 𝓖).smallness.Bounded late X) (fills : Vol.Fills (((ground 𝓖).fibre 𝓖).monos 𝓢) X P)

include rungs bounded fills in
theorem exists_sized (p : 0 < c) : ∃ t > 0, ∀ s > (0 : ℚ), ∀ U, 1 ≤ U → ((𝓚).monos 𝓢).Below U (s • P) → ∀ u : ℝ, s ≤ t * u → ∀ᶠ i in late, Sized 𝓖 c u (U i : Finset 𝔽) := by
  obtain ⟨θ, θ0, move⟩ := 𝓢.exists_precision (half_pos p)
  obtain ⟨t, small, (t0 : 0 < t)⟩ := ((bounded (c / 2 / 3) (by positivity)).and eventually_mem_nhdsWithin).exists
  refine ⟨t / 2, by positivity, fun s s0 U one below u le => ?_⟩
  have u0 : 0 < u := pos_of_mul_pos_right (le.trans_lt' (by positivity)) (by positivity)
  have q := inv_pos.2 u0
  obtain ⟨V, -, o, f⟩ := fills s s0
  obtain ⟨M, rep, o', f'⟩ := fills _ (add_pos s0 s0)
  obtain ⟨g, ap⟩ := Volume.exists_separatedFamilies_smul U (V ⊔ M)
  choose Y y using fun i => Volume.exists_sys (ground 𝓖).k (U i)
  have mult := rungs.hasMult (add_pos s0 s0) f'
  obtain ⟨Z, neg, covers⟩ := move mult (rungs.hasMult s0 f) (by positivity) (Volume.one_le_copy one g) o o' ap (fun i => (y i).copy (g i)) rep <| by
    rw [mult.sup ((((below.copy g).mul f.below (Volume.separatedFamilies_sup_right.1 ap).1).mono (rungs.convex.add_smul s0.le s0.le).ge).sub f'.above).le _ (by positivity)]
    exact (min_le_left ..).trans_lt (lt_add_of_pos_right _ (by positivity))
  filter_upwards [small, covers, neg (c / 2 / 3 / max u⁻¹ 1) (by positivity)] with i small covers neg
  have m := Finset.mem_image.2 ⟨1, Finset.one_subset.1 (one i), map_one (flow u⁻¹)⟩
  have rep := rep_emb (k := (ground 𝓖).k) ((ground 𝓖).scaling.emb_mem q) (y i)
  refine ⟨_, _, rep, m, Finset.coe_image.ge, (𝓣).covers ?_ (rep.over m) ((ground 𝓖).scaling.covers_flow q covers)⟩
  rw [map_mul]
  refine (𝓣).mul ?_ ((𝓣).mono ((𝓣).flow neg q) (mul_div_cancel₀ _ (by positivity)).le)
  have := (𝓣).flow small (t := (s + s) / (t * u)) (by positivity)
  rw [max_eq_right ((div_le_one (by positivity)).2 (by linarith)), one_mul] at this
  rw [Flow.along_apply, Flow.flow_flow _ (by positivity) (by positivity)] at this ⊢
  convert this using 3; push_cast; field_simp

local notation "Y₁" => ofFEmb (SquareField.fst L n)
local notation "X₁" => ofFEmb (SquareField.snd L n)

theorem norm_mul_eq_excess {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (y x : SitedFieldEmbedding (Sht (matrices L) n) Ω) (a b : 𝔽) : ‖ofFEmb y a * ofFEmb x b‖ = exc (x b.range) (y a.ker) := by
  rw [← Volume.exc_range_ker_eq_norm_mul, range_ofFEmb]; simp [Op.ker, graph_ofFEmb]

theorem same_const {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {y x : SitedFieldEmbedding (Sht (matrices L) n) Ω} (h : SameFibre y x) (c : 𝕂) : ofFEmb y (emb 𝕂 𝔽 c) = ofFEmb x (emb 𝕂 𝔽 c) :=
  Op.graph_inj.1 (by simpa only [graph_ofFEmb] using h ((Volume.const_iff (ground 𝓖).k).2 ⟨c, rfl⟩))

theorem exists_lift {y x : SitedFieldEmbedding (Sht (matrices L) n) (SquareField L n)} (h : Dense.IsSquare y x) : ∃ φ : Op (SquareField L n) →ₒ Op (SquareField L n), ∀ a, φ (Y₁ a) = ofFEmb y a ∧ φ (X₁ a) = ofFEmb x a := by
  obtain ⟨τ, rfl, rfl⟩ := SquareField.exists_lift h
  exact ⟨ofFEmb τ, by simp [ofFEmb_comp]⟩

theorem norm_flow {ι : Type} [Fintype ι] (a b : ι → 𝔽) (t) : ‖∑ i, Y₁ (flow t (a i)) * X₁ (flow t (b i))‖ = ‖∑ i, Y₁ (a i) * X₁ (b i)‖ := by
  obtain ⟨φ, h⟩ := exists_lift ((SquareField.isSquare (L := L) (n := n)).flow (Real.log t))
  rw [← φ.rank_map (∑ i, Y₁ (a i) * X₁ (b i)), map_sum]; simp only [map_mul, h, ofFEmb_comp, OpHom.comp_apply, flow]

include rungs bounded fills in
set_option maxHeartbeats 800000 in
theorem exists_strong (p : 0 < η) (q : 0 < c) : ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (a b : ι → 𝔽), (𝓣).TinySet δ (.range a) → 1 - η ≤ ‖∑ i, Y₁ (a i) * X₁ (b i)‖ →
    ∃ e : Equation 𝔽, 1 ∈ Set.range e.a ∧ (𝓣).TinySet c (.range e.a) ∧ Strong 𝕂 e η (3 * η) ∧ ∀ (z : Touch L n) {θ θ'}, 0 < θ → θ' < θ →
      Dense.Thin θ' (rks θ (∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i))) + 3 * η)
        (.range fun i => value z.y (flow θ (e.a i)) - ∑ j, value z.y (flow θ (e.b j)) * value z.x (flow θ (e.m j i))) := by
  let _ : Consts 𝕂 (Op (SquareField L n)) := ⟨(X₁).comp (emb _ 𝔽)⟩
  let _ : Consts 𝔽 (Op (SquareField L n)) := ⟨X₁⟩
  have sq : True.IsSquare 𝕂 Y₁ := True.isSquare_of (same_const SquareField.isSquare.same) (fun _ => rfl) fun Λ p z c => by
    obtain ⟨Z, best, fix⟩ := True.exists_fixed_best (ground 𝓖).k X₁ (Y₁ z) p.le
    obtain ⟨a, e⟩ := Volume.exists_range (ground 𝓖).k (N := Z) <| Dense.legFunctions_iff.2 fun γ => fix _ fun c => by
      have same (γ) : SameFibre (L := L) (.id _) (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ))) := fun _ _ _ m => (Dense.legFunctions_iff.1 m γ).symm
      obtain ⟨φ, h⟩ := exists_lift (SquareField.isSquare.comp (τ := .id _) rfl (by ext; simp) (same γ) (same γ⁻¹) fun m => ⟨m, m⟩)
      rw [← φ.rank_map (Y₁ z * X₁ c), map_mul, (h _).1, (h _).2]; simp only [ofFEmb_comp (SquareField.snd L n), OpHom.comp_apply]; rfl
    refine (True.tail_single_le p z a).trans (le_of_eq_of_le ?_ (best _ c e))
    rw [← same_const SquareField.isSquare.same, ← map_mul]; simp only [OpHom.rank_map]
  obtain ⟨t, small, (t0 : 0 < t)⟩ := ((bounded (c / 3) (by positivity)).and eventually_mem_nhdsWithin).exists
  obtain ⟨W, rep, o, f⟩ := fills t t0
  have mult := rungs.hasMult t0 f
  have v0 : 0 < (t : ℝ) ^ d := by positivity
  generalize (t : ℝ) ^ d = v at mult v0
  obtain ⟨C, C1, big⟩ := ((eventually_ge_atTop (1 : ℝ)).and (tendsto_inv_atTop_zero.eventually_lt_const (half_pos p))).exists
  obtain ⟨δ, δ0, near⟩ := 𝓢.exists_tiny ((𝓢.counter.tendsto_small.1 tendsto_id).2 W (v * C) (by positivity) (η / 2 / (C + 1)) (by positivity))
  refine ⟨δ, δ0, fun ι _ a b ⟨Y, N, r, one, sub, tiny⟩ full => ?_⟩
  obtain ⟨g, ap⟩ := Volume.exists_separatedFamilies_smul W ((fun _ => N) ⊔ fun _ => .image b .univ)
  obtain ⟨ap, ap'⟩ := Volume.separatedFamilies_sup_right.1 ap
  replace near := near (fun _ => N) (fun _ => Finset.one_subset.2 one) (.of_forall fun _ => ⟨Y, N, r, one, subset_rfl, tiny⟩) g⁻¹ (by simpa using ap.copy g⁻¹)
  rw [← 𝓢.counter.tail_copy (by positivity) g, Volume.copy_mul', smul_inv_smul, id, ap.commute.eq,
    show 𝓢.counter.tail W (v * C) = C⁻¹ from mul_left_cancel₀ (a := v * C) (by positivity) (by rw [mult _ (by positivity), min_eq_left (by nlinarith)]; field_simp)] at near
  obtain ⟨j, ⟨o', base⟩, small, few, many, ⟨κ0, sep⟩, -, sep'⟩ := ((frequently_tiny 𝓢 (δ := c / 3) (by positivity)).and_eventually <| (tendsto_term.eventually small).and <|
    (((tendsto_tail (𝓒 := 𝓢.counter) (v := v * C) ((fun _ => N) * g • W) (by positivity)).const_mul (C + 1)).eventually_lt_const (u := 1 + η) (by
      grw [near, mul_add, mul_div_cancel₀ _ (by positivity), add_one_mul, mul_inv_cancel₀ (by positivity)]; linarith)).and <|
    ((tendsto_tail (𝓒 := 𝓢.counter) (g • W) v0).eventually_const_le (u := 1 - η) (by rw [𝓢.counter.tail_copy v0]; nlinarith [mult v v0, min_self v])).and <|
    (eventually_sep (g • W)).and (eventually_sep fun _ => .image b .univ)).exists
  obtain ⟨e, eq, strong, holds⟩ := exists_equation sq (a := a) (b := b) (A := (g • W) j.n * j.P) (fun i => sub ⟨i, rfl⟩) one
    (fun s m i => (ap'.1 j.n).mul sep'.symm s m _ (by simp)) (mul_pos v0 κ0) C1 full many (by rwa [mul_right_comm, ← mul_assoc])
  have one := Finset.one_subset.1 (o j.n)
  refine ⟨e, eq.ge (one_mul (1 : 𝔽) ▸ Finset.mul_mem_mul (Finset.one_subset.1 (Volume.one_le_copy o g _)) o'), ?_, strong, fun z θ θ' θ0 l => ?_⟩
  · rw [eq, Finset.coe_mul]
    exact tiny_mul ⟨_, _, (rep j.n).copy (g j.n), Finset.one_subset.1 (Volume.one_le_copy o g _), subset_rfl, small⟩ base sep
  have same : SameFibre (z.y.comp (Sht.flow _ n θ.log)) (z.x.comp (Sht.flow _ n θ.log)) := fun _ _ _ m => z.same (Dense.legFunctions_flow m _)
  refine holds ((ofOp z.E).comp ((ofFEmb z.y).comp (flow θ))) ((ofOp z.E).comp ((ofFEmb z.x).comp (flow θ)))
    (fun c => congrArg (ofOp z.E) (by simpa only [ofFEmb_comp] using! same_const same c)) (fun a b => ?_) (fun a => ⟨?_, z.isContact.right.v_nonneg _⟩) l
  · refine le_of_eq_of_le ?_ ((SquareField.isSquare.excess_le_excess_generic same b.range a.ker).trans (norm_mul_eq_excess ..).ge)
    rw [← norm_mul_eq_excess, ← (ofOp z.E).rank_map, map_mul, ofFEmb_comp, ofFEmb_comp]; rfl
  exact Contact.Exact.v_nonneg (y := z.y) (fun θ _ _ A B => by simpa using z.isContact.left.comp (Sht.act _ z.label.1⁻¹) θ A B) _

end FormsAsCovers.Blur.Thick.Ladder
