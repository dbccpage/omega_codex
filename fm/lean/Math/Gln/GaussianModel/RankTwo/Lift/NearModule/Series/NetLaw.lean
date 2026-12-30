import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.ThinLayers
import Gln.GaussianModel.RankTwo.Heights.ValuesAtLeg

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub ValuedField Heights Descent

section
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {P' : ℕ → Type} {θ D : ℝ} (R : K.Sub (ι ⊕ Unit))

def defect (D : ℝ) (b : K.Sub ι) : ℝ := rk (R.relImage b) - rk ((redMod D R).relImage (redMod D b)) +
  2 * (rk ((redMod D b).comap .fst ⊓ redMod D R) - rk (b.comap .fst ⊓ R))

theorem dist_le_defect (b) : dist ((redMod D R).relImage (redMod D b)) (redMod D (R.relImage b)) ≤ defect R D b := by
  have l : redMod D (b.comap .fst ⊓ R) ≤ (redMod D b).comap .fst ⊓ redMod D R := by rw [← (redMod D).map_comap_fst]; exact Lax.inf_le ..
  have h : exc ((redMod D R).relImage (redMod D b)) (redMod D (R.relImage b)) ≤ _ :=
    (excess_mono₃ le_rfl (Lax.map_le ..)).trans ((excess_map_le₃ ..).trans (excess_of_ge₂ l).le)
  simp only [dist_eq_excess_add_excess, exc, sup_comm (redMod D _), defect, Spec.rk_eq] at *; linarith

theorem defect_le (b) (p : 0 < D) : defect R D b ≤
    rk (R.relImage b) - test D .snd (b.comap .fst ⊓ R) + 2 * (exc (b.comap .fst) R - excMod D (b.comap .fst) R) := by
  have l : rk ((redMod D (b.comap .fst ⊓ R)).map .snd) ≤ rk ((redMod D R).relImage (redMod D b)) := by
    rw [relImage, ← (redMod D).map_comap_fst]; gcongr; exact Lax.inf_le ..
  simp only [defect, test_eq_rk _ _ p, excMod_eq_excess _ _ p, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, ← (redMod D).map_comap_fst]; linarith

theorem abs_sub_le_defect (X b) (p : 0 < θ) (l : 8 * θ ≤ D) :
    |exc X (redMod θ (R.relImage b)) - exc X (layerAt ((redMod D R).relImage (redMod D b)) θ (D / 2))| ≤ 8 * defect R D b := by
  have d := dist_le_defect (D := D) R b
  generalize (redMod D R).relImage (redMod D b) = Z, R.relImage b = A at *
  have q : 0 < D := by linarith
  have u := rankModulo_layerAt_le_div (redMod D A) Z (t := D / 2) (t' := 3 * D / 4) (c := 1 / 8) p (by positivity) (by linarith) (by simp) q (by linarith)
  have v := rankModulo_layerAt_le_div Z (redMod D A) (t := 0) (t' := D / 2) (c := 1 / 8) p le_rfl (by linarith) (by simp) q (by linarith)
  rw [layerAt_redMod p (by positivity) (by linarith)] at u v
  rw [abs_le]; constructor <;> linarith [excess_triangle₄ X (redMod θ A) (layerAt Z θ (D / 2)), excess_triangle₄ X (layerAt Z θ (D / 2)) (redMod θ A),
    dist_eq_excess_add_excess Z (redMod D A), exc_nonneg Z (redMod D A), exc_nonneg (redMod D A) Z]

variable (l : Filter ℕ) (v : Weight P) (ν : ∀ c, Weight (P' c)) (b : P → K.Sub ι) (b' : ∀ c, P' c → K.Sub ι)

structure Alike (f : ℕ → K.Sub ι → ℝ) : Prop where
  bdd (c) : Bdd (f c)
  tendsto : Tendsto (fun c => (v fun z => f c (b z)) - ν c fun z => f c (b' c z)) l (𝓝 0)

variable {l v ν b b'} {f g : ℕ → K.Sub ι → ℝ}

omit [Tensor K] [ValuedField K] [Finite ι] in
theorem Alike.comb {h} (x : Alike l v ν b b' f) (y : Alike l v ν b b' g) (s t : ℝ) (e : ∀ c X, h c X = s * f c X + t * g c X) : Alike l v ν b b' h := by
  obtain rfl := funext₂ e
  refine ⟨fun c => have := x.bdd c; have := y.bdd c; by fun_prop, ?_⟩
  convert (x.tendsto.const_mul s).add (y.tendsto.const_mul t) using 2 with c
  · have := x.bdd c; have := y.bdd c; simp only [Weight.map_add, Weight.const_mul]; ring
  · simp

theorem Alike.const (h : Tendsto (fun c => (ν c).mass) l (𝓝 v.mass)) {a : ℕ → ℝ} (d : Bdd a) : Alike l v ν b b' fun c _ => a c := by
  refine ⟨fun _ => by fun_prop, ?_⟩
  simp only [Weight.const, ← sub_mul]
  exact (sub_self v.mass ▸ h.const_sub v.mass).zero_mul_isBoundedUnder_le (isBoundedUnder_of d)

theorem Alike.of_near (h : Tendsto (fun c => (ν c).mass) l (𝓝 v.mass)) {f : K.Sub ι → ℝ} {a} (d : Bdd f) (x : (v fun z => |f (b z) - a|) ≤ 0)
    (y : Tendsto (fun c => ν c fun z => |f (b' c z) - a|) l (𝓝 0)) : Alike l v ν b b' fun _ => f := by
  refine .comb (f := fun _ X => f X - a) ⟨by fun_prop, ?_⟩ (.const h (.const a)) 1 1 (by simp)
  rw [abs_nonpos_iff.1 (v.abs_le.trans x)]
  simpa only [sub_zero] using (squeeze_zero_norm (E := ℝ) (fun c => (ν c).abs_le (f := fun z => f (b' c z) - a)) y).const_sub 0

theorem Alike.share_le (h : Tendsto (fun c => (ν c).mass) l (𝓝 v.mass)) (law : ∀ X : ℕ → _, Alike l v ν b b' fun c Y => exc (X c) (redMod D Y))
    (dom : Alike l v ν b b' fun _ Y => rk (Y ⊓ R.map .fst)) (ker : Alike l v ν b b' fun _ Y => rk (Y ⊓ R.comap .inl)) (p : 0 < θ) (le : 8 * θ ≤ D)
    (X : ℕ → (K.Red θ).Sub Unit) {ε} (e : 16 * (v fun z => defect R D (b z)) < ε) : ∀ᶠ c in l,
      v.share (fun z => redMod θ (R.relImage (b z))) (X c) ≤ (ν c).share (fun z => redMod θ (R.relImage (b' c z))) (X c) + ε := by
  have q : 0 < D := by linarith
  have inf (X : ℕ → _) : Alike l v ν b b' fun c Y => rk (redMod D Y ⊓ X c) := (law X).comb (.const h (.rk X)) (-1) 1 (by simp [excess_eq_rank_sub_rank_inf₂, inf_comm])
  have im (R : ℕ → (K.Red D).Sub (ι ⊕ Unit)) : Alike l v ν b b' fun c Y => rk ((R c).relImage (redMod D Y)) :=
    ((inf (R · |>.map .fst)).comb (inf (R · |>.comap .inl)) 1 (-1) fun _ _ => rfl).comb (.const h (.rk (R · |>.comap .inr))) 1 1 fun _ _ => by
      rw [rk_relImage]; ring
  have sup (X : ℕ → _) : Alike l v ν b b' fun c Y => rk ((redMod D R).relImage (redMod D Y) ⊔ X c) := by
    convert im fun c => ((X c).comap (.snd - .fst)).relComp (redMod D R) using 4 with c Y
    rw [relImage_relComp]; generalize (redMod D R).relImage _ = Z; ext x
    simp [Lin.Sub.mem_sup, Lin.Sub.Rel, ← eq_sub_iff_add_eq']
  have layer : Alike l v ν b b' fun c Y => exc (X c) (layerAt ((redMod D R).relImage (redMod D Y)) θ (D / 2)) := by
    have (X : (K.Red θ).Sub Unit) : ∃ Z : (K.Red D).Sub Unit, layerAt Z θ (D / 2) = X := ⟨fibMod D (twist (D / 2) (raiseMod X)), by
      rw [layerAt, raiseMod_fibMod _, inf_of_le_left ((twist_le _ (by positivity)).trans (by simp)), sup_of_le_left]
      · simp
      · grw [← ball_le_raiseMod X]; simp only [twist_ball]; gcongr; linarith⟩
    choose Z z using (this <| X ·)
    refine (sup fun c => fibMod D (ball (D / 2 + θ)) ⊔ Z c ⊓ fibMod D (ball (D / 2))).comb (sup fun _ => fibMod D (ball (D / 2 + θ))) (D / θ) (-D / θ)
      fun c Y => mul_left_cancel₀ p.ne' ?_
    rw [← z, excess_layerAt _ _ p (by positivity) (by linarith), exc, sup_comm (Z c ⊓ _), sup_assoc]; field_simp; ring
  have bad : Alike l v ν b b' fun _ => defect R D :=
    (((im fun _ => redMod D R).comb (inf fun _ => (redMod D R).map .fst) (-1) 2 fun _ _ => rfl).comb (dom.comb ker 1 1 fun _ _ => rfl) 1 (-1)
      fun _ _ => rfl).comb (.const h (.const (2 * rk ((redMod D R).comap .inr) - rk (R.comap .inr)))) 1 1 fun _ Y => by
        simp only [defect, PSpec.rk_comap_fst_inf, rk_relImage (R := R)]; ring
  filter_upwards [(layer.comb bad 1 (-8) fun _ _ => rfl).tendsto.eventually_le_const (sub_pos.2 e)] with c t
  have := bad.bdd c
  have k (b) := abs_sub_le_iff.1 (abs_sub_le_defect R (X c) b p le)
  have x := v.mono fun z => (k (b z)).1; have y := (ν c).mono fun z => (k (b' c z)).2
  simp only [Weight.share, Weight.map_add, Weight.map_sub, Weight.const_mul] at *; linarith

end

theorem frequently_skolem {α β : Type*} [Nonempty β] {l : Filter α} {p : α → β → Prop} (h : ∃ᶠ a in l, ∃ b, p a b) : ∃ b : α → β, ∃ᶠ a in l, p a (b a) :=
  ⟨fun a => Classical.epsilon (p a), h.mono fun _ => Classical.epsilon_spec⟩

theorem restrict_le {P : Type} (w : Weight P) (U) {f : P → ℝ} (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : w.restrict U f ≤ w f := by
  rw [Weight.restrict_apply]; exact w.mono (Set.indicator_le_self' fun z _ => p z)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {s : Finset (SubspacePairCondition Ω)} {𝒩 : Net} {θ ε : ℝ}

theorem ratio_zero : ratio 0 = 1 := by rw [ratio, map_zero]; ext : 1 <;> simp [funext_iff]

theorem Net.IsGenericEquidistributed.share_le (h : 𝒩.IsGenericEquidistributed 𝓛 s) {q} (m : q ∈ s) {A : (Fun E).Sub Unit} {B a} (f : (surface S j).field A) (x : 𝓛.Values 0 A B)
    (y : 𝒩.Values S j A a) (p : 0 < θ) (e0 : 0 < ε) : ∀ᶠ c in 𝒩.l, ∀ X, (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)).share (fun z => redMod θ (B z)) X ≤
      ((𝒩.w c).restrict {k | ↑(𝒩.point c k) ∈ q.U}).share (fun k => redMod θ (𝓛.emb 0 (a ⟨c, k⟩))) X + ε := by
  set v := 𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)
  let ν c := (𝒩.w c).restrict {k | ↑(𝒩.point c k) ∈ q.U}
  have law {α : Type} [Finite α] (g) (u : α → _) {D} (p : 0 < D) (X : ℕ → _) : Alike 𝒩.l v ν (fun z => blockOf (𝓛.Q.value z) g u)
      (fun c k => 𝓛.emb 0 (blockOf (𝒩.value S j ⟨c, k⟩) g u)) fun c Y => exc (X c) (redMod D Y) :=
    ⟨by fun_prop, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h.law g u q m D p ε e).mono fun c k => mem_closedBall_zero_iff.2 (k _)⟩
  have mass : Tendsto (fun c => (ν c).mass) 𝒩.l (𝓝 v.mass) := by
    convert ((law (fun _ : Unit => 1) 1 p fun _ => ⊤).tendsto.const_mul 2).const_sub v.mass using 2
    · simp [exc, blockOf, 𝓛.Q.rk_value, S.const.toLin.rk_eq (S.const_fixed _), S.rk_fixed]; ring
    · simp
  obtain ⟨e, d⟩ := exists_formula f (ε := ε / 3) (by positivity)
  have gen := 𝓛.generic_points 0
  have b : 𝓛.Values 0 (blockOf (fun m => fn S j (S.member m)) e.p e.m) fun z => blockOf (𝓛.Q.value z) e.p e.m := by
    simpa [Formula.generic, Formula.eval, ratio_zero] using Huge.Values.formula (ℋ := 𝓛.toHuge) (u := 0) (ι := Σ _ : e.α, Unit) ⟨e.p, e.m, relOfMat 1⟩
  have b' : 𝒩.Values S j (blockOf (fun m => fn S j (S.member m)) e.p e.m) fun x => blockOf (𝒩.value S j x) e.p e.m := .sigma fun _ => (Tracks.gen _).copy _
  have inf (C) : Alike 𝒩.l v ν (fun z => blockOf (𝓛.Q.value z) e.p e.m) (fun c k => 𝓛.emb 0 (blockOf (𝒩.value S j ⟨c, k⟩) e.p e.m))
      fun _ Y => rk (Y ⊓ 𝓛.emb 0 C) := by
    have t := gen.type.tendsto_rk (b.inf (.const C)).points
    have u := h.generic.tendsto_rk (b'.inf (.const (X := Fun.const E C) (by simp)))
    rw [Emb.rk_eq, Points.tendsto_ae_iff] at t
    refine .of_near mass (by fun_prop) (t.le.trans' (restrict_le _ _ fun _ => abs_nonneg _)) ?_
    have u := tendsto_mean (tendsto_iff_dist_tendsto_zero.1 u) (by simp only [Real.dist_eq]; fun_prop)
    simp only [← Hom.map_inf, Emb.rk_eq, SitedFieldEmbedding.invOn_apply] at u ⊢
    exact squeeze_zero (fun c => (ν c).nonneg fun _ => abs_nonneg _) (fun c => restrict_le (𝒩.w c) _ fun _ => abs_nonneg _) u
  have b₁ := (b.comap (.fst : Mat (_ ⊕ Unit) _)).points; have r := (Huge.Values.const (ℋ := 𝓛.toHuge) (u := 0) e.R).points
  obtain ⟨D, le, small⟩ := ((eventually_ge_atTop (8 * θ)).and <| ((gen.tendsto_loss_test (b₁.inf r) .snd).add
    ((gen.tendsto_loss b₁ r).const_mul 2)).eventually_lt_const (u := ε / 48) (by simpa)).exists
  have pos : 0 < D := by linarith
  have key := Alike.share_le (𝓛.emb 0 e.R) mass (law e.p e.m pos) (by simpa only [Hom.map_map] using inf (e.R.map .fst))
    (by simpa only [Hom.map_comap] using inf (e.R.comap .inl)) p le
  have u := gen.mean_dist x.points (b.relImage (.const e.R)).points
  have t := tendsto_mean (h.generic.tendsto_dist y (b'.image (.const (X := Fun.const E e.R) (by simp))))
  by_contra! n
  obtain ⟨X, n⟩ := frequently_skolem n
  obtain ⟨c, n, k, t⟩ := (n.and_eventually ((key X (ε := ε / 3) <| by
    have := 𝓛.Q.w.mono (fun z => defect_le (𝓛.emb 0 e.R) (blockOf (𝓛.Q.value z) e.p e.m) pos) (by unfold defect; fun_prop)
      (by simp only [test_eq_rk _ _ pos, excMod_eq_excess _ _ pos]; fun_prop)
    rw [Weight.map_add, Weight.const_mul] at this
    grw [restrict_le _ _ (fun _ => dist_nonneg.trans (dist_le_defect ..)) (by unfold defect; fun_prop)]; linarith [this.trans_lt small]).and (t.eventually_lt_const d))).exists
  have near {P} (w : Weight P) (U) (A B : P → 𝓛.K.Sub Unit) :=
    ((w.restrict U).abs_share_sub_le_kernel (fun z => redMod θ (A z)) (fun z => redMod θ (B z)) (X c)).trans <|
      (restrict_le w U fun _ => dist_nonneg).trans (w.mono fun z => (redMod θ).dist_le (A z) (B z))
  have i := (abs_le.1 ((near _ (𝓛.Q.plane ⁻¹' q.U) ..).trans (u.trans (Emb.dist_eq ..)).le)).2
  have i' := (abs_le.1 (near (𝒩.w c) {k | ↑(𝒩.point c k) ∈ q.U} (fun k => 𝓛.emb 0 (a ⟨c, k⟩))
    fun k => 𝓛.emb 0 (e.R.relImage (blockOf (𝒩.value S j ⟨c, k⟩) e.p e.m)))).1
  simp only [Emb.dist_eq] at i'
  simp only [Hom.map_relImage, SitedFieldEmbedding.invOn_apply, Formula.generic, Formula.eval] at i' t d
  dsimp only [v, ν] at k n; linarith

end RankTwoForms.Lift.Near
