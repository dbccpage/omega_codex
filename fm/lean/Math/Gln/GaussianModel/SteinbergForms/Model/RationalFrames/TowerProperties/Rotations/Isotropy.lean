import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.UltrafilterSizes
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.EquationPresentation

namespace SteinbergForms.Rotation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Function Jets
open SteinbergRankThree (JetPiece)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {H : Set G} {R : Set Site}
  {Y' A' : Ω.Sub Unit} {ε s t : ℝ} {τ : Width} {i : Fin 2}

theorem eventually_padded (r : R.Countable) (y : v.field Y') (a : v.field A') (oY : On Rᶜ Y') (oA : On Rᶜ A') (p : 0 < ε) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ T in v.fresh, ∃ Z, v.field Z ∧ On Rᶜ Z ∧ Z ≤ T.space ∧ ∀ {E X A}, S.IsCell E → v.field A → On R X → On R A →
      |v.sizeOn E (⟨X, ⊥, A⟩ * ⟨T.space, Z, T.K v.pt α⟩) - T.unit * α.area * v.sizeOn E ⟨X, Y', A ⊔ A'⟩| ≤ T.unit * α.area * ε := by
  obtain ⟨B, -, oB, -, h⟩ := v.exists_near_pad r a oA p
  filter_upwards [h, S.thin_isCell] with α h c
  filter_upwards [h, v.fresh_mem, v.fresh_fits c.1, v.fresh_disjoint r, v.fresh_off Y', v.fresh_off A'] with T h m f d tY tA
  have n := v.const_space m; have k := v.field_K m α; have g := v.const_Γ T B; have oT := T.on_space; have oK := T.on_K v.pt α
  refine ⟨Y' ⊓ T.space ⊔ v.Γ T B, Class.sup _ (Class.inf _ y (v.const_le n)) (v.const_le g), by sites [v.on_Γ T oB],
    sup_le inf_le_right (by simpa using v.Γ_le T B), fun {E X A} e b oX o => ?_⟩
  obtain ⟨Q, -, q, u⟩ := On.exists_countable_family (X := ![X, A, Y', A', T.space, T.K v.pt α, v.Γ T B]) (S := .univ) (by simp)
  obtain ⟨U, D, q⟩ := v.exists_jetEmb e (q.union T.countable)
  rw [Set.disjoint_union_right] at q
  replace u i := On.mono (u i) q.1.subset_compl_left
  have ⟨uX, uA, uY, uA', uT, uK, uΓ⟩ : On Uᶜ X ∧ On Uᶜ A ∧ On Uᶜ Y' ∧ On Uᶜ A' ∧ On Uᶜ T.space ∧ On Uᶜ (T.K v.pt α) ∧ On Uᶜ (v.Γ T B) :=
    ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6⟩
  have := q.2; have := D.on b uA o; have := D.on a uA' tA
  have n' : (v.field.toClass ⊓ On Uᶜ) T.space := ⟨v.const_le n, uT⟩
  have k' : (v.field.toClass ⊓ On Uᶜ) _ := ⟨k, uK⟩; have a' : (v.field.toClass ⊓ On Uᶜ) _ := ⟨a, uA'⟩; have g' : (v.field.toClass ⊓ On Uᶜ) _ := ⟨v.const_le g, uΓ⟩
  rw [← D.emb.dist_eq (Class.sup _ k' g') (Class.sup _ k' (Class.inf _ a' n')), D.emb.map_sup k' g', D.emb.map_sup k' (Class.inf _ a' n'),
    D.emb.map_inf a' n', D.const g uΓ, D.const n uT] at h
  have cut := SteinbergRankThree.Rotations.exc_sup_inf_eq_of_indep (r := D.emb A) (A := Y' ⊔ D.emb A') (inf_le_right (a := X)) ((D.emb.mono k' n' (T.K_le ..)).trans (D.const n uT).le)
    (by sites) (by sites)
  rw [Indep.sup_inf (by sites) (by sites)] at cut
  have near (W P Q : Ω.Sub Unit) : exc (X ⊓ T.space) (W ⊔ P) - exc (X ⊓ T.space) (W ⊔ Q) ≤ dist P Q := by
    grw [excess_triangle₄ _ (W ⊔ Q), excess_sup_sup, excess_self₃, excess_le_dist₂ Q, dist_comm]; linarith
  refine le_trans (le_of_eq ?_) ((abs_sub_le_iff.2 ⟨near (D.emb A ⊔ Y' ⊓ T.space) _ _, (near ..).trans_eq (dist_comm ..)⟩).trans h)
  rw [mul_comm, ← S.exc_K f v.pt, ← v.sizeOn_mul_ker (R := T.sitesᶜ) e (Class.sup _ b a) n k (by constructor <;> dsimp <;> sites) (by sites) (by sites),
    D.sizeOn_eq (Class.sup _ b k) (by constructor <;> dsimp <;> sites), D.sizeOn_eq (Class.sup _ (Class.sup _ b a) k) (by constructor <;> dsimp <;> sites)]
  dsimp only [SteinbergRankThree.JetPiece.mul_src, SteinbergRankThree.JetPiece.mul_rel, SteinbergRankThree.JetPiece.mul_ker]
  rw [D.emb.map_sup ⟨b, uA⟩ k', D.emb.map_sup (Class.sup _ ⟨b, uA⟩ a') k', D.emb.map_sup ⟨b, uA⟩ a']
  clear * - cut
  refine congr(|$(congrArg _ ?_) - $((congrArg _ ?_).trans (cut.symm.trans (congrArg _ ?_)))|) <;> order

theorem Rotates.exists_le (h : Rotates v H) (pτ : τ.Pos) (ps : 0 < s) (st : s < t) (lt : t < τ i) : ∃ c > 0, ∀ᶠ α : Cell G in G.thin, ∃ᶠ T in v.fresh,
    ∀ {𝒱 : Ultrafilter (Profile G)} {Q : Set Site} {Y A Z : Ω.Sub Unit} {ρ x y : ℝ}, ↑𝒱 ≤ SteinbergRankThree.plateau G 1 → Q.Countable → T.sites ⊆ Q → On Q Z → v.field Z →
      Z ≤ T.space → v.field Y → v.field A → On Qᶜ Y → On Qᶜ A → (∃ᶠ E in G.rod i s, ρ ≤ v.acts E Y A) → 0 ≤ x →
      letI q : JetPiece Ω := ⟨T.space, Z, T.K v.pt α⟩
      x ≤ sizeAt v 𝒱 τ q - (t / τ i) ^ G.m * sizeAt v 𝒱 (update τ i t) q → (∀ u ∈ H, sizeAt v 𝒱 τ (⟨v.act u Y, ⊥, v.act u A⟩ * q) ≤ y) → c * ρ * x ≤ y := by
  obtain ⟨V, nhd, F, sub, many, h⟩ := h
  have p₂ := pτ.smul two_pos
  obtain ⟨w, c, pc, h⟩ := h (i := i) p₂ ps st (lt.le.trans (le_mul_of_one_le_left (pτ i).le one_le_two))
  replace many := many.and_eventually ((v.fresh_wide w).and (v.fresh_wide (S.bound • (2 : ℝ) • τ)))
  have thin := S.thin_isCell.and ((Cell.thin_support nhd).and (Cell.thin_peak_le p₂))
  refine ⟨s ^ G.m / c, by positivity, thin.mono fun α ⟨cα, lα⟩ => many.mono fun T₃ h₃ 𝒱 Q Y₀ A₀ Z ρ x y le cQ sQ oZ z lZ y₀ a₀ oY₀ oA₀ often px deep all => ?_⟩
  let q : JetPiece Ω := ⟨T₃.space, Z, T₃.K v.pt α⟩
  have fq : v.field q.ker := v.field_K (sub h₃.1) α
  refine le_of_small (f := fun ε => rk T₃.space - sizeAt v 𝒱 τ q + s ^ G.m / c * (ρ - 5 * ε) * x)
    (g := fun ε => (1 + ε) ^ 3 * (rk T₃.space - sizeAt v 𝒱 τ q + (y + 4 * ε))) fun ε p => ?_
  obtain ⟨Y, bY, oY, nY⟩ := v.exists_smallDeficitClass_on_compl cQ y₀ oY₀ p
  obtain ⟨A, bA, oA, nA⟩ := v.exists_smallDeficitClass_on_compl cQ a₀ oA₀ p
  obtain ⟨C, k, oC, compl⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const bA.1) cQ oA
  obtain ⟨R, lR, cR, oY, oA, oC⟩ : ∃ R ⊆ Qᶜ, R.Countable ∧ On R Y ∧ On R A ∧ On R C := by
    obtain ⟨R, l, c, o⟩ := On.exists_countable_family (X := ![Y, A, C]) (S := Qᶜ) (by simp [Fin.forall_fin_succ, oY, oA, oC])
    exact ⟨R, l, c, o 0, o 1, o 2⟩
  obtain ⟨W, nhd, δ, pδ, thin⟩ := Cell.eventually_thin.1 (thin.and
    (((v.tendsto_acts_thin bY.1).eventually_le_const p).and ((v.tendsto_acts_thin bA.1).eventually_le_const p)))
  obtain ⟨b, often, (pb : 0 < b), small⟩ := ((frequently_bind.1 often).and_eventually
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (eventually_le_nhds (half_pos pδ))))).exists
  have pB : Width.Pos fun _ => b := fun _ => pb
  have pφ := pos_update pB ps i
  obtain ⟨f, fails, ⟨g, cover⟩, cβ, cφ, near⟩ := ((frequently_map.1 often).and_eventually <| (plateau_covers p nhd).and <|
    (eventually_plateau.1 (S.plateau_isCell pB)).and <| (eventually_plateau.1 (S.plateau_isCell pφ)).and <|
      eventually_plateau.1 (plateau_support (t := fun _ => b) (Metric.tendsto_nhds.1 ((v.act.continuous bY.1).tendsto' 1 Y (v.act.one_apply bY.1)) ε p))).exists
  have within := cover.within (w := fun _ => δ) pB le_rfl fun _ => by linarith only [small]
  obtain ⟨⟨cβ₁, lβ⟩, stillY, stillA⟩ := thin _ (cover.ne_zero pB).2 within.1 within.2
  obtain ⟨w₁, low⟩ := v.exists_le_excess_presents cβ cφ bY bA k compl p (fun u m => (excess_le_dist₂ ..).trans (le_of_lt (near m))) oY oA oC
  obtain ⟨T₁, h₁, wide, f₁, d₁, q₁⟩ := (many.and_eventually <| (v.fresh_least w₁).and <| (v.fresh_fits cβ₁.1).and <|
    (v.fresh_disjoint cR).and (v.fresh_disjoint cQ)).exists
  have inside := scale_mono (fun _ => b) (cube_mono cover.le)
  obtain ⟨w₂, low⟩ := low T₁ (sub h₁.1) wide (f₁.mono inside) d₁
  obtain ⟨T₂, h₂, wide, fφ, f₂, d₂, q₂⟩ := (many.and_eventually <| (v.fresh_least w₂).and <| (v.fresh_fits cφ.1).and <| (v.fresh_fits cβ₁.1).and <|
    (v.fresh_disjoint (T₁.countable.union cR)).and (v.fresh_disjoint cQ)).exists
  replace low := low T₂ (sub h₂.1) wide fφ d₂
  obtain ⟨T₀, h₀, d₀, q₀⟩ := (many.and_eventually ((v.fresh_disjoint ((T₁.countable.union T₂.countable).union cR)).and (v.fresh_disjoint cQ))).exists
  have off : Disjoint (T₁.sites ∪ T₂.sites ∪ R) Q := (q₁.union_left q₂).union_left (Set.subset_compl_iff_disjoint_right.1 lR)
  have good a : letI T := ![T₀, T₁, T₂, T₃] a; T ∈ F ∧ w ≤ T.width ∧ S.bound • (2 : ℝ) • τ ≤ T.width := by fin_cases a <;> assumption
  have placed : Placed (v.presents T₁ T₂ Y A C) Z v ![T₀, T₁, T₂, T₃] (T₁.sites ∪ T₂.sites ∪ R) := ⟨(sub <| good · |>.1), by
      clear * - d₀ q₀ d₂ q₁ q₂ sQ
      intro a b n; fin_cases a <;> fin_cases b <;> first | exact (n rfl).elim | (simp only [Set.disjoint_left] at *; dsimp; grind),
    ⟨fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), d₀, off.symm.mono_left sQ⟩, ⟨v.on_presents oY oA oC, On.compl oZ off, On.compl oZ q₀⟩, v.presents_le, lZ⟩
  obtain ⟨U, mem, h⟩ := h (φ := update (fun _ => b) i s • cube f) (fun a => ⟨(good a).1, (good a).2.1⟩) placed.apart cβ.2 (by rw [cover.peak_eq pB]; exact cover.box pB)
    lβ lα ⟨by rw [supp_scale pB, supp_scale pφ], by rw [cover.peak_eq pB, cover.peak_eq pφ]⟩ p
  rw [cover.peak_eq pB] at h
  obtain ⟨u, m, main⟩ := h.sizes le pτ placed (v.const_le (v.const_presents (sub h₁.1) (sub h₂.1) k)) z (ps.trans st) lt.le (good · |>.2.2) ⟨cα.1, lα.2⟩
    ⟨cβ₁.1, lβ.2⟩ inside (by positivity)
  have cells : ∀ᶠ f in 𝒱, S.IsCell (τ • cube f) := le (eventually_plateau.1 (S.plateau_isCell pτ))
  have fu : v.field ((⟨v.act u Y₀, ⊥, v.act u A₀⟩ : JetPiece Ω) * q).ker := Class.sup _ (v.act.mem u a₀) fq
  have area : ((fun _ => b : Width) • cube g).area ≤ (1 + ε) * ((fun _ => b : Width) • cube f).area := by
    rw [area_scale pB, area_scale pB, mul_left_comm]; exact mul_le_mul_of_nonneg_left cover.area (G.vol_pos pB).le
  rw [area_scale pφ, vol_update pB, mul_assoc _ (G.vol _), ← area_scale pB] at low
  generalize (fun _ => b : Width) • cube g = β₁ at area main f₁ f₂ stillY stillA
  generalize (fun _ => b : Width) • cube f = β at area main low cβ
  have := T₁.unit_pos; have := T₂.unit_pos; have := cβ.pos; have := β₁.area_nonneg
  have up : sizeAt v 𝒱 τ (v.equation T₁ T₂ β₁ (v.presents T₁ T₂ Y A C) u u * q) ≤ T₁.unit * β₁.area * (T₂.unit * β₁.area) * (y + 4 * ε) := by
    refine le_of_tendsto_of_tendsto (tendsto_sizeAt le pτ (Class.sup _ (by simpa [Frame.K_smul] using v.field_K (sub h₂.1) _) fq))
      (((tendsto_sizeAt le pτ fu).add_const (4 * ε)).const_mul (T₁.unit * β₁.area * (T₂.unit * β₁.area))) (cells.mono fun _ e => ?_)
        |>.trans (by grw [all u (mem m)])
    refine (v.sizeOn_presents_le e (sub h₁.1) (sub h₂.1) f₁ f₂ bY.1 bA.1 k compl fq oY oA oC d₁ d₂
      ⟨On.compl T₃.on_space (off.mono_right sQ), On.compl oZ off, On.compl (T₃.on_K ..) (off.mono_right sQ)⟩ u).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [v.sizeOn_act_le e y₀ a₀ bY.1 bA.1 fq u, stillY, stillA, nY, nA]) (by positivity)
  have r : ρ - 5 * ε ≤ v.acts (update (fun _ => b) i s • cube f) Y A - 3 * ε := by
    linarith only [(abs_le.1 (v.abs_acts_sub_le cφ a₀ bA.1 Y₀ Y)).2, fails, nY, nA]
  have pos : 0 ≤ rk T₃.space - sizeAt v 𝒱 τ q + (y + 4 * ε) := by
    have : sizeAt v 𝒱 τ q ≤ rk T₃.space := le_of_tendsto (tendsto_sizeAt le pτ fq)
      (cells.mono fun _ e => (sub_le_iff_le_add.2 (v.acts_sup_le e fq ..)).trans (v.acts_le_rk e fq _))
    linarith only [this, p, (sizeAt_nonneg le pτ fu).trans (all u (mem m))]
  simp only [Matrix.cons_val] at main
  have := exc_nonneg (v.presents T₁ T₂ Y A C) (T₁.K v.pt β ⊔ T₂.K v.pt (update (fun _ => b) i s • cube f))
  grw [← deep, ← low, ← r, up, ← mul_add, area, area] at main
  linear_combination (norm := (apply le_of_eq; simp only [div_pow, q]; field)) main / (T₁.unit * T₂.unit * β.area ^ 2)

theorem Rotates.isotropic (h : Rotates v H) (one : 1 ∈ H) : v.Isotropic H := fun {i s t τ} pτ ps st lt => by
  refine (h.exists_le pτ ps st lt).imp fun c ⟨pc, h⟩ => ⟨pc, fun {R₀ Y A Y' A' ρ} y a y' a' oY oA oY' oA' pρ often ε p 𝒱 le => ?_⟩
  have pt := ps.trans st; have p' := pos_update pτ pt i
  have pθ := pow_pos (div_pos pt (pτ i)) G.m
  let d := sizeAt v 𝒱 τ ⟨⊤, Y', A'⟩ - (t / τ i) ^ G.m * sizeAt v 𝒱 (update τ i t) ⟨⊤, Y', A'⟩
  have field u := Class.sup _ (v.act.mem u a) a'
  obtain ⟨u, m, k⟩ : ∃ u ∈ H, c * ρ * d - ε < sizeAt v 𝒱 τ ⟨v.act u Y, Y', v.act u A ⊔ A'⟩ := by
    by_contra! all
    obtain ⟨R, l, r, o⟩ := On.exists_countable_family (X := ![Y, A]) (Fin.forall_fin_two.2 ⟨oY, oA⟩)
    obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt p (1 + c * ρ * (1 + (t / τ i) ^ G.m))
    obtain ⟨α, h, pad, ne⟩ := (h.and ((eventually_padded r y' a' (by sites) (by sites) pδ).and Cell.thin_ne_zero)).exists
    obtain ⟨T, h, ⟨Z, z, oZ, lZ, pad⟩, m, off⟩ := (h.and_eventually (pad.and (v.fresh_mem.and (v.fresh_disjoint r)))).exists
    obtain ⟨Q, lQ, cQ, oZ⟩ := On.exists_countable oZ
    replace pad {τ : Width} {X A} (p : τ.Pos) (a : v.field A) (x : On R X) (o : On R A) := abs_le.1 <| le_of_tendsto
      ((tendsto_sizeAt (q := ⟨X, ⊥, A⟩ * ⟨T.space, Z, T.K v.pt α⟩) le p (Class.sup _ a (v.field_K m α))).sub
        ((tendsto_sizeAt (q := ⟨X, Y', A ⊔ A'⟩) le p (Class.sup _ a a')).const_mul (T.unit * α.area))).abs
      (le ((eventually_plateau.1 (S.plateau_isCell p)).mono fun _ e => pad e a x o))
    have μ := mul_pos T.unit_pos (area_pos.2 ne)
    replace off := off.union_left (Set.subset_compl_iff_disjoint_right.1 lQ)
    have k := h (x := T.unit * α.area * (d - (1 + (t / τ i) ^ G.m) * δ)) (y := T.unit * α.area * (c * ρ * d - ε + δ)) le (T.countable.union cQ) le_sup_left
      (On.inr oZ) z lZ y a (On.compl (o 0) off) (On.compl (o 1) off) often
      (mul_nonneg μ.le (nonneg_of_mul_nonneg_right (by linarith [(sizeAt_nonneg le pτ (field 1)).trans (all 1 one)]) (mul_pos pc pρ))) (by
        have x := (pad pτ (Class.bot _) (Class.top _) (Class.bot _)).1; have y := (pad p' (Class.bot _) (Class.top _) (Class.bot _)).2
        rw [bot_sup_eq, show ∀ q : JetPiece Ω, ⟨⊤, ⊥, ⊥⟩ * q = q by intro; ext1 <;> simp] at x y
        linear_combination x + (t / τ i) ^ G.m * y) fun u m => by
      linear_combination (pad (X := v.act u Y) pτ (v.act.mem u a) ((v.act u).on y (o 0)) ((v.act u).on a (o 1))).2 + mul_le_mul_of_nonneg_left (all u m) μ.le
    linarith [mul_lt_mul_of_pos_left small μ]
  refine ⟨u, m, ?_⟩
  filter_upwards [le (eventually_plateau.1 (S.plateau_isCell pτ)), le (eventually_plateau.1 (S.plateau_isCell p')),
    ((((tendsto_sizeAt le pτ a').sub ((tendsto_sizeAt le p' a').const_mul _)).const_mul _).sub_const ε).eventually_lt (tendsto_sizeAt le pτ (field u)) k] with f e e' k
  have eq {E} (e : S.IsCell E) : v.sizeOn E ⟨⊤, Y', A'⟩ = v.leaves E Y' A' := by
    rw [Variety.Var.sizeOn, top_sup_eq, v.acts_const_left e a' (Class.top _), Variety.Var.leaves]
  have o := (v.act u).on a oA
  have x : exc ⊤ (v.act u A) = exc ⊤ A := by simpa using (v.act u).exc_apply_apply (X := ⊤) (Class.top _) a
  have m := v.acts_mul (R := R₀ᶜ) (N := ⊤) e a' (Class.top _) (v.act.mem u a) oY' oA' (Class.top _) (by rwa [compl_compl])
  have n := Maass.excess_inf_sup_of_on_compl₂ (Class.top _) o (Class.top _) oA'
  rw [eq e, eq e'] at k
  simp only [pow_unit, inf_top_eq, x, sup_comm A'] at m n
  simp only [Variety.Var.sizeOn, Variety.Var.deep, Variety.Var.leaves, m, n] at k ⊢
  linarith only [k]

end SteinbergForms.Rotation
