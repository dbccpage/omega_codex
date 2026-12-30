import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Main

noncomputable section

namespace SteinbergForms.Sheets.Tight
open Fintype (card)
open Lines

section
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Λ : Type} [Fintype Λ] {ε κ : ℝ}
  {Z : ℕ → K.Sub Unit} {M : Λ → K.Sub Unit} {pt : Λ → ℕ} {a : ℕ} {low : ℕ → ℝ → Prop}

def FitsAt (S : Design (card Λ) ε) (pt : Λ → ℕ) (a : ℕ) (M : Λ → K.Sub Unit) (Z : ℕ → K.Sub Unit) (κ : ℝ) (low : ℕ → ℝ → Prop) : Prop :=
  ∃ T : Set Site, T.Countable ∧ (∀ k, On T (M k)) ∧ ∀ j, On T (Z j) ∧ ∃ R, Full K T R ∧
    let l k := S.cut K (ℓ ^ j) R S.s (pt k)
    let r := S.cut K (ℓ ^ j) R S.η a
    rk (sols (val <| l ·) M) = κ ∧ dist ((val r).image (sols (val <| l ·) M)) ((val r).image (Z j)) ≤ S.δ ∧
      ∀ θ > 0, low j θ → loss θ l M ≤ S.δ ∧ loss θ (Option.elim · r l) (Option.elim · ⊥ M) ≤ S.δ

theorem FitsAt.exists_solves {S : Design (card Λ) ε} (h : FitsAt S pt a M Z κ low) (n₀ : ℕ) {θ₀ : ℝ} (pos : 0 < θ₀) :
    ∃ (cond : Λ → Form K) (read : Fin S.n → Form K) (θ : ℕ → ℝ), Problem.Solves ⟨cond, read⟩ ((card Λ + 4) * (2 * S.δ)) κ θ Z ∧ (low n₀ θ₀ → θ n₀ = θ₀) := by
  obtain ⟨T, cT, oM, h⟩ := h
  choose oZ B full count near deep using h
  have cB := Set.countable_iUnion fun j => (B j).sites.countable_toSet
  choose p op np idem range using fun k => exists_proj_off cB (On.mono (oM k) (Set.disjoint_iUnion_right.2 (full · |>.off)).subset_compl_right)
  choose U off cU oU using fun k => (op k).exists_countable
  have along (k) : Along (1 - p k) (M k) := ⟨((aux K _).sub_mem (one_mem _) ⟨np k, op k⟩).1, IsIdempotentElem.one_sub (idem k), fun {x} => by
    rw [← range, map_sub, Lin.Map.sub_apply, sub_eq_zero, Lin.Map.mem_image]
    exact ⟨fun ⟨y, _, e⟩ => e ▸ congr(val $((idem k).symm) y), fun e => ⟨x, trivial, e.symm⟩⟩⟩
  replace cT := cT.union (Set.countable_iUnion cU)
  replace full (j) : Full K (T ∪ ⋃ k, U k) (B j) :=
    ⟨(full j).off.union_left (Set.disjoint_iUnion_left.2 fun k => Set.disjoint_iUnion_right.1 (Set.subset_compl_iff_disjoint_right.1 (off k)) j), (full j).one⟩
  replace oZ (j) := On.mono (oZ j) (T.subset_union_left (t := ⋃ k, U k))
  choose R f using fun k => exists_full K (S.poly (σ := σ) k) (fun _ => inferInstance) cT
  choose g g' mg fill using fun k => S.exists_fill (f k) S.fill
  have δ0 := S.δ_pos
  have large {Λ : Type} [Fintype Λ] (l : Λ → Bop K) (M) : ∀ᶠ θ in atTop, loss θ l M ≤ S.δ := ((tendsto_test_atTop ..).const_sub _).eventually_le_const (by simpa)
  have pick {q : ℝ → Prop} {p : Prop} (h : p → q θ₀) (k : ∀ᶠ θ in atTop, q θ) : ∃ θ > 0, q θ ∧ (p → θ = θ₀) := by
    by_cases x : p
    exacts [⟨_, pos, h x, fun _ => rfl⟩, by simpa [x] using ((eventually_gt_atTop 0).and k).exists]
  choose θ θ0 loss first using fun j => pick (q := fun θ => loss θ _ M ≤ _ ∧ loss θ _ _ ≤ _) (deep j _ pos) ((large ..).and (large ..))
  let s (e) : Problem (Form K) := ⟨fun k => .const _ (along k).norm_le * S.form K R S.s (pt k) e, fun m => stage (g · m) (mg · m |>.1.1) * S.form K R S.η a e⟩
  have solves {e : ℕ → ℕ} {n} (h : ∀ k j (ζ : Cl), IsPrimitiveRoot ζ (ℓ ^ (n + j)) → IsPrimitiveRoot (ζ ^ e k) (ℓ ^ j)) :
      (s e).Solves ((card Λ + 4) * (2 * S.δ)) κ (θ <| · + n) (Z <| · + n) := by
    refine ⟨by positivity, ⟨⟨0, Nat.pos_of_mul_pos_left (S.D_pos.trans_le S.fill)⟩⟩, fun _ => θ0 _, fun k => (S.steady R _ _ e).mul fun _ => (along k).norm_le,
      fun m => (S.steady R _ _ e).mul (mg · m |>.1.1), fun j => (eventually_ge_atTop (j + n)).mono fun k le ζ prim => ?_⟩
    replace prim := h k (k - (j + n)) ζ (by convert prim using 2; omega)
    obtain ⟨u, mu, v, mv, uv, match'⟩ := S.exists_matches cT (f k) (full (j + n)) prim (pow_sub_mul_pow _ le)
    replace match' (s c) : Matches _ (2 * S.δ) _ _ _ _ := let ⟨a, b, c⟩ := match' s c
      ⟨a.trans S.thin, b.imp fun _ => .imp_right S.thin.trans', c.imp fun _ => .imp_right S.thin.trans'⟩
    have mem (s c) : ordOp K (R k) (S.toric k s c (ζ ^ e k)) ∈ aux K _ := ⟨S.norm_toric _ _ _ (root_mem prim.1), (on_ordOp ..).mono (f k).off.subset_compl_left⟩
    rw [← count (j + n)]
    exact (lineReads along (θ0 _) (loss _).1 (loss _).2 (on_power ..) (norm_power _).le
      (by simpa only [Full.op_apply, map_cutMat, Shape.cut] using (full (j + n)).op_mem ⊥ fun i => cutMat _ _ (S.η * ℓ ^ (j + n) * block S.β i) a) (oZ _) (near _)).transfer (on_power ..) (oZ _)
      (fun k => .sub .one ((oU k).mono (Set.subset_union_of_subset_right (Set.subset_iUnion U k) T))) mu mv uv (fun _ => mem ..) (fun _ => match' ..) (mem ..) (match' ..)
      (mg k) (fill k)
  exact ⟨_, _, θ, solves (e := 1) (n := 0) (by simp), first n₀⟩

end

open GaussianFoundations Maass Maass.Legs Maass.Legs.Exact RankTwoForms Filter Topology SteinbergRankThree
open GaussianFoundations.Motives (Qbar)
open SteinbergRankThree.Line.Stretch (marked)

theorem exists_linear_height (c : ℕ) : ∃ H, ∀ {τ L} [World L] (W : AllFields τ L) {w : τ → ℕ} (B : Chart fun i => Fin (w i)) (n : τ → ℕ) {q : ℝ}, 0 ≤ q →
    (∀ᶠ i in τ.𝒰, w i + 1 ≤ q * τ.N i) →
      Bdl (op (rational W) B fun i => cutMat ℚ _ (n i) c).graph ∧ ht (op (rational W) B fun i => cutMat ℚ _ (n i) c).graph ≤ q * H := by
  let I := Σ N : ℕ, Fin (N + 1) × Fin (N + 1) × ℕ
  have short (f : ∀ x : I, Fin (x.1 + 1)) : Blocks.Jet.Short (fun x : I => x.1) (f ·) := ⟨1, fun x => (f x).is_le.trans (by simp [Blocks.size_eq])⟩
  have tame := Blocks.Jet.TamePoly.pow (K := ℚ) .X (short (·.2.1))
  obtain ⟨D, h⟩ := (tame_sub tame (.mul (.pow (.X - .C c) (short (·.2.2.1))) (tame_div (k := (·.2.2.1)) tame c))).coeff (k := (·.2.2.2))
  refine ⟨(D ⊔ 0).sum fun _ c => c, fun {τ _} _ W w B n q q0 l => ?_⟩
  have k : ∀ᶠ i in τ.𝒰, ∀ v a b, Spot.abs v (cutMat ℚ (w i) (n i) c a b) ≤ Real.exp ((q • (D ⊔ 0)) v * τ.N i) := l.mono fun i long v a b => by
    refine le_trans (le_of_eq ?_) ((h v ⟨w i, ⟨b, by omega⟩, ⟨min (n i) (w i), by omega⟩, a⟩).trans (Real.exp_le_exp.2 ?_))
    · simp only [← Polynomial.modByMonic_eq_sub_mul_div, cutMat, Matrix.of_apply]
      obtain l | l := le_total (n i) (w i)
      · rw [min_eq_left l]
      have e {m} (l : w i ≤ m) := (Polynomial.modByMonic_eq_self_iff (p := .X ^ b.1) ((Polynomial.monic_X_sub_C (c : ℚ)).pow m)).2
        (Polynomial.degree_lt_degree (by simpa [-map_natCast] using b.2.trans_le l))
      rw [min_eq_right l, e l, e le_rfl]
    · simp only [Blocks.size_eq, Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul, Finsupp.zero_apply, Nat.cast_add_one]
      exact (mul_le_mul (le_max_left _ 0) long (by positivity) (le_max_right ..)).trans_eq (by ring)
  refine ⟨Wide.bdl_graph _ B ⟨_, k⟩, ((W.wide _).ht_graph_le B ⟨_, k⟩ (D := q • (D ⊔ 0)) (fun v c l => k.mono fun i k a b => by grw [k, l.lt])
    (smul_nonneg q0 le_sup_right)).trans (by simp [W.unit_wide, Finsupp.sum_smul_index, Finsupp.mul_sum])⟩

theorem eventually_block (τ : Scale) {β : ℝ} {m : ℕ} (p : 0 < β) (q : 0 < m) : ∀ᶠ i in τ.𝒰, (m * block β i : ℕ) + 1 ≤ 2 * (m * β) * τ.N i :=
  ((((IsLen.floor (τ := τ) p.le).add (.const 1)).mul m).add (.const 1)).2.eventually_le_const (u := 2 * (m * β)) (by simpa [two_mul] using by positivity) |>.mono
    fun i h => mod_cast (div_le_iff₀ (Nat.cast_pos.2 (τ.N_pos i))).1 h

variable {O : Origin}

theorem exists_fitsAt [SteinbergRankThree.Datum] (S : O.Stretch) {X : Marked ℚ O.L} {a : ℕ} (top : X a = ⊤) {pt : X.support → ℕ} (hpt : ∀ b, pt b = b.1) :
    ∃ H : ℝ, ∀ {ε D γ Y} (d : Design (card X.support) ε), IsStep X a (d.s * d.β) D Y → 0 < γ → d.δ = 31 / d.D → 0 < d.η → d.η ≤ d.D → D ≤ d.D * d.β →
      d.D * d.β + (X.support.card + 1) * (d.η * d.β) < D + γ → (∀ q > 0, exc (step (rational S.W) (marked S.Λ X) (q * (d.s * d.β)) a (q * (D + γ)))
        (step (rational S.W) (marked S.Λ X) (q * (d.s * d.β)) a (q * (D - γ))) ≤ 31 / d.η) →
      ∃ t : ℕ → RankTest S.L, (∀ j, Bdl (t j).2.2.2 ∧ ht (t j).2.2.2 ≤ 2 * (d.D * ℓ ^ j * d.β) * H) ∧ ∀ᶠ x in keeping S,
        FitsAt d pt a (fun b => x.2.point (marked S.Λ X b)) (fun j => x.2.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ j) Y))
          (d.s / d.D * count (rational S.W) (marked S.Λ X) 1 (d.D / d.s))
          fun j θ => rk ((t j).2.2.2.map (t j).2.2.1) ≤ ValuedField.test θ (t j).2.2.1 (x.2.point (t j).2.2.2) + d.δ := by
  choose H height using exists_linear_height
  refine ⟨∑ b, H (pt b) + ∑ b : Option _, H (b.elim a pt), fun {ε D γ Y} d h γ0 hδ η0 le lo hi near => ?_⟩
  have β0 := d.β_pos; have D0 := d.D_pos; have s0 := pos_of_mul_pos_left h.s_pos β0.le
  obtain ⟨T, -, cT, oT⟩ := (marked S.Λ X).exists_on (R := .univ) fun b => (exists_on (marked S.Λ X b)).elim fun _ h => On.mono h.2 (Set.subset_univ _)
  choose B P off one sites whole width cut using fun j => exists_polys (rational S.W) β0 (Nat.mul_pos D0 (NeZero.pos (ℓ ^ j))) cT
  let c (j s c) := op (rational S.W) (B j) fun i => cutMat ℚ _ (s * ℓ ^ j * block d.β i) c
  let M (b : X.support) := marked S.Λ X b
  replace height (j s b) : Bdl (c j s b).graph ∧ ht (c j s b).graph ≤ 2 * (d.D * ℓ ^ j * d.β) * H b :=
    height b S.W _ _ (by positivity) (mod_cast eventually_block S.τ β0 (Nat.mul_pos D0 (NeZero.pos (ℓ ^ j))))
  have h₁ (j) := ht_relation (M := M) (fun b => height j d.s (pt b)) fun _ => Marked.neutral ..
  have h₂ (j) := ht_relation (l := (Option.elim · (c j d.η a) (c j d.s <| pt ·))) (M := (Option.elim · ⊥ M)) (H := fun b => 2 * (d.D * ℓ ^ j * d.β) * H (b.elim a pt))
    (Option.forall.2 ⟨height .., fun _ => height ..⟩) (Option.forall.2 ⟨Neutral.bot, fun _ => Marked.neutral ..⟩)
  choose t bdl sum test using fun j => exists_test .fst .fst (h₁ j).1 (h₂ j).1
  refine ⟨t, fun j => ⟨bdl j, (sum j).trans_le ((add_le_add (h₁ j).2 (h₂ j).2).trans_eq (by simp only [mul_add, Finset.mul_sum]))⟩, ?_⟩
  let c' (x : Σ 𝒱, GroundField S 𝒱) (j) := d.cut x.2.K (ℓ ^ j) (outer (B j) x.1)
  have kept (j s b) : Kept (c j s b).graph fun x => (c' x j s b).val.graph := .of_forall fun x => by
    have := point_op x.2 (B j) fun i => cutMat ℤ _ (s * ℓ ^ j * block d.β i) b
    simp only [map_cutMat] at this; exact this (cut ..).2
  have sol (j) := Kept.sols (fun b => kept j d.s (pt b)) M
  have image {j V V'} (h : Kept V V') : Kept ((c j d.η a).image V) fun x => (c' x j d.η a).val.image (V' x) := ((h.comap _).inf (kept ..)).map _
  filter_upwards [eventually_countable_forall.2 fun j => Eventually.and (sol j) (.and (image (j := j) (sol j))
      (image (j := j) (.self (S.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ j) Y))))),
    eventually_countable_forall.2 fun j => Kept.relation (fun b => kept j d.s (pt b)) M, eventually_countable_forall.2 fun j =>
      Kept.relation (l := (Option.elim · (c j d.η a) (c j d.s <| pt ·))) (l' := fun x b => Bop.val (b.elim (c' x j d.η a) (c' x j d.s <| pt ·)))
        (Option.forall.2 ⟨kept .., fun _ => kept ..⟩) (Option.elim · ⊥ M)] with x k r₁ r₂
  refine ⟨T, cT, fun _ => x.2.point.on (oT _), fun j => ?_⟩
  have q0 : (0 : ℝ) < (ℓ ^ j : ℕ) := mod_cast NeZero.pos _
  have eq := h.eq S (Flow.line.real (Real.log ℓ) ^ j)
  rw [show Flow.line.exp (Flow.line.real (Real.log ℓ) ^ j) = (ℓ ^ j : ℕ) by simp [Flow.exp, Real.exp_nat_mul, Real.exp_log (one_pos.trans Bop.one_lt)]] at eq
  have o (b) : On (P j).sitesᶜ (marked S.Λ X b) := sites j ▸ On.mono (oT b) (off j).subset_compl_right
  have scale (n : ℕ) : (n * ℓ ^ j : ℕ) * d.β = (ℓ ^ j : ℕ) * (n * d.β) := by push_cast; ring
  have same : sols (c j d.s <| pt ·) M = (P j).sols (marked S.Λ X) ((ℓ ^ j : ℕ) * (d.s * d.β)) := Lin.Sub.ext fun v => by
    simp only [sols, (P j).mem_sols o, whole, c, (cut ..).1, hpt, scale, Lin.Sub.mem_inter, Lin.Map.mem_preimage, Lin.Sub.mem_top, true_and]
    exact ⟨fun h b => (em (X b = ⊤)).elim (fun m => by simp [m]) fun _ => h ⟨b, by simpa⟩, fun h b => h b⟩
  have unit := eq_inv_of_mul_eq_one_left (a := (P j).unit) (b := (P j).width) (by simp [← Polys.rk_whole, whole])
  replace width := (width j).trans (scale _)
  refine ⟨x.2.point.on ((congrArg (On T ·) eq).mpr (on_step oT)), outer (B j) x.1, ⟨off j, Lin.Map.graph_injective ?_⟩, ?_, ?_, ?_⟩
  · have := point_op x.2 (B j) fun _ => 1
    simp only [Matrix.map_one _ (map_zero _) (map_one _), one] at this
    rw [← this .one, ← Lin.Map.ofMat_one, ← Lin.Map.ofMat_one, Lin.Map.graph_ofMat, Lin.Map.graph_ofMat]
    exact x.2.neutral.map_relOfMat
  · refine (congrArg rk (k j).1).symm.trans ?_
    have := Line.Scales.out (S.W.wide (algebraMap ℚ Qbar)) (marked S.Λ X) (d.D / d.s) (mul_pos q0 h.s_pos)
    rw [show (ℓ ^ j : ℕ) * (d.s * d.β) * (d.D / d.s) = (P j).width by rw [width]; field_simp] at this
    rw [Spec.rk_eq, same, rk_sols _ o, this, unit, width]; field_simp
  · refine (congrArg₂ dist (k j).2.1 (k j).2.2).ge.trans ((Spec.dist_le ..).trans ?_)
    rw [same, eq, show c j d.η a = _ from (cut ..).1, scale]
    have pos : 0 < d.η * d.β := by positivity
    refine (dist_jets (P j) (x := (ℓ ^ j : ℕ) * (D - γ)) (y := (ℓ ^ j : ℕ) * (D + γ)) o (by simp [top]) (by positivity) (by rw [width]; gcongr) ?_ ?_
      ⟨by gcongr; linarith, by gcongr; linarith⟩).trans ?_
    iterate 2 rw [width, Line.Stretch.support_marked]; nlinarith
    rw [unit, width]; grw [near _ q0, hδ]; exact le_of_eq (by field_simp)
  intro θ θ0 low
  have loss {Λ : Type} [Fintype Λ] {l : Λ → Bop x.2.K} {M R} (e : x.2.point R = relation (Bop.val <| l ·) M)
      (h : rk (R.map .fst) ≤ ValuedField.test θ .fst (x.2.point R) + d.δ) : loss θ l M ≤ d.δ := by
    rw [loss, ← e]; linarith [sub_nonneg.1 (x.2.point.testLoss_nonneg .fst R)]
  exact (test j _ θ0 low).imp (loss (r₁ j)) (loss ((r₂ j).trans (congrArg _ (funext (Option.forall.2 ⟨Lax.map_bot _, fun _ => rfl⟩)))))

end SteinbergForms.Sheets.Tight
