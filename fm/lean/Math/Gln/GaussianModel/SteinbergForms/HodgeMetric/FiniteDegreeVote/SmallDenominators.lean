import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.FilledFibre
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Main

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations Maass RankTwoForms Filling Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P ι Γ : Type} [Fintype ι] [Group Γ] (Y : Fibre n K) {Ψ Ψ' D D' H : Filling.Divisor n}
  {ε ε' δ δ' : ℝ} {a t : ι → Y.Pt → Bop K} {A B : Y.Pt → K.Sub ι} {𝓕 : Set (Weight Y.Pt)}

def Fraction (A : Y.Pt → K.Sub ι) (a t : ι → Y.Pt → Bop K) (Ψ D : Filling.Divisor n) (ε δ : ℝ) : Prop := ∃ c ∈ Y.forms (D - Ψ), ∃ f ∈ Y.forms D,
  1 - ε ≤ Y.gauss.mean (fun y => (c y).rank) ∧ Y.gauss.mean (fun y => exc (col (fun i => a i * c - t i * f) y).range (A y)) ≤ δ

theorem rank_smul (g : Equiv.Perm Site) (c : Bop K) : (g • c).rank = c.rank := by
  rw [Bop.rank, Bop.val_perm, Lin.Map.range, ← (perm g).map_top, ← Hom.map_image]; simp [-Hom.map_image, Bop.rank]

theorem col_smul (g : Equiv.Perm Site) (a : ι → P → Bop K) (y) : (col (g • a) y).range = perm g (col a y).range := by
  rw [show col (g • a) y = (perm g).onMap (col a y) by simp only [← toMap_eq, Bop.perm_toMap]; rfl, Hom.map_image]; simp

omit [SteinbergRankThree.Datum] in
theorem excess_perm₃ {K : Lin} [Tensor K] (g : Equiv.Perm Site) (A B : K.Sub ι) : exc (perm g A) (perm g B) = exc A B := by simp

theorem off_smul {c : P → Bop K} {R U : Set Site} {g : Equiv.Perm Site} (o : ∀ y, (c y).On R) (d : Disjoint U (g '' R)) : Off U (g • c) := fun y => by
  rw [Pi.smul_apply, Bop.On, Bop.val_perm, ← Hom.map_graph]; exact On.compl (On.image (o y) g) d

theorem exists_unit (d : D.Ample) (e : 0 < ε) : ∃ c, Acts Y D c ∧ 1 - ε ≤ Y.gauss.mean fun y => (c y).rank := by
  have p : 0 < rk (Y.frame D) := (mul_pos Y.unit_pos (pow_pos (Finset.prod_pos fun k _ => lt_max_of_lt_left (d k)) _)).trans_eq (Y.rk_frame D).symm
  obtain ⟨x, m, -, l⟩ := exists_solution Y (μ := Empty) (D := fun _ : Unit => D) (F := 0) (a := 0) (j := ()) (fun _ => d) nofun le_rfl
    (fun z _ => ⟨fun _ => z, rfl, nofun⟩) (mul_pos p e)
  obtain ⟨R, c, o⟩ := Y.exists_on (m ())
  obtain ⟨g, d⟩ := Site.exists_disjoint c Y.countable
  exact ⟨_, ⟨Y.perm_mem g (m ()), off_smul o d⟩, le_of_mul_le_mul_left (by simp only [Pi.smul_apply, rank_smul]; linarith) p⟩

theorem col_mul (a : ι → P → Bop K) (c y) : (col (a · * c) y).range = (col a y).image (Bop.val (c y)).range := by
  rw [← Lin.Map.image_comp]; congr 1; ext; simp

variable {Y}

theorem Sections.fraction {Z} (h : Sections Y D A Z) (d : D.Ample) (d' : (D - Ψ).Ample) (ha : ∀ i, Acts Y Ψ (a i)) (ht : ∀ i, Acts Y 0 (t i)) (e : 0 < δ)
    (l : rk (Y.frame D) * (Y.gauss.mean (fun y => rk (A y)) + Y.gauss.mean fun y => exc (col a y).range (A y ⊔ (col t y).range)) - rk Z <
      rk (Y.frame (D - Ψ)) * ε) : Fraction Y A a t Ψ D ε δ := by
  rw [← sub_sub_cancel D Ψ] at ha; rw [← sub_self D] at ht
  have s := top.push h (g := .of fun i (_ : Unit) => t i) fun i _ => ht i
  have x := (top.push s (g := .of fun i (_ : Unit) => a i) fun i _ => ha i).rk_le d
  have y := (top.pull h (g := .of fun i (_ : Unit) => t i) fun i _ => ht i).rk_le d
  set τ := acts Y D D (.of fun i (_ : Unit) => t i)
  set α := acts Y (D - Ψ) D (.of fun i (_ : Unit) => a i)
  have p := excess_preimage_eq_excess_image₂ τ ((Y.frame D).right Unit) Z
  have q := excess_preimage_eq_excess_image₂ α ((Y.frame _).right Unit) (Z ⊔ τ.image ((Y.frame D).right Unit))
  rw [excess_eq_rank_sub_rank_inf₂, exc, sup_comm (Lin.Map.image ..)] at p q
  have r := congrArg Y.gauss.mean (funext fun y => (excess_eq_rank_sub_rank_inf₂ ..).symm.trans (excess_preimage_eq_excess_image₂ (col t y) ⊤ (A y)))
  simp only [exc, Weight.map_sub, sup_comm (Lin.Map.range _)] at r l
  obtain ⟨c, m, small, rank⟩ := h.solve (E := (cond · (D - Ψ) D)) (g := .of fun i k => cond k (a i) (-t i)) (j := true)
    (X := ((Y.frame _).right Unit ⊓ α.preimage (Z ⊔ τ.image ((Y.frame D).right Unit))).map (.pull ((), ·))) (Bool.forall_bool.2 ⟨d, d'⟩)
    (fun i => Bool.forall_bool.2 ⟨⟨neg_mem (ht i).1, (neg_mem (ht i).mem).2⟩, ha i⟩) (map_le_iff.2 fun x m => Lin.Sub.mem_comap.2 (by dsimp +instances only [cond] at x ⊢; simpa using mem_right.1 m.1 ()))
    (fun _ m => by
      obtain ⟨z, k, rfl⟩ := Lin.Sub.mem_map.1 m
      obtain ⟨v, mem, _, k, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 k.2)
      obtain ⟨w, -, rfl⟩ := Lin.Map.mem_image.1 k
      refine ⟨Bool.rec (fun p => w ((), p)) fun p => z ((), p), by simp, ?_⟩
      simp only [Fintype.sum_bool]; dsimp +instances only [cond]
      convert mem; rw [eq_sub_of_add_eq e]; simp [α, τ, acts, (ht _).act_neg, sub_eq_add_neg]) (lt_min e (half_pos (sub_pos.2 l)))
  refine ⟨_, m true, _, m false, (lt_of_mul_lt_mul_left ?_ (rk_nonneg (Y.frame (D - Ψ)))).le, le_of_eq_of_le ?_ (small.trans inf_le_left)⟩
  · replace rank := (rk_map_eq (by simp [funext_iff, Unique.forall_iff])).ge.trans (rank.trans (add_le_add le_rfl inf_le_right))
    dsimp only [cond] at rank
    simp only [rk_right, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Weight.const, Weight.IsMean.mass_eq] at p q r
    linarith [congr(rk (Y.frame D) * $r)]
  · congr! with y i; simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

namespace Fraction

theorem mono (h : Fraction Y A a t Ψ D ε δ) (l : ε ≤ ε') (k : δ + Y.gauss.mean (fun y => exc (A y) (B y)) ≤ δ') : Fraction Y B a t Ψ D ε' δ' :=
  have ⟨c, m, f, n, p, q⟩ := h; ⟨c, m, f, n, by linarith, by grw [← k, ← q, ← Weight.map_add]; exact Weight.mono _ fun _ => excess_triangle₄ ..⟩

theorem of_mul {e} (h : Fraction Y A (a · * e) t Ψ' D ε δ) (m : e ∈ Y.forms (Ψ' - Ψ)) (l : 1 - ε' ≤ Y.gauss.mean fun y => (e y).rank) :
    Fraction Y A a t Ψ D (ε' + ε) δ :=
  have ⟨c, k, f, n, p, q⟩ := h; ⟨e * c, by simpa using Y.mul_mem m k, f, n, mean_rank_mul Y l p, by simpa only [mul_assoc] using q⟩

theorem raise (h : Fraction Y A a t Ψ D ε δ) (d : (D' - D).Ample) (e : 0 < ε') : Fraction Y A a t Ψ D' (ε + ε') δ := by
  obtain ⟨c, k, f, n, p, q⟩ := h
  obtain ⟨e, m, l⟩ := exists_unit Y d e
  refine ⟨c * e, by simpa using Y.mul_mem k m.1, f * e, by simpa using Y.mul_mem n m.1, mean_rank_mul Y p l,
    (Weight.mono _ fun y => excess_mono₃ (fun _ m => ?_) le_rfl).trans q⟩
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
  exact Lin.Map.mem_image.2 ⟨Bop.val (e y) x, trivial, by ext; simp⟩

theorem kill {θ 𝓖} {ρ : Y.Pt → ℝ} (h : Fraction Y A a t Ψ D ε δ) (likely : Likely Y θ 𝓖) (d : (D' - D).Ample) (l : ∀ᶠ y in 𝓖, exc (A y) (B y) ≤ ρ y)
    (pos : ∀ y, 0 ≤ ρ y) (bdd : Bdd ρ) (small : δ + Y.gauss.mean ρ < δ') : Fraction Y B a t Ψ D' (ε + θ) δ' := by
  obtain ⟨c, k, f, n, p, q⟩ := h
  obtain ⟨e, m, r, σ, _, pos', tiny, z⟩ := likely _ l _ d _ (sub_pos.2 small)
  refine ⟨c * e, Y.mul_mem' k m, f * e, Y.mul_mem' n m, mean_rank_mul Y p r, ?_⟩
  simp only [← mul_assoc, ← sub_mul, col_mul]
  generalize col (fun i => a i * c - t i * f) = x at q ⊢
  refine (Y.gauss.mean.mono_ae (g := fun y => exc (x y).range (A y) + ρ y + σ y) (z.mono fun y z => ?_)).trans (by rw [Weight.map_add, Weight.map_add]; linarith)
  by_cases good : exc (A y) (B y) ≤ ρ y
  · grw [Lin.Map.image_mono _ le_top, excess_triangle₄ _ (A y), good, ← pos', add_zero]
  · grw [excess_le_rk₂, Lin.Map.rk_image_le, ← z good, ← pos, ← exc_nonneg]; simp [Bop.rank]

theorem of_perm (g : Equiv.Perm Site) (h : Fraction Y (fun y => perm g (A y)) (g • a) (g • t) Ψ D ε δ) : Fraction Y A a t Ψ D ε δ := by
  obtain ⟨c, k, f, n, p, q⟩ := h
  refine ⟨_, Y.perm_mem g⁻¹ k, _, Y.perm_mem g⁻¹ n, by simpa only [Pi.smul_apply, rank_smul], le_of_eq_of_le (congrArg _ (funext fun y => ?_)) q⟩
  have e (a : ι → Y.Pt → Bop K) : exc (col a y).range (A y) = exc (col (g • a) y).range (perm g (A y)) := by
    rw [col_smul, excess_perm₃]
  rw [e]; congr 3; ext1; simp [smul_sub]

theorem of_move (T : Y.Toric Γ) (g) (h : Fraction Y (A ∘ T.move g) (a · ∘ T.move g) (t · ∘ T.move g) (Ψ.mapDomain (g.2 • ·)) D ε δ) (near : Approx Y 𝓕 A)
    (le : Y.gauss.mean ∈ 𝓕) (lim : Y.gauss.mean.map (T.move g) ∈ 𝓕) (ha : ∀ i, a i ∈ Y.forms Ψ) (ht : ∀ i, t i ∈ Y.forms 0) :
    Fraction Y A a t Ψ (D.mapDomain (g⁻¹.2 • ·)) ε δ := by
  obtain ⟨c, k, f, n, p, q⟩ := h
  replace k := T.move_mem g⁻¹ k; replace n := T.move_mem g⁻¹ n
  rw [Finsupp.mapDomain_sub, ← Finsupp.mapDomain_comp, show ((g⁻¹.2 • ·) ∘ (g.2 • ·) : Wall _ → _) = id by ext1; simp, Finsupp.mapDomain_id] at k
  have back (y) : T.move g⁻¹ (T.move g y) = y := by simp [← T.move_mul, T.move_one]
  refine ⟨_, k, _, n, le_of_le_of_eq (by simpa only [Function.comp, back, Bop.rank] using p) (Approx.mean_rk T le (Approx.val k) lim),
    (Approx.mean_excess_move T le (Approx.range (D := D.mapDomain (g⁻¹.2 • ·)) (g := .of fun i (_ : Unit) => a i * c ∘ T.move g⁻¹ - t i * f ∘ T.move g⁻¹)
      fun i _ => sub_mem (by simpa using Y.mul_mem (ha i) k) (by simpa using Y.mul_mem (ht i) n)) near lim).ge.trans
        (le_of_eq_of_le (congrArg _ (funext fun y => ?_)) q)⟩
  congr 2; ext; simp [back]

end Fraction

@[simp] theorem deg_mapDomain (b : Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]) : deg (D.mapDomain (b • ·)) = deg D :=
  Finsupp.linearCombination_mapDomain ..

variable {G : DimGroup} [MulAction G P] {S : Variety K G P} [S.Generating] {F : S.Ground} {φ : Y.Pt → P}

theorem Chow.fraction_off (h : Chow Y 𝓕 F φ H) (T : Y.Toric Γ)
    (equiv : ∀ u : G, ∃ g, Y.gauss.mean.map (T.move g) ∈ 𝓕 ∧ ∀ᶠ y in Y.gauss.mean.ae, φ (T.move g y) = u • φ y) (L : ℝ) (e : 0 < ε) :
    ∃ κ > 0, ∀ {η : ℝ} {U N Q μ} {ι : Type} [Fintype ι] {a t : ι → Y.Pt → Bop K} {Ψ D δ}, 0 < η → 0 < δ → IsTwig F U N Q (κ * η + κ * η) μ → U.Countable →
      Disjoint Y.sites U → F.const N → Approx Y 𝓕 (Q ∘ φ) → Fintype.card ι * μ ≤ L → (∀ k, deg Ψ k ∈ Set.Icc 0 (L * η)) → (∀ k, deg Ψ k + η ≤ deg D k) →
      (∀ i, Acts Y Ψ (a i)) → (∀ i, Acts Y 0 (t i)) → Y.gauss.mean (fun y => exc (col a y).range ((Q (φ y)).pow ι ⊔ (col t y).range)) ≤ κ →
        Fraction Y (fun y => (Q (φ y)).pow ι) a t Ψ D ε δ := by
  let V (x : Width) (s : ℝ) := (∏ k, max (x k + 2 + s) 0) ^ (n - 1)
  obtain ⟨θ, θ₀, rare⟩ := ((isCompact_Icc (a := (0 : Width)) (b := fun _ => 3 * L)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun θ x => max θ (V x 0 * θ) < ε / 6) fun x _ => (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const (by positivity)).exists_gt
  obtain ⟨C, C₀, M, M₀, main⟩ := Setup.exists_near h.chow θ₀
  obtain ⟨κ, κ₀, small⟩ := ((isCompact_Icc (a := (0 : Width)) (b := fun _ => 3 * L)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun κ x => M * (V x (6 * C * κ) - V x 0) * L + V x 0 * (κ + κ) < ε / 6) fun x _ =>
      (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const (by positivity)).exists_gt
  refine ⟨κ, κ₀, fun {η U N Q μ ι _ a t Ψ D δ} η₀ δ₀ twig count off const near card range big ha ht onto => ?_⟩
  obtain ⟨B, rfl⟩ : ∃ B, η = 3 * B := ⟨η / 3, by ring⟩
  have B₀ : 0 < B := by linarith
  have ample := h.ample (fun k => (range k).1) B₀
  let R := h.degrees fun k => (ample k).le
  obtain ⟨τ, τ₀, tiny⟩ := exists_pos_mul_lt (lt_min κ₀ (half_pos δ₀)) (Fintype.card ι)
  obtain ⟨u, A, 𝓖, ρ, likely, deficit, ⟨mem, mean⟩, close⟩ := main R twig count off const (by positivity) B B₀ _ (half_pos τ₀)
  obtain ⟨g, lim, equiv⟩ := equiv u
  obtain ⟨ρ, bdd, pos, mean, close⟩ : ∃ ρ : Y.Pt → ℝ, Bdd ρ ∧ (∀ y, 0 ≤ ρ y) ∧ Y.gauss.mean ρ < min κ (δ / 2) ∧
      ∀ᶠ y in 𝓖 ⊓ Y.gauss.mean.ae, dist ((A y).pow ι) ((Q (φ (T.move g y))).pow ι) ≤ ρ y := by
    have bdd : Bdd ρ := .of_mem mem
    refine ⟨fun y => Fintype.card ι * (ρ y + τ / 2), by fun_prop, fun y => by have := (mem y).1; positivity, tiny.trans_le' ?_, ?_⟩
    · rw [Weight.const_mul, Weight.map_add]; grw [show Y.gauss.mean ρ ≤ _ from mean]; simp
    · filter_upwards [mem_inf_of_left close, mem_inf_of_right equiv] with y (l : dist _ (Q (u • φ y)) ≤ _) (e : _ = _)
      grw [e, ← l]; simp
  rw [lt_min_iff] at mean
  obtain ⟨c, unit, rank⟩ := exists_unit Y (D := Ψ + B • H - Ψ.mapDomain (g.2 • ·)) (ε := ε / 3) (fun k => by simpa [h.deg_eq]) (by positivity)
  replace onto : Y.gauss.mean (fun y => exc (col (a · ∘ T.move g * c) y).range ((A y).pow ι ⊔ (col (t · ∘ T.move g) y).range)) ≤ κ + κ + θ := by
    have move := Approx.mean_excess_move T h.le (Approx.range (g := .of fun i (_ : Unit) => a i) fun i _ => (ha i).1)
      ((Approx.pow near).sup (.range (g := .of fun i (_ : Unit) => t i) fun i _ => (ht i).1)) lim
    refine (likely.ae.mean_le (g := fun y => exc (col a (T.move g y)).range ((Q (φ (T.move g y))).pow ι ⊔ (col t (T.move g y)).range) + ρ y)
      (close.mono fun y l => ?_) fun y => ?_).trans (by rw [Weight.map_add]; exact add_le_add (add_le_add (move.trans_le onto) mean.1.le) le_rfl)
    · grw [← l, dist_comm, ← excess_le_dist₂, ← excess_sup_right_le (Lin.Sub.pow ..) _ (col t (T.move g y)).range, ← excess_triangle₄, col_mul]
      exact excess_mono₃ (Lin.Map.image_mono _ le_top) le_rfl
    · grw [excess_le_rk₂, Lin.Map.range, Lin.Map.rk_image_le, ← pos, ← exc_nonneg]; simp
  have u₀ : 0 < Y.unit * (B ^ 2) ^ (n - 1) := mul_pos Y.unit_pos (by positivity)
  have vol (s) : R.vol (B + B * s) = Y.unit * (B ^ 2) ^ (n - 1) * V (deg Ψ · / B) s := by
    have e (k) : deg (Ψ + B • H + (B + B * s) • H) k = B * (deg Ψ k / B + 2 + s) := by simp [h.deg_eq]; field_simp; ring
    have m (x) : max (B * x) 0 = B * max x 0 := by simp [mul_max_of_nonneg, B₀.le]
    exact (Y.rk_frame _).trans (by simp only [Filling.Divisor.volume, e, m, V, Fin.prod_univ_two, mul_pow]; ring)
  have gain := mul_nonneg M₀.le (sub_nonneg.2 (R.vol_mono B₀ (b := B * (6 * C * κ)) (by positivity)))
  rw [show C * _ = B * (6 * C * κ) by ring] at deficit
  replace deficit := ((R.pow_le (κ := ι) B₀ A).trans (mul_le_mul_of_nonneg_left deficit (by simp))).trans
    (le_of_eq_of_le (by rw [Nat.card_eq_fintype_card, mul_left_comm]) (mul_le_mul_of_nonneg_left card gain))
  replace onto := mul_le_mul_of_nonneg_left onto (a := R.vol B) (rk_nonneg _)
  have mem : (deg Ψ · / B) ∈ Set.Icc 0 fun _ => 3 * L := ⟨fun k => div_nonneg (range k).1 B₀.le, fun k => (div_le_iff₀ B₀).2 (by linarith [(range k).2])⟩
  replace rare := max_lt_iff.1 (rare _ mem)
  replace small := mul_lt_mul_of_pos_left (add_lt_add (small _ mem) rare.2) u₀
  have narrow : rk (Y.frame (Ψ + B • H + B • H - (Ψ + B • H))) = Y.unit * (B ^ 2) ^ (n - 1) := by
    rw [Y.rk_frame]; simp [Filling.Divisor.volume, h.deg_eq, B₀.le]
  have frac : Fraction Y (fun y => (A y).pow ι) (a · ∘ T.move g * c) (t · ∘ T.move g) (Ψ + B • H) (Ψ + B • H + B • H) (ε / 3) (δ / 2) := by
    by_contra no
    have l := number_le.2 fun Z s => le_sub_comm.1 <| not_lt.1 fun l => no <| Sections.fraction s (h.ample (fun k => (ample k).le) B₀)
      (fun k => by simpa [h.deg_eq]) (fun i => ⟨by simpa using Y.mul_mem (T.move_mem g (ha i).1) unit.1, fun y => Class.HasMap.comp ((ha i).2 _) (unit.2 y)⟩)
        (fun i => ⟨by simpa using T.move_mem g (ht i).1, fun _ => (ht i).2 _⟩) (half_pos δ₀) l
    have zero := vol 0
    rw [mul_zero, add_zero] at zero
    rw [narrow] at l
    change _ ≤ R.vol B * _ - _ at l
    change R.vol B * Y.gauss.mean _ - _ ≤ _ at deficit
    rw [zero] at l deficit onto; rw [vol] at deficit; linarith
  replace frac := (frac.of_mul unit.1 rank).kill (δ' := δ) (D' := Ψ + B • H + B • H + (B / 2) • H) (B := (fun y => (Q (φ y)).pow ι) ∘ T.move g) likely.ae
    (fun k => by simpa [h.deg_eq]) (close.mono fun _ => (excess_le_dist₂ ..).trans) pos bdd (by linarith [mean.2])
  exact ((frac.of_move T g (Approx.pow near) h.le lim (ha · |>.1) (ht · |>.1)).raise (ε' := ε / 6) (fun k => by simp [h.deg_eq]; linarith [big k])
    (by positivity)).mono (by linarith [rare.1]) (by simp)

theorem Chow.fraction (h : Chow Y 𝓕 F φ H) (M : Y.Toric Γ)
    (equiv : ∀ u : G, ∃ g, Y.gauss.mean.map (M.move g) ∈ 𝓕 ∧ ∀ᶠ y in Y.gauss.mean.ae, φ (M.move g y) = u • φ y) (L : ℝ) (e : 0 < ε) :
    ∃ κ > 0, ∀ {η : ℝ} {T T' : Frame K G P} {α β : Cell G} {ι : Type} [Fintype ι] {a t : ι → Y.Pt → Bop K} {Ψ D δ}, 0 < η → 0 < δ → T ∈ F.frames → T' ∈ F.frames →
      Disjoint T.sites T'.sites → S.Fits T α → S.Fits T' β → α ≠ 0 → β ≠ 0 → (∀ k, T.width k ≤ κ * η) → (∀ k, T'.width k ≤ κ * η) →
      Fintype.card ι * (T.unit * α.area * (T'.unit * β.area)) ≤ L → (∀ k, deg Ψ k ∈ Set.Icc 0 (L * η)) → (∀ k, deg Ψ k + η ≤ deg D k) →
      (∀ i, a i ∈ Y.forms Ψ) → (∀ i, t i ∈ Y.forms 0) → Y.gauss.mean (fun y => exc (col a y).range ((T.box T' (φ y) α β).pow ι ⊔ (col t y).range)) ≤ κ →
        Fraction Y (fun y => (T.box T' (φ y) α β).pow ι) a t Ψ D ε δ := by
  obtain ⟨κ, κ₀, main⟩ := h.fraction_off M equiv L e
  refine ⟨κ, κ₀, fun {η T T' α β ι _ a t Ψ D δ} η₀ δ₀ m m' d f f' z z' w w' card range big ha ht onto => ?_⟩
  have on {D c} (m : c ∈ Y.forms D) : ∀ᶠ R in Site.large, ∀ y, (c y).On R :=
    have ⟨_, c, o⟩ := Y.exists_on m; (Site.eventually_subset c).mono fun _ l y => On.mono (o y) l
  obtain ⟨R, c, sub, oa, ot⟩ := Site.exists_large ((Site.eventually_subset (T.countable.union T'.countable)).and
    ((eventually_all.2 fun i => on (ha i)).and (eventually_all.2 fun i => on (ht i))))
  obtain ⟨g, off⟩ := Site.exists_disjoint c Y.countable
  replace m := F.move_mem m g; replace m' := F.move_mem m' g
  have box (x) : perm g ((T.box T' x α β).pow ι) = ((T.move g).box (T'.move g) x α β).pow ι := by simp [Frame.box]
  have near : Approx Y 𝓕 (((T.move g).box (T'.move g) · α β) ∘ φ) := by
    unfold Function.comp Frame.box
    exact ((h.approx m (f.move g)).inf (.const (T'.move g).space)).sup ((Approx.const (T.move g).space).inf (h.approx m' (f'.move g)))
  have twig := isTwig_box m m' ((Set.disjoint_image_iff g.injective).2 d) (f.move g) (f'.move g) z z' w w'
  have acts {D} {a : ι → Y.Pt → Bop K} (m : ∀ i, a i ∈ Y.forms D) (o : ∀ i y, (a i y).On R) (i) : Acts Y D ((g • a) i) := by
    rw [Pi.smul_apply]; exact ⟨Y.perm_mem g (m i), off_smul (o i) off⟩
  refine .of_perm g ?_
  simp only [box]
  replace main := @main η _ _ _ _ ι _ (g • a) (g • t) Ψ D δ η₀ δ₀ twig ((T.move g).countable.union (T'.move g).countable)
    (off.mono_right (by rw [Frame.move_sites, Frame.move_sites, ← Set.image_union]; exact Set.image_mono sub))
  refine main (Class.inf _ (F.const_space m) (F.const_space m')) near (by simpa only [Frame.move_unit] using card) range big (acts ha oa) (acts ht ot) ?_
  refine (Weight.congr _ fun y => ?_).trans_le onto
  rw [col_smul, col_smul, ← box, ← Hom.map_sup, excess_perm₃]

end SteinbergForms.HodgeMetricFramesVote
