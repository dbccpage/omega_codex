import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.FlowRescalesDivisor

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology 𝔸 Far Grand.Scalar Real Finset MeasureTheory FarCycle
open GaussianFoundations.Motives (Qbar)
open scoped Matrix
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {ε δ s r : ℝ}

theorem hasDivisor_of_size {z z' : Auto L} {D : L.Div} {x y : τ → Qbar} {Q} (F : RankTwoForms.Planes.Frame W Q) (e : z.1 = F.act fun i => x i • 1) (o : On ∅ z.1.graph)
    (b : Bdl z.1.graph) (e' : z'.1 = F.act fun i => y i • 1) (b' : Bdl z'.1.graph) (h : W.Size D x) (k : W.Size (-D) y) (inv : ∀ i, y i * x i = 1) : HasDivisor z (-D ⊔ 0) (D ⊔ 0) := by
  have t E : Theta.twistHt E z.1.graph = ddeg ((E + D) ⊔ 0) := by
    rw [Theta.twistHt, e, F.deg_scalar h k inv, ← map_neg, neg_inf, sup_comm]; congr 2 <;> abel
  have ht := t 0; rw [Theta.twistHt_zero, zero_add] at ht
  have sum : -D ⊔ 0 + D = D ⊔ 0 := by rw [sup_add, sup_comm]; simp
  have zero : ddeg D = 0 := by
    have u := Theta.deg_le_snd 0 D b; have w := Theta.deg_le_snd 0 (-D) b'
    rw [map_snd_graph] at u w
    rw [e, F.deg_scalar h k inv] at u; rw [e', F.deg_scalar k (by rwa [neg_neg]) fun i => (mul_comm ..).trans (inv i)] at w
    simp at u w; linarith
  have eq : ddeg (D ⊔ 0) = ddeg (-D ⊔ 0) := by rw [← sum, map_add, zero, add_zero]
  have a := t (-D ⊔ 0); rw [twistHt_eq le_sup_right, sum, sup_right_idem] at a
  refine ⟨o, le_sup_right, le_sup_right, eq, .of_height_le₂ b (ht.trans eq).le, by linarith, ?_⟩
  have c := Theta.deg_elim (-(D ⊔ 0)) 0 z.1.graph
  rw [t, sub_zero, sup_eq_right.2 (neg_add_nonpos_iff.2 le_sup_left), deg] at c
  rw [Auto.graph_inv, lenAt_relSymm le_sup_right b, Reduction.lenAt_fst le_sup_right]
  simp only [Lin.Map.rk_graph, map_neg, map_zero, Nat.card_unique, Nat.cast_one] at c; linarith

def IsRound {K : Type} [Field K] (a : K) : Prop := ∀ σ σ' : K →+* ℂ, ‖σ a‖ = ‖σ' a‖

theorem isRound {K : Type} [Field K] [Subsingleton (NumberField.InfinitePlace K)] (a : K) : IsRound a := fun σ σ' =>
  congrArg (· a) (Subsingleton.elim (NumberField.InfinitePlace.mk σ) (.mk σ'))

theorem hasDivisor_numAt {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {a : K} (z : a ≠ 0) (h : IsRound a) (p : 0 < r) :
    HasDivisor (numAt W e a r) (r • (-W.size (e a) ⊔ 0)) (r • (W.size (e a) ⊔ 0)) := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  have σ : K →+* ℂ := Classical.arbitrary _
  have le : W.size (e a)⁻¹ ≤ -W.size (e a) := by
    rw [← map_inv₀, W.size_eq, W.size_eq, ← sub_nonneg, ← map_neg, ← map_sub]
    refine Wide.divisor_nonneg _ ?_
    rintro (_ | 𝔭)
    · have k {a : K} (z : a ≠ 0) (h : IsRound a) : log (Spot.abs none a) ≤ Module.finrank ℚ K * log ‖σ a‖ :=
        (log_le_iff_le_exp (RankTwoForms.Planes.Logs.abs_pos _ z)).2 (Weil.abs_none_le fun σ' => by rw [Weil.abv_inl, h σ' σ]; exact le_exp_log _)
      have := k (inv_ne_zero z) fun σ σ' => by simp [h σ σ']
      show 0 ≤ -log (Spot.abs none a) - log (Spot.abs none a⁻¹)
      simp only [map_inv₀, norm_inv, log_inv] at this; linarith [k z h]
    show 0 ≤ -log (Spot.abs (some 𝔭) a) - log (Spot.abs (some 𝔭) a⁻¹)
    simp [Spot.abs]
  have smul (D : L.Div) : r • (D ⊔ 0) = r • D ⊔ 0 := Subtype.ext (funext fun v => (mul_max_of_nonneg _ _ p.le).trans (congrArg _ (mul_zero r)))
  rw [smul, smul, smul_neg]
  exact hasDivisor_of_size F (val_numAt z p F) (on_numAt ..) (hasSize_zero.1 (hasSize_numAt W e a p)).1
    (map_inv₀ e a ▸ val_numAt (inv_ne_zero z) p F) (hasSize_zero.1 (hasSize_numAt W e a⁻¹ p)).1 (.pow (e a) (ratio_rounding p))
    ((AllFields.SizeOn.pow (e a)⁻¹ (ratio_rounding p)).mono (smul_neg r (W.size (e a)) ▸ fun v => mul_le_mul_of_nonneg_left (le v) p.le)) (by simp [z])

variable [NeZero n] (H : FarHeight W n) (a : (Fld n)ˣ) (φ : Test (Fin n) ℝ)

open Classical in
theorem tendsto_sites {T : ℕ → Finset (Fin n → ℚ)} (v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ) :
    Tendsto (fun k => (∑ t ∈ T k with (H.dir k).site t ≠ 0, φ (addr (H.side k) t)) / H.side k ^ n) H.𝒰 (𝓝 (∫ x, φ x)) := by
  have zero := (tendsto_pow_atTop (HasField.pos n).ne').comp H.tendsto_side |>.const_div_atTop
  have t := ((tendsto_sum φ H.tendsto_side v).sub (H.tendsto_sum_zero φ T)).sub ((zero (φ 0)).if' (p := (0 ∈ T ·)) (zero 0))
  simp only [Function.comp, ← ite_div, ← sub_div, sub_sub, sub_add_cancel, sub_zero] at t
  exact t.congr fun k => by rw [← sum_filter_add_sum_filter_not (T k) ((H.dir k).site · = 0), add_sub_cancel_left]

theorem eventually_field : ∀ᶠ k in H.𝒰, ∃ f : Fld n →+* H.K k, (H.e k).comp f = embeddingInAlgebraicClosure₂ n := by
  filter_upwards [H.site_mult, (tendsto_sites H _ (H.eventually_covers (Test.mirror (Chain.origin n)))).eventually_ne (b₂ := 0) (by simp)] with k e z
  obtain ⟨t, z, -⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 z).1
  replace z : (H.dir k).site t ≠ 0 := by simp only [mem_filter] at z; exact z.2
  choose f eq using fun c => show ∃ b, H.e k b = embeddingInAlgebraicClosure₂ n c from ⟨(H.dir k).site (mult n c *ᵥ t) / (H.dir k).site t, by simp [e, z]⟩
  have i := (H.e k).injective
  exact ⟨⟨⟨⟨f, i (by simp [eq])⟩, fun _ _ => i (by simp [eq])⟩, i (by simp [eq]), fun _ _ => i (by simp [eq])⟩, RingHom.ext eq⟩

theorem exists_power : ∃ z : Auto H.world, On ∅ z.1.graph ∧ (matrixClass z / H.rho 0 (multGL n a • φ - φ)).Size 0 0 ∧
    H.limit.To (fun k => (numAt W (embeddingInAlgebraicClosure₂ n) a.1 ((∫ x, φ x) * H.side k ^ n)).1.graph) z.1.graph := by
  classical
  obtain ⟨c, h⟩ := exists_height_map_le a.1
  have k k : ∃ b : H.K k, (∃ f : Fld n →+* H.K k, (H.e k).comp f = embeddingInAlgebraicClosure₂ n) → H.e k b = embeddingInAlgebraicClosure₂ n a ∧ hgt b ≤ c := by
    by_cases e : ∃ f : Fld n →+* H.K k, (H.e k).comp f = embeddingInAlgebraicClosure₂ n
    exacts [⟨e.choose a, fun _ => ⟨RingHom.congr_fun e.choose_spec _, h _⟩⟩, ⟨1, (absurd · e)⟩]
  choose b k using k
  replace k := (eventually_field H).mono k
  have deg {k} (l : hgt (b k) ≤ c) (u : ℝ) : Weil.deg |(u * H.side k ^ n) • Weil.logs (b k)| ≤ |u| * (2 * c) * H.unit k := by
    have := pow_pos (H.side_pos k) n; have := (height_nonneg₂ _).trans l
    grw [Weil.deg_abs_smul, deg_abs_logs, l, abs_mul, abs_of_pos (pow_pos (H.side_pos k) n), H.le_unit, mul_right_comm]
  have num : H.IsNumber _ _ := ⟨fun k => hasLogs_powAt (H.e k) (b k) ((∫ x, φ x) * H.side k ^ n), _, k.mono fun k h => deg h.2 _⟩
  refine ⟨_, num.on_number, ?_, H.limit.to_iff.2 ((H.limit.to_iff.1 num.to_number).trans (ultralimit_congr₄ (k.mono fun k h => ?_)))⟩; swap
  · have : b k ≠ 0 := (map_ne_zero (H.e k)).1 (h.1 ▸ (map_ne_zero _).2 a.ne_zero)
    unfold numAt powAt; simp [this, h.1]
  have inv (a : (Fld n)ˣ) t : mult n a.1 *ᵥ (mult n a⁻¹.1 *ᵥ t) = t := by rw [Matrix.mulVec_mulVec, ← map_mul]; simp
  let T k := H.window k ∪ (H.window k).image (mult n a⁻¹.1 *ᵥ ·)
  have v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ := (H.eventually_covers φ).mono fun k h t a b => mem_union_left _ (h t a b)
  have v' : ∀ᶠ k in H.𝒰, Covers (H.side k) ((T k).image (mult n a.1 *ᵥ ·)) ⇑(multGL n a • φ) := (H.eventually_covers _).mono fun k h t l b =>
    mem_image.2 ⟨_, mem_union_right _ (mem_image_of_mem _ (h t l b)), inv a t⟩
  have y := H.origin.isNumber φ v fun _ => hasLogs_powers ..
  have x := H.origin.isNumber _ v' fun _ => hasLogs_powers ..
  have near := (H.origin.size_number_div _ v' x.logs).div (H.origin.size_number_div φ v y.logs)
  rw [div_div_div_comm, ← H.origin.rho_sub, div_eq_mul_inv (matrixClass _), ← matrixClass_inv, ← matrixClass_mul_of_scalar x.on_number, ← div_eq_mul_inv, ← x.number_div y] at near
  refine ((num.size_div (x.div y) (s := 0) fun ε p => ?_).trans near).mono (by simp) (by simp)
  filter_upwards [(((tendsto_sites H φ v).const_sub (∫ x, φ x)).abs.mul_const (2 * c)).eventually_le_const (u := 0 + ε) (by simpa), k, H.site_mult] with k l h e
  refine le_trans (le_of_eq ?_) ((deg h.2 _).trans (mul_le_mul_of_nonneg_right l (H.unit_pos k).le))
  have z : b k ≠ 0 := (map_ne_zero (H.e k)).1 (h.1 ▸ (map_ne_zero _).2 a.ne_zero)
  replace e t : (H.dir k).site (mult n a.1 *ᵥ t) = b k * (H.dir k).site t := (H.e k).injective (by simp [e, h.1])
  congr 2
  rw [sub_mul, div_mul_cancel₀ _ (pow_pos (H.side_pos k) n).ne', sub_smul, sub_right_inj, SmallDir.scalar, SmallDir.scalar,
    sum_image (Function.LeftInverse.injective (inv_inv a ▸ inv a⁻¹)).injOn, sum_filter, ← sum_sub_distrib, sum_smul]
  refine sum_congr rfl fun t _ => ?_
  rw [H.addr_mult, Test.act_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, e]
  by_cases s : (H.dir k).site t = 0 <;> simp [Weil.logs_mul, z, s]

theorem mtx_inv_mul_eq_div {Ω : Lin} [Tensor Ω] {z : Auto Ω} (o : On ∅ z.1.graph) (x) : matrixClass (z⁻¹ * x) = matrixClass x / matrixClass z := by
  rw [matrixClass_mul_of_scalar (Auto.inv_mem o), matrixClass_inv, inv_mul_eq_div]

theorem size_anomaly_iff {x : ℕ → Auto L} {y : Auto H.world} (h : H.limit.To (fun k => (x k).1.graph) y.1.graph) :
    (matrixClass y / H.rho 0 (multGL n a • φ - φ)).Size s δ ↔
      ∀ ε > 0, ∀ᶠ k in H.𝒰, HasSize ((numAt W (embeddingInAlgebraicClosure₂ n) a.1 ((∫ x, φ x) * H.side k ^ n))⁻¹ * x k).1.graph ((s + ε) * H.unit k) (δ + ε) := by
  obtain ⟨z, o, e, t⟩ := exists_power H a φ
  rw [← H.limit.hasSize_iff (H.limit.to_mul (H.limit.to_inv t) h), ← InvertibleMatrixClass.size_matrixClass, mtx_inv_mul_eq_div o]
  exact ⟨fun k => (k.trans (t := 0) (ε := 0) (inv_div (matrixClass z) _ ▸ e.inv)).mono (by simp) (by simp), fun k => by simpa using k.trans e⟩

variable [Arith L]

omit [NeZero n] in
theorem legField_of_invariant (rank : frank n = 1) {x : FarPoint n} (lin : ∀ c t, x.site (mult n c *ᵥ t) = embeddingInAlgebraicClosure₂ n c * x.site t) {ι : Type} [Finite ι]
    {Z : L.Sub ι} (h : invariants (Integers.constants L).incl (x.model (matrices L)) Z) : legField L n Z := by
  have : Subsingleton (Fin (frank n)) := rank ▸ inferInstance
  have k i : ∃ c, x.α i = embeddingInAlgebraicClosure₂ n c * x.site (restrictionCoordinates n 1) := ⟨(restrictionCoordinates n).symm (Pi.single i 1) 0, by
    rw [← lin, mult_restrictionCoordinates, show (restrictionCoordinates n).symm (Pi.single i 1) 0 • (1 : Fin (frank n) → Fld n) = (restrictionCoordinates n).symm (Pi.single i 1) from
      funext fun j => by simp [Subsingleton.elim j 0]]
    simp [FarPoint.site, Pi.single_apply, apply_ite]⟩
  obtain z | z := eq_or_ne (x.site (restrictionCoordinates n 1)) 0
  · exact FarPoint.legField_invariant h fun i => (k i).elim fun _ e => ⟨0, by simp [e, z]⟩
  have e := invariants_eq_of_alike (j := (Integers.constants L).incl) (Growth.alike_smul (W := matrices L) (g := x.g) (α := x.α) (inv_ne_zero z) 0)
  simp only [FarModel.scale_zero] at e
  exact FarPoint.legField_invariant (e.le h) fun i => (k i).imp fun c e => by simp only [Pi.smul_apply, e, smul_eq_mul]; field

theorem exists_values (rank : frank n = 1) (H : FarHeight (matrices L) n) (u : Auto (Sht (matrices L) n)) : ∃ x : ℕ → Auto L, (∀ k, legField L n (x k).1.graph) ∧
    ∀ t, H.limit.To (fun k => (flow t (x k)).1.graph) (H.emb (Sht.flow _ n t u.1.graph)) := by
  obtain ⟨Y, v, m⟩ := Sht.exists_values u.1.graph
  have le : Integers.constants L ≤ legField L n := (thetaCode L).constants_le.trans (intField_le_legField L n)
  have k (X : L.Sub (Unit ⊕ Unit)) : ∃ b : Auto L, legField L n b.1.graph ∧
      (legField L n X → dist X b.1.graph ≤ 2 * (rk (X.comap .inl) + rk (X.comap .inr)) + (1 - rk X)) := by
    by_cases m : legField L n X; swap; exact ⟨1, Auto.one_mem _, (absurd · m)⟩
    obtain ⟨b, m, -, l⟩ := Twisted.exists_extends (R := X) (.of_hasSwaps (k := Integers.constants L) (Integers.hasPackings le_rfl) HasCopies.swaps le) m Set.countable_empty (by simp)
    exact ⟨b, m, fun _ => by rw [dist_eq_two_mul_excess, Lin.Map.rk_graph]; simp only [Nat.card_unique, Nat.cast_one]; linarith⟩
  choose b mem near using k
  have r (f : Mat Unit _) (e : u.1.graph.comap f = ⊥) : Tendsto (fun k => rk ((Y (H.pt k)).comap f)) H.𝒰 (𝓝 0) := by
    have := tendsto_rk_ultralimit H.𝒰 fun k => (Y (H.pt k)).comap f
    rwa [ultralimit_comap, ← v.emb_eq, ← Hom.map_comap, e, Lax.map_bot, rk_bot] at this
  have one := tendsto_rk_ultralimit H.𝒰 fun k => Y (H.pt k)
  rw [← v.emb_eq] at one
  refine ⟨fun k => b (Y (H.pt k)), fun _ => mem _, fun t => FarHeight.to_emb_iff.2 ((v.emb_flow _ t).trans (dist_le_zero.1 ?_))⟩
  refine (le_of_tendsto_of_tendsto (tendsto_dist_ultralimit ..) ((((r _ (Auto.graphIso u).kernel).add (r _ (Auto.graphIso u).slack)).const_mul 2).add (one.const_sub 1))
    (H.site_mult.mono fun k e => ?_)).trans_eq (by simp)
  have y := legField_of_invariant rank (by simpa only [H.site_eq] using e) (m (H.pt k))
  have c := legField_le_closure L n (mem (Y (H.pt k)))
  simpa only [graph_flow c, (frob L t).dist_eq (legField_le_closure L n y) c] using near _ y

end
end FormsAsCovers.Graph.Base
