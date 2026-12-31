import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.CentralFrobenius
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.StripVolume

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {O V : Set G} {A : 𝓢.F.Sub Unit} {δ : ℝ} {ψ : Profile 𝔾} {N : ℕ} {l : Filter 𝓢.B.Rat}

theorem scaling_apply (φ : Z × Addrˣ) (u : Gt) : (scaling φ).app ψ u = Z.exp φ.1 * ψ (Gt.conj φ.2 u) :=
  congrArg (Z.exp φ.1 * ψ ·) ((Gt.conj φ.2⁻¹).symm_apply_eq.2 (Subtype.ext (by simp [mul_assoc])))

theorem conj_frobPair (j : ℕ) (u : G) : Gt.conj (x.frobPair ^ (3 * j)).1.2 (G.toGt u) = G.toGt (slopeAt x.s ^ j * u * (slopeAt x.s ^ j)⁻¹) := by
  have law {H : Type} [Group H] {c s a : H} (u) (k : ∀ h, Commute c h) (e : c * s = a) : s * u * s⁻¹ = a * u * a⁻¹ := by
    rw [← (k (s * u * s⁻¹)).mul_inv_cancel, ← e]; group
  exact Subtype.ext (law u.1 (contraction_central j) (congrArg (·.1.2) (contraction_mul (x := x) j)))

variable (x) in
theorem exists_profile (pos : 0 < ψ 1) (cpt : IsCompact V) (sub : tsupport ψ ⊆ G.toGt '' V) : ∃ m > 0, ∀ (j : ℕ) (k : G), ∃ χ : Profile 𝔾,
    χ ≤ (scaling (x.frobPair ^ (3 * j) * shift x k⁻¹).1).app ψ ∧ m ≤ χ.area ∧ tsupport χ ⊆ (fun u => G.toGt (k * u * k⁻¹)) '' strip x.s V j := by
  obtain ⟨m, m₀, area⟩ := exists_le_area x.s pos
  refine ⟨m, m₀, fun j k => ?_⟩
  obtain ⟨χ, val⟩ : ∃ χ : Profile 𝔾, ∀ u : Gt, χ u = (x.p : ℝ) ^ (3 * j) * min (ψ u) (ψ (Gt.conj (x.frobPair ^ (3 * j)).1.2 u)) :=
    ⟨(x.p : ℝ) ^ (3 * j) • ψ ⊓ (scaling (x.frobPair ^ (3 * j)).1).app ψ, fun u => by
      change min (max _ 0 * ψ u) ((scaling _).app ψ u) = _
      rw [scaling_apply, exp_frobPair, mul_min_of_nonneg, max_eq_left] <;> positivity⟩
  have moved (u : Gt) : (scaling (shift x k⁻¹).1).app χ u = χ (Gt.conj k.1⁻¹ u) := (scaling_apply ((1 : Z), k.1⁻¹) u).trans (by simp)
  refine ⟨(scaling (shift x k⁻¹).1).app χ, fun u => ?_, ?_, closure_minimal (fun u n => ?_)
    ((cpt.inter_right (cpt.isClosed.preimage (by fun_prop))).image (G.isOpenEmbedding_toGt.continuous.comp (by fun_prop))).isClosed⟩
  · change (scaling _).app χ u ≤ (scaling ((x.frobPair ^ (3 * j)).1.1 * 1, (x.frobPair ^ (3 * j)).1.2 * k.1⁻¹)).app ψ u
    rw [moved, val, scaling_apply, mul_one, exp_frobPair]
    refine mul_le_mul_of_nonneg_left ((min_le_right ..).trans_eq (congrArg ψ (Subtype.ext ?_))) (by positivity)
    simp only [Gt.val_conj, mul_assoc, mul_inv_rev]
  · rw [Scaling.area_app, show (scaling (shift x k⁻¹).1).scale = 1 by change Z.exp 1 = 1; simp, one_pow, one_mul]
    exact area j χ fun u => by rw [val, conj_frobPair]
  · rw [Function.mem_support, moved, val] at n
    obtain ⟨a, b⟩ := lt_min_iff.1 ((le_min (ψ.nonneg _) (ψ.nonneg _)).lt_of_ne' (right_ne_zero_of_mul n))
    obtain ⟨v, m, e⟩ := sub (subset_tsupport ψ a.ne')
    refine ⟨v, ⟨m, (G.isOpenEmbedding_toGt.injective.mem_set_image (s := V)).1 (sub (subset_tsupport ψ ?_))⟩, Subtype.ext ?_⟩
    · rw [← conj_frobPair, e]; exact b.ne'
    · change k.1 * (G.toGt v).1 * k.1⁻¹ = _; rw [e, Gt.val_conj]; group

theorem eventually_le_ord (steady : Steady l A δ) (δ₀ : 0 < δ) {Δ : Cell 𝓢.F} {A'} (f : Follows 𝓢.V.const Δ A' (δ / 6)) :
    ∀ᶠ y in l, ∀ (y' : 𝓢.B.Rat) (w : 𝓢.B.Arc), y'.x A' = y.x A → w.centre.gap y A ≤ δ / 3 → Δ.order y' w ≤ w.ord δ A (y.x A) := by
  obtain ⟨t, d, c, c₀, test⟩ := 𝓢.hasPackings.exists_excess_eq A' A
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (a := δ / 6) (by positivity) c
  refine (steady t η pos).mono fun y h y' w e gap => le_ord_of (ε := δ / 6) (by positivity) fun θ p le => ?_
  have a := f _ y' w θ p le
  have b := (w.centre.gap_swap y' A').trans_le ((centre_le p).trans a)
  rw [e] at a b
  have := mul_le_mul_of_nonneg_left (h w.centre w.toPt (by linarith) w.centre_le) c₀
  linarith [test w.toPt, test w.centre, excMod_triangle (w.j (y.x A)) (w.x A') (w.x A) p, reducedExcess_le_excess (w.x A') (w.x A) p,
    (excess_triangle₄ (w.centre.x A') _ (w.centre.x A)).trans (add_le_add b gap)]

variable (M : Multiplicity 𝓢.V) (δ₀ : 0 < δ) (level : ∀ u ∈ G.level N, exc A (𝓢.ρ.toAction (G.toGt u) A) ≤ δ / 12)
include M δ₀ level

theorem exists_piece (steady : Steady l A δ) (law : ∀ n : ℕ, ∀ᶠ y in l, y.x (𝓢.act (x.frobPair ^ n) A) = y.x A) :
    ∃ m > 0, ∃ V, IsCompact V ∧ ∀ (j) (k : G.level N) (𝒜 : Finset (𝓢.F.Sub Unit)), ∀ ε > 0, ∃ Γ : Cell 𝓢.F, Γ.Valid 𝓢.V.toPolarised ∧ M.Fills Γ m ∧
      ∀ᶠ y in l, ∀ w, Γ.order (y.move 𝓢.ρ (G.toGt k)) w ≠ 0 → Γ.order (y.move 𝓢.ρ (G.toGt k)) w ≤ w.ord δ A (y.x A) ∧
        ∃ u ∈ strip x.s V j, ∀ X ∈ 𝒜, w.centre.gap (y.move 𝓢.ρ (G.toGt (k * u))) X ≤ ε := by
  have cont := G.isOpenEmbedding_toGt.continuous
  have a : ∀ᶠ u in 𝓝 (1 : G), ∀ k ∈ G.level N, G.toGt (k * u * k⁻¹) ∈ interior 𝓢.S.nhd :=
    G.isCompact_level.eventually_forall_of_forall_eventually fun k _ =>
      (cont.comp (by fun_prop : Continuous fun z : G × G => z.2 * z.1 * z.2⁻¹)).tendsto' (1, k) 1 (by simp) (interior_mem_nhds.2 𝓢.S.nhd_mem)
  have b : ∀ᶠ u in 𝓝 (1 : G), exc A (𝓢.ρ.toAction (G.toGt u) A) ≤ δ / 12 :=
    ((continuous_excess₃ continuous_const ((𝓢.ρ.continuous A).comp cont)).tendsto' 1 0 (excess_eq_zero₂.2 (𝓢.ρ.one_apply A).ge)).eventually_le_const (by positivity)
  obtain ⟨V, v, near, cpt⟩ := local_compact_nhds (a.and b)
  obtain ⟨ψ, Δ, pos, sub, small, vΔ, van, fol⟩ := exists_follows 𝓢.field_eq {A} (ε := δ / 6) (by positivity) (U := G.toGt '' V)
    (G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds v)
  obtain ⟨m, m₀, profile⟩ := exists_profile x pos cpt sub
  refine ⟨m / 2, half_pos m₀, V, cpt, fun j k 𝒜 ε e => ?_⟩
  obtain ⟨χ, le, area, sub⟩ := profile j k
  have carries := 𝓢.carries (x.frobPair ^ (3 * j) * shift x k.1⁻¹)
  have inside : tsupport χ ⊆ interior 𝓢.S.nhd := sub.trans (Set.image_subset_iff.2 fun u m => (near m.1).1 k k.2)
  obtain ⟨Γ, vΓ, van', C, -, loc⟩ := Cell.exists_local 𝓢.v 𝓢.field_eq (subset_interior_iff_mem_nhdsSet.1 inside) (𝒜.finite_toSet.insert A).isCompact
    (δ := min ε (δ / 6)) (by positivity)
  obtain ⟨E, vE, -, -, fills⟩ := Cell.exists_fills 𝓢.v 𝓢.field_eq (inside.trans interior_subset) one_half_pos
  replace fills := fills M (Γ := Γ.inf (Δ.map _)) one_pos ⟨vΓ, vΔ.map carries⟩ (by simpa using van'.inf ((van.map carries small).mono le))
  refine ⟨_, ?_, fun B y a f l => le_trans (by norm_num; linarith) (fills B y a f l), ?_⟩
  · exact ⟨⟨vΓ, vΔ.map carries⟩, vE⟩
  filter_upwards [law (3 * j), eventually_le_ord steady δ₀ ((fol A (by simp)).act (x.frobPair ^ (3 * j) * shift x k.1⁻¹))] with y law h w n
  obtain ⟨θ, p, deep⟩ := exists_ofReal_le n C
  obtain ⟨_, inside, gap⟩ := loc _ w θ p (deep.trans (inf_le_left.trans inf_le_left))
  obtain ⟨u, mem, rfl⟩ := sub inside
  replace gap (X) (m : X ∈ insert A (𝒜 : Set _)) : w.centre.gap (y.move 𝓢.ρ (G.toGt (k * u))) X ≤ min ε (δ / 6) := by
    have := (centre_le p).trans (gap X m)
    rwa [← 𝓢.ρ_eq, Rat.move_x, ← 𝓢.ρ.mul_apply, ← map_mul, inv_mul_cancel_right] at this
  refine ⟨inf_le_left.trans (inf_le_right.trans (h _ w ?_ ?_)), u, mem, fun X m => (gap X (.inr m)).trans inf_le_left⟩
  · rw [Rat.move_x, ← law]; refine congrArg (y.x ·) ((𝓢.act.mul_apply _ (shift x k) A).symm.trans ?_)
    rw [map_inv, inv_mul_cancel_right]
  · have gap := (gap A (.inl rfl)).trans inf_le_right
    have tri := w.centre.gap_le y (y.move 𝓢.ρ (G.toGt (k * u))) A
    have : exc (y.x A) ((y.move 𝓢.ρ (G.toGt (k * u))).x A) ≤ δ / 6 := by
      rw [Rat.move_x, map_mul, 𝓢.ρ.mul_apply]
      exact ((y.x.excess_spec_le ..).trans (excess_triangle₄ ..)).trans
        ((add_le_add (near mem.1).2 (((𝓢.ρ.toAction (G.toGt u)).toPoint.excess_spec_le ..).trans (level k k.2))).trans_eq (by ring))
    linarith

theorem Zeros.jacobian (h : Zeros 𝓢 O A δ) (steady : Steady ((typical x.s x.𝒟.emb ⊓ 𝓟 {a | a.γ ∈ O}).map fun a : Periodic _ _ => 𝓢.cm a.y) A δ)
    (law : ∀ (y : CMPoint) (n : ℕ), y.Ordinary x.𝒟.emb x.s → (𝓢.cm y).x (𝓢.act (x.frobPair ^ n) A) = (𝓢.cm y).x A) :
    Jacobian x.s x.𝒟.emb O (fun (t : Test 𝓢) y => t.eval (share 𝓢 y)) N := by
  classical
  intro U u c c₀
  obtain ⟨_, C, -, h⟩ := h
  obtain ⟨c', c₁, h⟩ := h U u
  obtain ⟨m, m₀, V, cpt, piece⟩ := exists_piece M δ₀ level steady fun n => eventually_map.2 (.of_forall fun a => law _ n a.ordinary)
  obtain ⟨R, big⟩ := exists_nat_gt ((C + 1 + 1) ^ 2 / (c' * (c / 2) * m))
  refine ⟨R, V, cpt, fun j k tests ε e => ?_⟩
  choose Γ valid fills good using fun i => piece j (k i) (tests.image (·.1.1)) _ (half_pos e)
  obtain ⟨d, -, deg⟩ := Degree.of_finite (Letters.Finite.sum (s := .univ) fun i _ => (valid i).finite_letters)
  filter_upwards [h, eventually_not_many_slice_compl (eventually_inf_principal.1 (eventually_map.1 (eventually_all.2 good))) u (half_pos c₀),
    ((tendsto_thickness x).mul_const d).eventually_le_const (u := 1) (by simp)] with n h few thin Y sub many
  obtain ⟨s, mem, card, ⟨a, b, da, fb, iso⟩, -⟩ := h _ (Set.sdiff_subset.trans sub) _
    ((mul_div_right_comm c _ 2 ▸ many.split (Set.subset_sdiff_union ..)).resolve_right few)
  have each (y) (m : y ∈ s) : ∃ a : Periodic x.s x.𝒟.emb, a.y = y ∧ _ :=
    let ⟨a, o, k⟩ := sub (mem m).1; ⟨a, k.2, (not_not.1 fun bad => (mem m).2 ⟨a, bad, k⟩) o⟩
  by_contra! far
  obtain ⟨t, t₀, db⟩ := Degree.exists_smul fb one_pos
  have D := (da.add db).add ((deg.smul (thickness x n)).mono thin)
  rw [Finset.smul_sum] at D
  have order (y i) := ((valid i).isOrder ((𝓢.cm y).move 𝓢.ρ (G.toGt (k i)))).smul (thickness x n)
  have sum (y) (m : y ∈ s) := sum_mult_le M (h := thickness x n • (·.ord δ A ((𝓢.cm y).x A))) D.finite (order y) (fun i i' ne w z' => by
    obtain ⟨a, rfl, good⟩ := each y m
    by_contra z
    obtain ⟨-, v, p, q⟩ := good i w (right_ne_zero_of_smul (a := thickness x n) z)
    obtain ⟨-, v', p', q'⟩ := good i' w (right_ne_zero_of_smul (a := thickness x n) z')
    obtain ⟨t, m, lt⟩ := far _ (mem m).1 i i' ne v p v' p'
    have near {g : G} (q : ∀ X ∈ tests.image (·.1.1), w.centre.gap ((𝓢.cm a.y).move 𝓢.ρ (G.toGt g)) X ≤ ε / 2) :
        dist (w.centre.type (t.1.1, 𝓢.B.c t.1.2)) (t.eval (share 𝓢 (G.toGt g • a.y))) ≤ ε / 2 := by
      rw [share_smul, share_eq (.of_ordinary a.ordinary), t.eval_smul_of]
      exact (w.centre.abs_type_sub_gap ((𝓢.cm a.y).move 𝓢.ρ (G.toGt g)) ..).trans (q _ (Finset.mem_image_of_mem _ m))
    exact lt.not_ge ((dist_triangle_left ..).trans ((add_le_add (near q) (near q')).trans_eq (add_halves ε))))
    (fun i w => by
      obtain ⟨a, rfl, good⟩ := each y m
      exact mul_le_mul_right (le_of_not_gt fun lt => lt.not_ge (good i w lt.ne_bot).1) _) .univ le_add_self
  obtain ⟨e, G', o, apart, k⟩ := isolated_mono iso fun y m => (sum y m).1
  have le := M.sum_le_of_isolated D.finite ⟨e, G', o, apart, k⟩ (fun y _ => Order.sum fun i _ => order y i) t₀ le_rfl (o.mono (le_add_right le_self_add))
  rw [Finset.sum_congr rfl fun y m => congrArg _ (inf_eq_right.2 (k y m).2.1)] at le
  have := (Finset.sum_le_sum fun y m => le_trans (Finset.sum_le_sum fun i _ => (fills i).scale (valid i) (thickness_pos (x := x) n) _ _ _ D.finite
    (le_add_left (Finset.single_le_sum_of_canonicallyOrdered (f := fun i => thickness x n • (Γ i).letters) (Finset.mem_univ i)))) (sum y m).2).trans
      (le.trans (D.mult_le M (o.mono (le_add_right le_self_add))))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_fin] at this
  refine big.not_ge ((le_div_iff₀ (by positivity)).2 ?_)
  grw [← this, ← card]; exact le_of_eq (by linear_combination -(R * c' * c / 2 * m) * sq_thickness (x := x) n)

end SteinbergRankThree.Gauss.Parabolic
