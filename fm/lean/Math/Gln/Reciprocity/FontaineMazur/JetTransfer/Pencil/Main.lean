import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Family
import Gln.Reciprocity.FontaineMazur.JetTransfer.ShortIntervals

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

open Plane Bundle

variable [Fintype T] [DecidableEq T] {ι : Type} {l : Filter ι} {n : ι → ℝ} (large : Tendsto n l atTop)
  {L : ∀ i, Line G.toBundle V (n i)} {𝔩 : HeightOneSpectrum (𝓞 F)} {e : ℝ} (he : 0 < e) {z : T → 𝓞 F}
include large he

theorem separated_line (inj : z.Injective) {s : Finset T} (h : ∀ γ ∈ s, ∀ γ' ∉ s, z γ - z γ' ∉ 𝔩.asIdeal) :
    Separated (e • V 𝔩) l (fun i => (n i)⁻¹) (fun i γ => (L i).sub (.some (z γ))) s := fun a δ ε ha hδ hε => by
  filter_upwards [large.eventually_ge_atTop (Fintype.card T * a)] with i room
  have hn := (L i).pos
  rw [inf_eq_univ (L i) s, inf_eq_univ (L i) sᶜ, smul_smul]
  refine (contact_line_le (L i) (c := fun γ => .some (z γ)) (OnePoint.coe_injective.comp inj) room (by positivity) ha.le le_rfl
    (fun γ => by split_ifs <;> and_intros <;> linarith) fun γ γ' lt lt' => ?_).trans (by simp; positivity)
  have out := h γ (by by_contra c; simp [c, ha.not_gt] at lt) γ' fun c => by simp [c, ha.not_gt] at lt'
  refine Int.cast_nonpos.2 ((𝔩.ord_algebraMap_eq_multiplicity (a := z γ - z γ') fun c => out (c ▸ zero_mem _)).trans_le ?_)
  rw [multiplicity_eq_zero_of_not_dvd (by simpa using out)] <;> simp

variable [Registers G] {W : ReceivesPaths X G V} {ℓ : ℕ} [Fact ℓ.Prime] (family : ∀ i, HasFamily W ℓ 𝔩 (L i))
include family

theorem onLine (inj : z.Injective) :
    (pencil W ℓ).OnLine (e • V 𝔩) l (fun i => (n i)⁻¹) (fun i γ => (L i).sub (.some (z γ))) z := fun κ a δ ε hκ ha hδ hε => by
  classical
  obtain ⟨C, hC, close⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun γ => eventually_all.2 fun γ' =>
    eventually_ge_atTop (Line.closeness 𝔩 (.some (z γ)) (.some (z γ'))))).exists
  obtain ⟨ε', hε', small⟩ := exists_pos_mul_lt hε (2 * Fintype.card T * (Fintype.card T + 1) * a)
  have lim := tendsto_const_div_atTop_nhds_zero_nat a
  obtain ⟨N, hN, h1, h2⟩ := ((eventually_gt_atTop 0).and (((lim.div_const κ).eventually_le_const (by simpa : _ < ε')).and
    ((lim.mul_const (2 * C * Fintype.card T ^ 3)).eventually_le_const (by rw [zero_mul]; positivity : _ < δ * e * ε')))).exists
  have hσ : 0 < a / N := by positivity
  obtain ⟨t, ht, h⟩ := exists_family W ℓ 𝔩 hκ hσ (lt_min hε (mul_pos hσ hε'))
  filter_upwards [large.eventually_ge_atTop (t + Fintype.card T * a), large.eventually_ge_atTop (2 * a),
    large.eventually_ge_atTop (2 * t)] with i room na nt
  have hn := (L i).pos
  obtain ⟨H, hH⟩ := h (family i) (mul_pos hδ he) na nt (insert .infty (univ.image fun γ => .some (z γ)))
  have at_point (γ) := hH (.some (z γ)) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ γ)))
  rw [smul_smul]
  refine ⟨isJets_line _ (c := fun γ => .some (z γ)) (OnePoint.coe_injective.comp inj) (by linarith), H, fun s f c step => ?_,
    fun γ => ⟨fun r x h1 h2 => ((at_point γ).follows r x h1 h2).trans (by grw [min_le_left]; rfl),
      ((at_point γ).cod_le _ le_rfl).trans (by grw [min_le_left]; rfl)⟩⟩
  refine (generates (N := N) at_point (hH _ (mem_insert_self ..)) hκ hσ ht (mul_pos hδ he) inj (by field_simp) room hC close h1 h2
    (min_le_right ..) s f c step).trans ?_
  grw [← small, card_le_univ s, card_le_univ s]

variable [l.NeBot] {c : 𝓞 F} {κ σ d : ℝ}

omit he in
theorem Plane.lengthMod_B_le (hκ : 0 < κ) (pos : 0 < 𝔩.ord (c : F)) (hσ : 0 < σ) (le : σ ≤ 1) :
    lengthMod (σ ^ 2 • V 𝔩) (B W ℓ κ (.some 0)) (B W ℓ κ (.some c)) ≤ size (σ ^ 2 • V 𝔩) * (σ * (1 + 6 / κ)) := by
  classical
  have hd : 0 < σ ^ 2 := by positivity
  obtain ⟨t, ht, h⟩ := exists_family W ℓ 𝔩 hκ hσ (show 0 < σ * (σ / κ) by positivity)
  obtain ⟨i, room⟩ := (large.eventually_ge_atTop (2 * (t + σ))).exists
  have hn := (L i).pos
  obtain ⟨H, hH⟩ := h (a := σ) (family i) hd (by linarith) (by linarith) {.infty, .some 0, .some c}
  have hδ := depth_pos V 𝔩 hd
  have up := (generates (z := fun _ : Unit => 0) (N := 1) (C := 0) (fun _ => hH _ (by simp)) (hH _ (by simp)) hκ hσ ht hd
    (Function.injective_of_subsingleton _) (by simp) (by simp; linarith) le_rfl (by simp [Line.closeness]) le_rfl
    (by simp; positivity) le_rfl {()}).cod_le hδ ((w W ℓ κ (.some c)).step (-σ))
  have inside := (hH (.some c) (by simp)).inside 0 le_rfl (by simp)
  have σ0 : 0 ≤ σ - σ ^ 2 := by nlinarith
  have binomial := (L i).red_le 𝔩 (c := .some c) (c' := .some 0) σ0 hd.le hd.le
    (le_mul_of_one_le_right hd.le (by simp only [Line.closeness, sub_zero]; exact_mod_cast pos))
  have lower := lengthMod_lower_step W ℓ hκ hσ (.some c) hδ
  simp only [inf_singleton, sum_singleton, card_singleton, Nat.cast_one, sub_add_cancel, zero_add] at up binomial inside
  generalize (w W ℓ κ (.some c)).step (-σ) = B' at *
  generalize σ ^ 2 • V 𝔩 = δ at *
  have hs := size_pos hδ
  have low := (val_mono (sup_le_sup_left (G.tensor.red_sup_le hδ.le binomial (le_refl (B'.red δ))) (H.red δ))).trans
    (val_sup_le_add _ le_rfl)
  have near := (lengthMod_le hδ.le H _).trans (mul_le_mul_of_nonneg_left ((relVal_mono le_rfl (sup_le_sup
    (G.tensor.left_mono ((L i).antitone (.some c) (sub_le_self σ hd.le))) inf_le_right)).trans inside) hs.le)
  rw [Sub.val_red hδ.le, G.tensor.val_sup, val_sub _ _ σ0 (by linarith), G.dim_eq] at low
  have eq := relVal_eq_val_sup_sub ((B W ℓ κ (.some 0)).red δ) (B'.red δ)
  rw [Sub.val_red hδ.le, G.dim_eq] at eq
  have tri := lengthMod_triangle δ (B W ℓ κ (.some 0)) B' (B W ℓ κ (.some c))
  have β0 : 0 ≤ val B' := by simpa using val_mono (bot_le : ⊥ ≤ B')
  refine le_of_mul_le_mul_left ?_ (show 0 < (n i)⁻¹ * σ by positivity)
  unfold lengthMod at *
  linear_combination size δ * up + low + near - size_mul_cod hδ H (G.tensor.left ((L i).sub (.some 0) σ) ⊔ G.tensor.right B') +
    (n i)⁻¹ * σ * (tri + lower + eq + size_mul_cod hδ (B W ℓ κ (.some 0)) B' + size δ * σ * β0)

omit he in
theorem Plane.cod_A_le (hκ : 0 < κ) (pos : 0 < 𝔩.ord (c : F)) (hd : 0 < d) (hσ : 0 < σ) :
    d * cod (d • V 𝔩) (A W ℓ κ (.some c)) (B W ℓ κ (.some 0)) ≤
      (1 + σ) * 𝔩.ord (c : F) * (κ * degree ℓ + σ ^ 2) + d * σ * (1 + 2 / κ) := by
  classical
  obtain ⟨t, ht, h⟩ := exists_family W ℓ 𝔩 hκ hσ (show 0 < σ ^ 2 by positivity)
  have hv : (0 : ℝ) < 𝔩.ord (c : F) := mod_cast pos
  have lim := tendsto_natCast_atTop_atTop.atTop_mul_const hσ
  obtain ⟨N, hN, h1, h2⟩ := ((eventually_gt_atTop 0).and (((lim.atTop_mul_const hσ).eventually_ge_atTop t).and
    ((lim.atTop_mul_const (show 0 < (1 + σ) * 𝔩.ord (c : F) by positivity)).eventually_ge_atTop d))).exists
  have b0 : 0 < N * σ := by positivity
  obtain ⟨i, room⟩ := (large.eventually_ge_atTop (2 * (t + N * σ))).exists
  have hn := (L i).pos
  obtain ⟨H, hH⟩ := h (a := N * σ) (family i) hd (by linarith) (by linarith) {.some 0, .some c}
  have hδ := depth_pos V 𝔩 hd
  have hV := size_place_pos V 𝔩
  have low := le_cokernel hδ (J := fun k => (L i).sub (.some 0) (k * σ)) (fun k k' le => (L i).antitone _ (by gcongr))
    (H := H) (B := (w W ℓ κ (.some 0)).step (-σ)) (val_A (ℓ := ℓ) W hκ (.some c)) (u := σ / n i) (ε := σ / κ) (N := N)
    (fun k le => by rw [val_sub _ _ (by positivity) (by grw [le]; linarith), mul_div_assoc]) fun k lt => by
      rw [Nat.cast_succ, add_one_mul]
      exact ((hH _ (by simp)).inside (k * σ) (by positivity) (by grw [← Nat.succ_le_of_lt lt]; simp [add_mul])).trans_eq (by ring)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, cokernel] at low
  have deep := (hH (.some c) (by simp)).deep (N * d) (le_mul_of_one_le_left hd.le (Nat.one_le_cast.2 hN))
  have up := (hH (.some c) (by simp)).cod_le _ h2
  have eq := size_mul_cod (depth_pos V 𝔩 (hd.trans_le h2)) H (G.tensor.right (A W ℓ κ (.some c)))
  have span := twist_le (L i) (𝔩 := 𝔩) (c := fun _ : Unit => .some 0) (c' := .some c) (d := N * d)
    (b := N * σ * ((1 + σ) * 𝔩.ord (c : F))) (Function.injective_of_subsingleton _)
    (fun _ h => by obtain rfl := OnePoint.coe_injective h; simp at pos) (fun _ => b0.le) ht (by simp; linarith) (by positivity) (by
      simp only [Line.closeness, zero_sub, RingOfIntegers.coe_eq_algebraMap, map_neg, 𝔩.ord_neg, univ_unique, sum_singleton] at hv ⊢
      nlinarith)
  simp only [univ_unique, inf_singleton] at span
  have lower := lengthMod_lower_step W ℓ hκ hσ (.some 0) hδ
  generalize (w W ℓ κ (.some 0)).step (-σ) = B' at *
  generalize B W ℓ κ (.some 0) = B₀ at *
  generalize A W ℓ κ (.some c) = A' at *
  have move := (val_mono (sup_le_sup_left (le_sup_left (b := B₀.red (d • V 𝔩))) (B'.red (d • V 𝔩)))).trans
    (val_sup_le_add _ (le_sup_right (a := A'.red (d • V 𝔩))))
  have eq1 := size_mul_cod hδ B' A'
  have eq2 := size_mul_cod hδ A' B₀
  simp only [size_smul, lengthMod] at low deep eq eq1 eq2 lower
  generalize (N * σ * ((1 + σ) * 𝔩.ord (c : F))) • V 𝔩 = η at *
  generalize ((N : ℝ) * d) • V 𝔩 = δ at *
  generalize (G.tensor.left ((L i).sub (.some 0) (N * σ))).red δ = J at *
  generalize (G.tensor.left ((L i).sub (.some c) t)).red δ = Q at *
  have shallow (S : G.Sub) : S.red η ≤ S.red δ ⊔ (J ⊔ Q) :=
    (Sub.cut_mono le_rfl le_rfl (le_sup_of_le_right span)).trans (S.cut_sup ..).ge
  have all := (val_mono ((sup_le_sup (shallow H) (shallow (G.tensor.right A'))).trans (by order))).trans
    (val_sup_le_add Q (le_sup_left : _ ≤ H.red δ ⊔ (G.tensor.right A').red δ ⊔ J))
  refine le_of_mul_le_mul_left ?_ (show 0 < N * σ / n i * size (V 𝔩) by positivity)
  linear_combination low + all + deep - eq + N * σ * ((1 + σ) * 𝔩.ord (c : F)) * size (V 𝔩) * up +
    N * σ / n i * (move + lower + eq2 - eq1)

theorem hasValuation (pos : 0 < 𝔩.ord (c : F)) :
    (pencil W ℓ).HasValuation (e • V 𝔩) (B W ℓ 1 (.some 0)) c (𝔩.ord (c : F) / e) where
  near κ hκ ε hε := by
    have hV := size_place_pos V 𝔩
    obtain ⟨σ, hσ, le, small⟩ : ∃ σ > 0, σ ≤ 1 ∧ σ ≤ ε / (e * size (V 𝔩) * (1 + 6 / κ)) :=
      ⟨_, by positivity, min_le_left .., min_le_right ..⟩
    refine ⟨σ ^ 2 / e, by positivity, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ he.ne', ← B_zero W hκ]
    refine (lengthMod_B_le large family hκ pos hσ le).trans ?_
    rw [size_smul]
    nth_grw 2 [small]
    exact le_of_eq (by field_simp)
  cod_le κ hκ δ hδ := by
    have := ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0))
      (eventually_nhdsWithin_of_forall fun σ hσ => cod_A_le large family hκ pos (mul_pos hδ he) hσ)
    rw [smul_smul, ← B_zero W hκ, pencil_A, pencil_degree, ← mul_div_assoc, le_div_iff₀ he]
    linarith

end FontaineMazurTheory.Transfer
