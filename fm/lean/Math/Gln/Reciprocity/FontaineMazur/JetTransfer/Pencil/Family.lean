import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Basic
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Bezout
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.TriangularCokernel
import Gln.Reciprocity.FontaineMazur.JetTransfer.FamilyGeneratesFibres
import Gln.Reciprocity.FontaineMazur.JetTransfer.ContactOrder

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace Plane

open Bundle

theorem relVal_layer_le {a u ε x σ : ℝ} {J : ℝ → G.Sub} {H : G.Sub} {w : RealFiltration G.Sub}
    (h : Follows a u ε J H (w.step 0) w) (anti : Antitone J) (hu : 0 ≤ u) (hx : 0 ≤ x) (hσ : 0 < σ) (le : x + σ ≤ a) :
    relVal H (G.tensor.left (J (x + σ)) ⊔ G.tensor.left (J x) ⊓ G.tensor.right (w.step (-σ))) ≤
      u * (x / 2 + σ / 2 * (1 / 2 - val (w.step (σ / 2))) + ε) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = σ / 2 := ⟨⟨_, (half_pos hσ).le⟩, rfl⟩
  refine (relVal_mono le_rfl (iSup_le fun b => ?_)).trans ((h r (x + r) (by linarith) (by linarith)).trans ?_)
  · rw [RealFiltration.step_truncate]
    split_ifs
    · exact le_sup_of_le_left (inf_le_of_left_le (G.tensor.left_mono (anti (by linarith))))
    · exact le_sup_of_le_right (inf_le_inf (G.tensor.left_mono (anti (by linarith)))
        (G.tensor.right_mono (w.antitone_step (by linarith))))
    · simp
  have step {b : ℝ} (le : b ≤ r) : w.step b ≤ (w.truncate r).step b := by
    rw [RealFiltration.step_truncate]; split_ifs <;> simp
  have h1 := RealFiltration.mul_sub_le_inner_indicator_sub bot_le (step le_rfl)
  have h2 := RealFiltration.mul_sub_le_inner_indicator_sub (w.antitone_step r.coe_nonneg) (step r.coe_nonneg)
  rw [RealFiltration.inner_indicator_bot, Bundle.val_bot] at h1
  rw [← hr]
  exact mul_le_mul_of_nonneg_left (by unfold weight; linarith) hu

variable [Registers G] (W : ReceivesPaths X G V) (ℓ : ℕ) [Fact ℓ.Prime] (𝔩 : HeightOneSpectrum (𝓞 F))

structure IsFamilyAt {n : ℝ} (L : Line G.toBundle V n) (κ σ θ t a d : ℝ) (H : G.Sub) (c : OnePoint (𝓞 F)) : Prop where
  follows : Follows a n⁻¹ θ (L.sub c) H (B W ℓ κ c) (m W ℓ κ c)
  inside : ∀ x, 0 ≤ x → x + σ ≤ a → relVal H (G.tensor.left (L.sub c (x + σ)) ⊔
    G.tensor.left (L.sub c x) ⊓ G.tensor.right ((w W ℓ κ c).step (-σ))) ≤ n⁻¹ * (x / 2 + σ * (σ / κ))
  cod_le : ∀ D, d ≤ D → cod (D • V 𝔩) H (G.tensor.right (A W ℓ κ c)) ≤ n⁻¹ * (κ * degree ℓ + θ)
  deep : ∀ D, d ≤ D → relVal ((G.tensor.left (L.sub c t)).red (D • V 𝔩))
    (H.red (D • V 𝔩) ⊔ (G.tensor.right (A W ℓ κ c)).red (D • V 𝔩)) ≤ size (D • V 𝔩) * (n⁻¹ * θ)

variable {κ σ θ : ℝ}

theorem exists_family (hκ : 0 < κ) (hσ : 0 < σ) (hθ : 0 < θ) : ∃ t > 0, ∀ {n a d : ℝ} {L : Line G.toBundle V n},
    HasFamily W ℓ 𝔩 L → 0 < d → 2 * a ≤ n → 2 * t ≤ n → ∀ s : Finset _, ∃ H, ∀ c ∈ s, IsFamilyAt W ℓ 𝔩 L κ σ θ t a d H c := by
  obtain ⟨t, ht, small⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_id.const_div_atTop
    (6 * (κ * √((ℓ ^ 2 - 1) / 2)) ^ 2)).eventually_le_const (show 0 < θ / 3 by positivity))).exists
  refine ⟨t, ht, fun {n a d L} h hd ha room s => ?_⟩
  have hn := L.pos
  obtain ⟨ε, hε, ε1, ε2⟩ : ∃ ε > 0, ε ≤ θ / 3 ∧ ε ≤ 3 / 4 * σ * (σ / κ) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine (h hκ hd hε s).imp fun H h c mem => ?_
  obtain ⟨hw, hm, hc⟩ := h c mem
  replace hc (D) (le : d ≤ D) := (cod_smul_le (depth_pos V 𝔩 hd) ((one_le_div hd).2 le) ..).trans hc
  simp only [smul_smul, div_mul_cancel₀ _ hd.ne'] at hc
  refine ⟨fun r x h1 h2 => (hm r x h1 (by linarith)).trans (by gcongr; linarith), fun x hx le => ?_,
    fun D le => (hc D le).trans (by gcongr; linarith), fun D le => ?_⟩
  · refine (relVal_layer_le hw (L.antitone c) (by positivity) hx hσ (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := (abs_le.1 (abs_val_step_w_le (ℓ := ℓ) W hκ c (σ / 2))).1
    rw [abs_of_pos (half_pos hσ)] at this
    linear_combination σ / 2 * this + ε2
  have pos := depth_pos V 𝔩 (hd.trans_le le)
  have hs := size_pos pos
  have low := Follows.le_codim (γ := ()) hm (isJets_line L (c := fun _ : Unit => c) (Function.injective_of_subsingleton _)
    (by simp; linarith)) (val_A (ℓ := ℓ) W hκ c) ht (by linarith)
  rw [weight_m_A W hκ, weight_m_B W hκ, (jointlyGaussian_w_m W κ c c).right.mean_eq, norm_m W hκ] at low
  have up := val_mono (((sup_le_sup_left (Sub.red_sup_red_le ..) _)).trans
    (Sub.red_sup_red_le (D • V 𝔩) H (G.tensor.left (L.sub c t) ⊔ G.tensor.right (A W ℓ κ c))))
  rw [Sub.val_red pos.le, G.dim_eq, sup_left_comm] at up
  rw [relVal_eq_val_sup_sub]
  simp only [id] at small
  linear_combination up - size_mul_cod pos H (G.tensor.right (A W ℓ κ c)) +
    size (D • V 𝔩) * (low + hc D le + n⁻¹ * (small + 2 * ε1))

theorem lower_step (hκ : 0 < κ) (hσ : 0 < σ) (c) :
    B W ℓ κ c ≤ (w W ℓ κ c).step (-σ) ∧ val ((w W ℓ κ c).step (-σ)) ≤ 1 / 2 + σ / κ := by
  have := (abs_le.1 (abs_val_step_w_le (ℓ := ℓ) W hκ c (-σ))).2
  rw [abs_neg, abs_of_pos hσ] at this
  exact ⟨RealFiltration.antitone_step _ (by linarith), by linarith⟩

theorem lengthMod_lower_step (hκ : 0 < κ) (hσ : 0 < σ) (c) {δ : Λ} (pos : 0 < δ) :
    lengthMod δ ((w W ℓ κ c).step (-σ)) (B W ℓ κ c) ≤ size δ * (σ / κ) := by
  obtain ⟨le, small⟩ := lower_step W ℓ hκ hσ c
  rw [lengthMod_of_ge pos.le le, val_B W hκ]
  exact mul_le_mul_of_nonneg_left (by linarith) (size_pos pos).le

variable {W ℓ 𝔩} in
theorem generates [Fintype T] [DecidableEq T] {n t a d C ε : ℝ} {L : Line G.toBundle V n} {H : G.Sub} {z : T → 𝓞 F} {N : ℕ}
    (h : ∀ γ, IsFamilyAt W ℓ 𝔩 L κ σ θ t a d H (.some (z γ))) (far : IsFamilyAt W ℓ 𝔩 L κ σ θ t a d H .infty)
    (hκ : 0 < κ) (hσ : 0 < σ) (ht : 0 < t) (hd : 0 < d) (inj : z.Injective) (eq : N * σ = a)
    (room : t + Fintype.card T * a ≤ n) (hC : 0 ≤ C) (close : ∀ γ γ', Line.closeness 𝔩 (.some (z γ)) (.some (z γ')) ≤ C)
    (h1 : σ / κ ≤ ε) (h2 : σ * (2 * C * Fintype.card T ^ 3) ≤ d * ε) (h3 : θ ≤ σ * ε) (s : Finset T) :
    Generates (d • V 𝔩) a n⁻¹ (2 * #s * (#s + 1) * a * ε) s (fun γ => L.sub (.some (z γ))) H
      fun γ => B W ℓ κ (.some (z γ)) := by
  have pos := depth_pos V 𝔩 hd
  have hs := size_pos pos
  have hV := size_place_pos V 𝔩
  have hn := L.pos
  have inj' : (fun γ => OnePoint.some (z γ)).Injective := OnePoint.coe_injective.comp inj
  have jets := isJets_line L (a := a) inj' (by linarith)
  have range {k : ℕ} (lt : k < N) : 0 ≤ k * σ ∧ k * σ + σ ≤ a :=
    ⟨by positivity, by grw [← eq, ← Nat.succ_le_of_lt lt]; simp [add_mul]⟩
  refine generates_of_layers (A' := fun γ => (w W ℓ κ (.some (z γ))).step (-σ)) pos jets hσ (h1.trans' (by positivity)) eq
    (fun γ _ => (lower_step W ℓ hκ hσ _).imp_right fun h => by linarith) (fun k lt u _ u' _ _ => ?_)
    (fun k lt γ _ => ((h γ).inside _ (range lt).1 (range lt).2).trans (by gcongr)) fun k lt => ?_
  all_goals obtain ⟨k0, k1⟩ := range lt
  · rw [inf_eq_univ L s, inf_eq_univ L s, size_smul]
    refine (contact_line_le L (a := a) inj' (by linarith) hd.le hσ.le hC (fun γ => ?_) fun γ γ' _ _ => close γ γ').trans ?_
    · split_ifs <;> and_intros <;> linarith
    · linear_combination size (V 𝔩) * n⁻¹ * σ * h2
  have mem (γ) : (if γ ∈ s then k * σ + σ else 0) ∈ Set.Icc 0 a := by split_ifs <;> constructor <;> linarith
  have span := twist_le L (𝔩 := 𝔩) (b := 0) (c' := .infty) inj' (by simp) (fun γ => (mem γ).1) ht
    (by linarith [sum_le_of_le fun γ => (mem γ).2]) hd.le (by simp [Line.closeness])
  have dim := jets.val_inf _ mem
  rw [← inf_eq_univ L s] at span dim
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at dim
  generalize (s.inf fun γ => L.sub (.some (z γ)) (k * σ + σ)) = J at *
  have deep := far.deep d le_rfl
  generalize d • V 𝔩 = δ at *
  have const := lengthMod_le pos.le (G.tensor.right (A W ℓ κ .infty)) (G.tensor.left J)
  have vJ := Sub.val_red pos.le (G.tensor.left J)
  simp only [relVal, Tensor.val_right_inf_left, Tensor.val_right, Tensor.val_left, G.dim_eq, val_A W hκ, dim] at const vJ
  unfold lengthMod at const ⊢
  generalize (G.tensor.right (A W ℓ κ .infty)).red δ = A' at *
  generalize (G.tensor.left J).red δ = J' at *
  generalize (G.tensor.left (L.sub .infty t)).red δ = P' at *
  have all : 0 ≤ val (P' ⊔ (H.red δ ⊔ (A' ⊔ J'))) := by
    simpa using val_mono (span.trans (sup_le (by order) le_sup_left) : _ ≤ P' ⊔ (H.red δ ⊔ (A' ⊔ J')))
  linear_combination all + val_sup_le_add P' (sup_le_sup_left (le_sup_left : A' ≤ A' ⊔ J') (H.red δ)) + deep +
    val_sup_le_add (H.red δ) (le_sup_right : J' ≤ A' ⊔ J') + val_sup_le_add A' (le_refl J') + const + vJ + size δ * n⁻¹ * h3

end Plane

end FontaineMazurTheory.Transfer
