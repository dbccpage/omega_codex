import Gln.GaussianModel.RankTwo.Descent.Modules.LimitsFromTests
import Gln.GaussianModel.RankTwo.Descent.Modules.Petridis
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {θ Λ : ℝ} {S : Set Site}

theorem flat_redMod (θ : ℝ) (Q : K.Sub Unit) : Flat (redMod θ Q) := by
  rintro ι _ V ⟨S, v, q⟩
  obtain ⟨T, s, c, v⟩ := On.exists_countable v
  obtain ⟨g, e, q⟩ := exists_perm_seq (L := fun _ : Unit => K) c (On.mono q (Set.compl_subset_compl.2 s)) fun _ => Q
  obtain ⟨e, -, d, q⟩ := q
  rw [← e, ← Galois.Point.map_perm]
  replace q := q ()
  generalize perm g Q = Q at q
  have l := (lies_raiseMod V).2 v
  have b := Red.le_raise V
  rw [(redMod θ).rk_eq, Red.rk_eq, Red.rk_eq V, raiseMod_inf, ← Lax.map_pow, ← fibMod_sub, Red.raise_fib, inf_comm, sup_comm, sup_inf_assoc_of_le _ b, sup_comm,
    len_sup, inf_assoc, inf_of_le_right (raiseMod_le_ball V), inf_comm, Lax.map_pow, ← len_inf, inf_right_comm, inf_of_le_right b, ← lat_smul, ← lat_smul,
    len_smul_right _ _ _ (by within [raiseMod_le_ball V]), fibreRank_lat]
  ring

instance : Summands (K.Red θ) where
  out {Y Z ε} e a b := by
    have p := Red.depth_pos θ
    have t := mul_pos e.1 p
    have le := mul_le_of_le_one_left p.le e.2.le
    obtain ⟨X, l, r⟩ := exists_lat_le (twist (-(ε * Red.depth θ)) (raiseMod Y))
    refine ⟨_, flat_redMod θ X, ?_⟩
    have y := raiseMod_le_ball Y; have y' := Red.le_raise Y
    have h₁ : exc (redMod θ X) Y ≤ ε := by
      rw [Red.exc_eq_len_div_depth, ← fibMod_lat, Red.raise_fib, len_sup_of_le y', inf_of_le_left (lat_le_ball X), div_le_iff₀ p]
      grw [len_le_of_sub_le (C := ⊥) t.le (twist_le_iff.2 l) (by simp), excess_bot₂, rk_le_one, mul_one]
    have h₂ : rk (fibMod (ε * Red.depth θ) (raiseMod Y)) ≤ rk X := by rw [← red.rk_eq X, r, rk_fibMod _ t]; exact rkMod_le_rk_lead _ t
    have h₃ : rk (fibMod (ε * Red.depth θ) (raiseMod Z)) ≤ rk Z := by
      rw [rk_fibMod _ t, Red.rk_eq, ← rkMod_of_le (raiseMod_le_ball Z)]; exact rkMod_mono le le_rfl t
    have h₄ : exc (fibMod (ε * Red.depth θ) ⊤) (fibMod _ (raiseMod Y ⊔ raiseMod Z)) ≤ ε := by
      rw [Red.exc_eq_len_div_depth, raiseMod_top, raiseMod_sup, div_le_iff₀ p] at b
      grw [excess_fibMod _ _ t, div_le_iff₀ t, top_inf_eq, len_mono_right _ (le_sup_left (a := raiseMod Y ⊔ raiseMod Z)) (by within), b]; linarith
    rw [Lax.map_top, fibMod_sup y, excess_of_ge₂ le_top, rk_top] at h₄
    grw [rk_sup_le, h₂, h₃] at h₄
    rw [dist_eq_two_mul_excess, (redMod θ).rk_eq]
    simp at h₄; linarith

theorem rankModulo_red_of_le {X Y : K.Sub ι} (h : Y ≤ X) : exc (red X) (red Y) = exc X Y := by simp [excess_of_ge₂ h, excess_of_ge₂ (red.mono h)]

variable (p : 0 < θ)
include p

theorem redMod_inf_sup {X Y : K.Sub ι} (h : exc X Y ≤ exc (red X) (red Y)) :
    redMod θ (X ⊓ Y) = redMod θ X ⊓ redMod θ Y ∧ redMod θ (X ⊔ Y) = redMod θ X ⊔ redMod θ Y := by
  grw [red_le_excMod X Y p, excMod_eq_excess X Y p] at h
  exact ⟨eq_of_le_of_rk_le (Lax.inf_le ..) (by simp only [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at *; linarith),
    (eq_of_le_of_rk_le (Lax.sup_le ..) (by simp only [exc, Spec.rk_eq] at *; linarith)).symm⟩

theorem redMod_indep {X Y : K.Sub Unit} (x : On S X) (y : On Sᶜ Y) :
    redMod θ (X ⊓ Y) = redMod θ X ⊓ redMod θ Y ∧ redMod θ (X ⊔ Y) = redMod θ X ⊔ redMod θ Y :=
  redMod_inf_sup p (by simp [excess_eq_rank_sub_rank_inf₂, (On.indep_compl x y).rk_inf, (On.indep_compl (red.on x) (red.on y)).rk_inf])

variable (w : Weight P) {N C : K.Sub Unit} {A B : P → K.Sub Unit}

section
variable (n : On S N) (a : ∀ z, On S (A z)) (c : On Sᶜ C) (b : ∀ z, On Sᶜ (B z)) (k : ∀ z, A z ≤ N)
  (k' : ∀ z, exc (red C) (red (B z)) = exc C (B z)) (l : 0 ≤ Λ)
include n a c b k k' l

theorem lenHull_product {F : K.Mod Unit} (le : F ≤ lat (N ⊓ C)) : w.lenHull Λ F (vanish (lat (N ⊓ C)) (fun z => A z ⊔ B z) fun _ => θ) =
    θ * w.hull Λ (fibMod θ F) fun z => redMod θ (A z) ⊔ redMod θ (B z) := by
  have s : F ≤ sub (N ⊓ C) := le.trans inf_le_left
  rw [w.lenHull_congr (B := vanish (lat (N ⊓ C)) _ _) (C := vanish (ball 0) (fun z => N ⊓ C ⊓ (A z ⊔ B z)) fun _ => θ) fun z => (inf_vanish s inf_le_left).symm.trans (inf_vanish_lat s inf_le_left),
    w.lenHull_eq_hull θ Λ (le.trans (lat_le_ball _)), w.hull_congr fun z => ?_]
  rw [(redMod_inf_sup p ?_).1, (redMod_indep p (a z) (b z)).2, ← inf_assoc, inf_of_le_left (((fibMod θ).mono le).trans_eq (fibMod_lat _))]
  rw [red.map_inf_of_indep (On.indep_compl n c), red.map_sup_of_indep (On.indep_compl (a z) (b z)), excess_inf_sup_of_on_compl₂ n (a z) c (b z),
    excess_inf_sup_of_on_compl₂ (red.on n) (red.on (a z)) (red.on c) (red.on (b z)), k', rankModulo_red_of_le (k z)]

variable [HasLim A] [HasLim B]

theorem hullAt_product : (sampledSystem₂ N A * sampledSystem₂ C B).hullAt w θ Λ = w.hull Λ (redMod θ N ⊓ redMod θ C) fun z => redMod θ (A z) ⊔ redMod θ (B z) := by
  rw [sampledSystem_mul n a c b, Samp.hullAt_sampled, Weight.hullAt, lenHull_product p w n a c b k k' l le_rfl, fibMod_lat, (redMod_indep p n c).1, mul_div_cancel_left₀ _ p.ne']

omit [HasLim A] in
theorem le_hull_submodule [w.IsMean] {r ρ : ℝ} {F} (le : F ≤ redMod θ N) (f : On S F) (hr : ∀ z, exc N (A z) ≤ r) (r0 : 0 ≤ r)
    (hρ : ∀ z, exc C (B z) = ρ) : r * (sampledSystem₂ C B).hullAt w θ Λ - Λ * ρ * (r - w.share (fun z => redMod θ (A z)) F) ≤
      w.hull Λ (F ⊓ redMod θ C) fun z => redMod θ (A z) ⊔ redMod θ (B z) := by
  obtain ⟨Z, i, o, rfl⟩ : ∃ Z ≤ lat N, Lies S Z ∧ fibMod θ Z = F :=
    ⟨raiseMod F ⊓ lat N, inf_le_right, by sites [(lies_raiseMod F).2 f], by simpa [fibMod_inf (ball_le_raiseMod F p) _ p]⟩
  have h := w.mul_hullAt_le_of_le (S := Sᶜ) (N := lat N) (Z := Z) (A' := A) b (by simpa) r θ Λ (by within) (lat C)
  have e : lat N • lat C = lat (N ⊓ C) := by rw [lat_smul_lat, pow_unit, inf_comm]
  have e' : Z • lat C = Z ⊓ sub C := by rw [← pow_unit (sub C), ← lat_smul]; exact mul_comm Z _
  have s z : ((r - exc (span (lat N)) (A z))⁺ + len (lat N) (Z ⊔ vanish (lat N) A (fun _ => θ) z) / θ) * exc (span (lat C)) (B z) =
      (r - exc (fibMod θ Z) (redMod θ (A z))) * ρ := by
    have := len_add (le_sup_right (a := Z) (b := vanish (lat N) A (fun _ => θ) z)) (sup_le_sup_right i _) (by unfold vanish; within)
    rw [len_sup, len_sup, len_sup_of_le le_sup_right, len_congr_right (inf_vanish_lat (i.trans inf_le_left) (k z)), vanish_ball, ← eq_sub_iff_add_eq] at this
    rw [this, vanish_apply, len_target _ _ p.le, span_lat, span_lat, hρ, posPart_eq_self.2 (sub_nonneg.2 (hr z)), ← fibMod_sub, excess_fibMod _ _ p,
      inf_of_le_left (i.trans (lat_le_ball N)), sup_comm]
    field
  simp only [s, e, e', pow_unit, sup_comm (B _), Weight.mul_const, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at h
  grw [lenHull_product p w n a c b k k' l (lat_inf_sub N C ▸ inf_le_inf_right _ i), mul_div_cancel_left₀ _ p.ne',
    w.hull_mono_left _ le_rfl ((fibMod θ).inf_le ..), fibMod_sub] at h
  rw [Samp.hullAt_sampled, Weight.share]; linarith

end

theorem redMod_frame_bound_of_samp [w.IsMean] {T R : Set Site} {α μ η e κ ρ r : ℝ} (C : Samp K P) (cT : T.Countable) (cR : R.Countable) (d : Disjoint T R)
    (n : On T N) (a : ∀ z, On T (A z)) (b : ∀ z, On R (B z)) (k : ∀ z, A z ≤ N) (hr : ∀ z, exc N (A z) ≤ r) (hα : ∀ z, 1 - rk (B z) = α)
    (hρ : ∀ z, C.rank z = ρ) (r0 : 0 ≤ r) (κ0 : 0 < κ) (ρ0 : 0 < ρ) (μ0 : 0 ≤ μ) (Λ0 : 0 ≤ Λ)
    (up : (sampledSystem₂ N A * C).hullAt w θ (2 * μ * κ) ≤ (sampledSystem₂ N A * C).hullAt w θ (μ * κ) + κ * ρ * (e * r))
    (low : (1 - η) * (Λ * κ * (ρ * α)) ≤ (C * sampledSystem₂ ⊤ B).hullAt w θ (Λ * κ)) :
    SubsequentFrameCondition w R (redMod θ N) (fun z => redMod θ (A z)) (fun z => redMod θ (B z)) α Λ μ (η * r) (e * r) := by
  refine ⟨κ, κ0, ρ, ρ0, fun S c => ?_⟩
  obtain ⟨C, E, U, cU, d', oC, oE, le, rfl⟩ := C.exists_off (c.union (cT.union cR))
  obtain ⟨D, oD, top, dis⟩ := exists_integral_compl_off (le_top (a := C)) (c.union cT) (by sites) (Class.top _)
  obtain ⟨V, lV, cV, oD⟩ := On.exists_countable oD
  have := HasLim.of_on cT a; have := HasLim.of_on cR b; have := HasLim.of_on cU oE
  simp only [Samp.rank_sampledSystem] at hρ
  have hρ' z : rk (redMod θ C) - rk (redMod θ (E z)) = ρ := by simpa [excess_of_ge₂ (le z)] using hρ z
  obtain ⟨e₁, e₂⟩ := redMod_inf_sup p (X := C) (Y := D) (by simp [excess_eq_rank_sub_rank_inf₂, dis.eq_bot])
  refine ⟨U ∪ V, _, _, fun z => redMod θ (E z), cU.union cV, by sites, flat_redMod θ C, flat_redMod θ D, .of_eq (by simp [← e₁, (disjoint_of_red dis).eq_bot]) (by simp [← e₂, top]),
    (redMod θ).on (by sites), (redMod θ).on (On.inr oD),
    fun z => ⟨flat_redMod .., (redMod θ).on (by sites [oE z]), (redMod θ).mono (le z), (hρ' z).le⟩, fun F i f => ⟨?_, ?_⟩⟩
  · simp (disch := positivity) only [hullAt_product p w n a (C := C) (B := E) (by sites) (fun z => by sites [oE z]) k (rankModulo_red_of_le <| le ·)] at up
    have s : w.share (fun z => redMod θ (A z) ⊔ redMod θ (E z)) (F ⊓ redMod θ C) ≤ ρ * w.share (fun z => redMod θ (A z)) F :=
      (w.mono fun z => hρ' z ▸ (flat_redMod θ C).excess_inf_sup_le_of_flat (S := Uᶜ) (flat_redMod ..) ((redMod θ).mono (le z)) ((redMod θ).on (by sites))
        ((redMod θ).on (by sites [oE z])) (by sites) ((redMod θ).on (by sites [a z]))).trans_eq (w.const_mul ..)
    linarith [w.hull_add_quot (Λ := 2 * μ * κ) (inf_le_inf_right (redMod θ C) i) fun z => redMod θ (A z) ⊔ redMod θ (E z),
      w.hull_mono_left (fun z => redMod θ (A z) ⊔ redMod θ (E z) ⊔ F ⊓ redMod θ C) (show μ * κ ≤ 2 * μ * κ by nlinarith) (le_refl (redMod θ N ⊓ redMod θ C)),
      w.hull_le_quot_add (Λ := μ * κ) (redMod θ N ⊓ redMod θ C) (F ⊓ redMod θ C) fun z => redMod θ (A z) ⊔ redMod θ (E z),
      mul_le_mul_of_nonneg_left s (mul_nonneg μ0 κ0.le)]
  · rw [sampledSystem_mul (S := U) oC oE (Class.top _) fun z => by sites [b z], inf_top_eq] at low
    have h := le_hull_submodule (S := (R ∪ U)ᶜ ∪ T) (C := C) (B := fun z => E z ⊔ B z) (Λ := Λ * κ) (ρ := ρ * α) p w (On.inr n) (On.inr <| a ·) (by sites)
      (fun z => by sites [oE z, b z]) k (fun z => by
        have o : On Uᶜ (B z) := by sites [b z]
        rw [red.map_sup_of_indep (On.indep_compl (oE z) o), ← inf_top_eq (red C), excess_inf_sup_of_on_compl₂ (red.on oC) (red.on (oE z)) (Class.top _) (red.on o)]
        simpa [rankModulo_red_of_le (le z), excess_of_ge₂ le_top] using (excess_inf_sup_of_on_compl₂ oC (oE z) (Class.top _) o).symm) (by positivity) i (by sites) hr r0 fun z => by
        simpa [hρ, excess_of_ge₂ (le_top (a := B z)), hα] using excess_inf_sup_of_on_compl₂ (A' := B z) oC (oE z) (Class.top _) (by sites [b z])
    simp only [fun z => (redMod_indep p (Y := B z) (oE z) (by sites [b z])).2, ← sup_assoc] at h
    grw [← h, ← low]; linarith

end RankTwoForms.Descent
