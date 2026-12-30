import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Lattice
import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.PetridisMinimiser

noncomputable section
namespace RankTwoForms.Component.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset
open ValuedField hiding len

local notation "ℓ" => ValuedField.len

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω I : Type} (C : Grid K P Ω) {S T : Set Site} {Y : K.Mod Unit}

section
variable {A B : P → K.Sub Unit} {V : K.Sub Unit} {U : K.Mod Unit} {θ Θ n ρ : ℝ}

theorem van_mono_kernel (h : ∀ z, A z ≤ B z) {ω s t} : C.van A ω s t θ ≤ C.van B ω s t θ :=
  C.le_van_iff.2 fun _ r _ c => (C.van_le r c).trans (by gcongr; exact h _)

theorem len_van_point (a : ∀ z, On C.sitesᶜ (A z)) (y : Lies C.sitesᶜ Y) (l : Y ≤ ball 0) (ω r c θ) :
    ℓ Y (C.van A ω {r} {c} θ) = C.μ * ℓ Y (ball θ ⊔ sub (A (C.pt ω r c))) := by
  rw [van_point, sup_comm _ (A _)]
  simpa [twist_zero, (C.cone ω).exc_ker r c] using len_smul_target_right (a (C.pt ω r c)) (A' := (C.cone ω).ker r c) (by simpa using (C.cone ω).on_ker r c) (ball 0) Y (ball θ)

variable (d : Disjoint S C.sites) (a : ∀ z, On S (A z)) (y : Lies S Y) (l : Y ≤ ball 0) (v : On (S ∪ C.sites)ᶜ V) (b : ∀ z, On (S ∪ C.sites)ᶜ (B z))
  (k : ∀ z, B z ≤ V) (hn : ∀ z, exc (span Y) (A z) ≤ n) (hρ : ∀ z, exc V (B z) = ρ) (o : θ ≤ Θ) (p : 0 ≤ Θ)
include d a y l v b k hn hρ o p

theorem cut_point (u : Lies Sᶜ U) (i : U ≤ lat V) (ω r c) : ρ * ℓ Y (C.van A ω {r} {c} θ) + n * ℓ U (C.van B ω {r} {c} Θ) ≤
    ℓ (U • Y) (C.van (fun z => A z ⊔ B z) ω {r} {c} θ) + n * (C.μ * (Θ * ρ)) := by
  have := a (C.pt ω r c); have := b (C.pt ω r c); have := (C.cone ω).on_ker r c
  have e₁ : ℓ (lat V • Y) (C.van (fun z => A z ⊔ B z) ω {r} {c} θ) = ρ * ℓ Y (C.van A ω {r} {c} θ) := by
    rw [C.len_van_point (fun z => by sites [a z, b z]) (by sites) ((smul_le_self (lat_le_ball V)).trans l), C.len_van_point (fun z => by sites [a z]) (by sites) l,
      mul_left_comm, ← hρ (C.pt ω r c)]
    generalize C.pt ω r c = z at *
    have e := len_smul_target_right (a z) (A' := B z) (by sites) (lat V) Y (ball θ)
    rw [span_lat, pow_unit] at e
    rw [← e]; congr 1
    refine len_congr_right (le_antisymm (le_inf inf_le_left ?_) (by gcongr; exact smul_le_self (lat_le_ball V)))
    have s : lat V • (ball θ ⊔ sub (A z)) = (ball θ ⊔ sub (A z)) ⊓ sub V := by rw [lat_smul, pow_unit]
    grw [smul_le_span_pow (lat V) Y, span_lat, pow_unit, Hom.map_sup, ← sup_assoc, ← inf_sup_assoc_of_le _ (sub.mono (k z)), inf_comm, ← s, smul_sup_eq,
      smul_le_self (Y := sub (A z)) (lat_le_ball V), sup_assoc]
  have e₂ : ℓ (lat V) (C.van B ω {r} {c} Θ) ≤ C.μ * (Θ * ρ) := by
    rw [C.len_van_point (fun z => by sites [b z]) (by sites) (lat_le_ball V), ← hρ (C.pt ω r c)]
    exact mul_le_mul_of_nonneg_left (by simpa using len_le_of_sub_le (Y := lat V) p (le_sup_of_le_left (by simp [twist_lat])) le_sup_right) C.pos.le
  have j := smul_le_left (Y := Y) i
  have w : lat V • Y ≤ ball 0 := (smul_le_self (lat_le_ball V)).trans l
  rw [len_eq_of_le_left j _ C.within_van] at e₁
  rw [len_eq_of_le_left i _ C.within_van] at e₂
  have e₃ : ℓ (lat V • Y) (U • Y ⊔ C.van (fun z => A z ⊔ B z) ω {r} {c} θ) ≤ ℓ (lat V) (U ⊔ C.van B ω {r} {c} Θ) * n := by
    have := len_nonneg (lat V) (U ⊔ C.van B ω {r} {c} Θ)
    grw [← hn (C.pt ω r c)]
    rw [van_point, van_point, ← sup_assoc U, ← len_smul_target_left (a _) (by sites) (lat V) (U ⊔ ball Θ) Y, sup_smul_eq, ball_smul, pow_unit, sup_assoc, sup_left_comm (A _)]
    exact len_mono_right _ (by gcongr; exact (twist_le_twist o l).trans (by simp)) (by within [smul_le_self (Y := Y) (lat_le_ball V)])
  have := (exc_nonneg ..).trans (hn (C.pt ω r c))
  linear_combination n * e₂ + e₃ - e₁

theorem cut_row (ω r t) : ρ * ∑ c ∈ t, ℓ Y (C.van A ω {r} {c} θ) + n * ℓ (lat V) (C.van B ω {r} t Θ) ≤
    ℓ (lat V • Y) (C.van (fun z => A z ⊔ B z) ω {r} t θ) + #t * (n * (C.μ * (Θ * ρ))) := by
  induction t using Finset.induction with
  | empty => simp
  | insert c t m ih =>
    have := C.lies_van_of_on b ω {r} t Θ
    have h := C.cut_point d a y l v b k hn hρ o p (U := lat V ⊓ C.van B ω {r} t Θ) (by sites) inf_le_left ω r c
    have w : lat V • Y ≤ ball 0 := (smul_le_self (lat_le_ball V)).trans l
    have : (lat V ⊓ C.van B ω {r} t Θ) • Y ≤ lat V • Y ⊓ C.van (fun z => A z ⊔ B z) ω {r} t θ := le_inf (smul_le_left inf_le_left) <|
      (smul_le_pow l).trans <| (pow_unit _).trans_le <| inf_le_of_right_le <| (C.van_mono subset_rfl subset_rfl o).trans (C.van_mono_kernel fun _ => le_sup_right)
    grw [len_mono_left this _ C.within_van] at h
    rw [sum_insert m, card_insert_of_notMem m, insert_eq, union_comm, van_union', van_union', len_inf_eq _ _ _ (C.within_van.inf C.within_van),
      len_inf_eq _ _ _ (C.within_van.inf C.within_van)]
    push_cast; linarith

end

variable (v : Weight Ω) (w : Weight P) (f : P → ℝ) (θ : Ω → ℝ) in
structure Samples : Prop where
  law : ∀ r c f, Bdd f → (v fun ω => f (C.pt ω r c)) = w f
  level (ω r c) : f (C.pt ω r c) = θ ω
  bdd : Bdd f
  bdd' : Bdd θ

variable {C} {v : Weight Ω} {w : Weight P} {f : P → ℝ} {θ : Ω → ℝ} {N V : Fam K P I} {i : I}

namespace Samples

theorem withinAll (h : C.Samples v w f θ) (l : Y ≤ ball 0) (A s t) : Y ≲ᵤ fun ω => C.van A ω s t (θ ω) :=
  ((WithinAll.const l.within).twist h.bdd').mono fun _ => by simpa using C.ball_le_van

section
variable (h : C.Samples v w f θ) (a : ∀ z, On C.sitesᶜ (N.ker i z)) (y : Lies C.sitesᶜ Y) (l : Y ≤ N.lat i)
include h a y l

theorem mean_point (r c) : (v fun ω => ℓ Y (C.van (N.ker i) ω {r} {c} (θ ω))) = C.μ * w.lenShare (vanish (N.lat i) (N.kernel i) f) Y := by
  have b := l.trans (N.lat_le_ball i)
  rw [← Fam.lenShare_ker l.within, Fam.lat, w.lenShare_vanish_lat (A := N.ker i) (l.trans (N.lat_le_sub i)) fun _ => inf_le_left, Weight.lenShare,
    ← h.law r c _ (bdd_len _ _ (.vanish h.bdd b.within))]
  simp only [C.len_van_point a y b, v.const_mul, vanish_ball, h.level, Fam.ker]

theorem mean_le (r t) : (v fun ω => ℓ Y (C.van (N.ker i) ω {r} t (θ ω))) ≤ #t * (C.μ * w.lenShare (vanish (N.lat i) (N.kernel i) f) Y) := by
  have b := l.trans (N.lat_le_ball i)
  simpa [h.mean_point a y l] using v.mono (g := fun ω => ∑ c ∈ t, ℓ Y (C.van (N.ker i) ω {r} {c} (θ ω)))
    (fun ω => C.van_eq_inf' ▸ len_finsetInf_le _ _ _ fun _ _ => C.within_van) (bdd_len _ _ (h.withinAll b (N.ker i) {r} t))
    (.sum t fun c => bdd_len _ _ (h.withinAll b _ {r} {c}))

end

theorem exists_cut {𝓢 : Surface K P} [v.IsMean] (h : C.Samples v 𝓢.w f θ) (n : 𝓢.Even N.familySample) (e : 𝓢.Even V.familySample) {S T : I → Set Site} (o : N.IsSupportedOn S) (o' : V.IsSupportedOn T)
    (cS : (S i).Countable) (d : T ≤ Sᶜ) (d' : Disjoint C.sites (S i ∪ T i)) (y : Lies (S i) Y) (l : Y ≤ N.lat i) {Θ Λ η : ℝ} (p : 1 ≤ Θ) (u : ∀ ω, θ ω ≤ Θ)
    (q : 0 ≤ Λ) {r t} (fills : (1 - η) * (#t * C.μ * 𝓢.w (V.familySample i).rank) ≤ v fun ω => ℓ (V.lat i) (C.van (V.ker i) ω {r} t 1)) :
    ∃ Z ≤ Y, Y ≲ Z ∧ Lies (S i) Z ∧ (ℓ Y Z ≤ Λ * v fun ω => C.rowLen (N.ker i) Y (θ ω) r ω) ∧ ∀ J ≤ Z ⊓ V.lat i, Z ⊓ V.lat i ≲ J → Lies (S i ∪ T i) J →
      Λ * C.γ.mass t * (𝓢.w (V.familySample i).rank * (𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) f) Z - η * Θ * 𝓢.w (N.familySample i).rank) -
        𝓢.w.lenShare (vanish ((N * V).lat i) ((N * V).kernel i) f) J) ≤ ℓ (Z ⊓ V.lat i) J := by
  have := C.pos; have := C.γ.pos; have := o'.source i; have : T i ⊆ (S i)ᶜ := d i
  have a (z) : On (S i) (N.ker i z) := Class.inf _ (o.source i) (o.kernel i z)
  have b (z) : On (T i) (V.ker i z) := Class.inf _ (o'.source i) (o'.kernel i z)
  have ker (z) : (N * V).ker i z = N.source i ⊓ V.source i ⊓ (N.ker i z ⊔ V.ker i z) :=
    (inf_inf_sup (o.source i) (o.kernel i z) ((o'.mono d).source i) ((o'.mono d).kernel i z)).symm
  obtain ⟨Z, j, w, z, c, H⟩ := exists_petridis_mean v (Λ := Λ * (C.γ.ε / C.μ)) cS C.countable (by sites) y (fun ω => C.lies_van_of_on a ω {r} univ (θ ω))
    (h.withinAll (l.trans (N.lat_le_ball i)) ..) (by positivity)
  refine ⟨Z, j, w, z, by simpa only [rowLen, len, v.const_mul, mul_assoc, Weight.lenShare] using c, fun J k w s => ?_⟩
  replace j := j.trans l
  have j' := j.trans (N.lat_le_ball i)
  have e₁ := (o'.mono d).inf_lat z j
  have e₂ : Z ⊓ sub (V.source i) = Z ⊓ V.lat i := by rw [e₁, Fam.lat, lat_smul, pow_unit]
  specialize H (V.source i) ((e.rank_pos i).trans_le (𝓢.w.le_const fun z => (Samp.rank_le_size ..).trans_eq (Samp.size_sampled ..))) (by sites)
  rw [e₂] at H
  have W := h.withinAll (Y := Z ⊓ V.lat i) (inf_le_of_left_le j')
  have B (Θ) : Bdd fun ω => ℓ (V.lat i) (C.van (V.ker i) ω {r} t Θ) := bdd_len _ _ ((WithinAll.const (lat_within_ball _ Θ)).mono fun _ => C.ball_le_van)
  have h₁ : Θ * ((1 - η) * (#t * C.μ * 𝓢.w (V.familySample i).rank)) ≤ v fun ω => ℓ (V.lat i) (C.van (V.ker i) ω {r} t Θ) := by
    grw [fills, ← v.const_mul]
    refine v.mono (fun ω => ?_) ((Bdd.const Θ).mul (B 1)) (B Θ)
    have l : V.lat i ≤ C.van (V.ker i) ω {r} t 0 := (V.lat_le_ball i).trans C.ball_le_van
    simpa [len_of_le l, le_div_iff₀' (one_pos.trans_le p)] using
      (convexOn_len_modulo _ _ l.within).secant_mono (a := 0) trivial trivial trivial one_ne_zero (by positivity) p
  have h₂ := v.mono (fun ω => C.cut_row (by sites) a z j' (V := V.source i) (by sites) (fun z => by sites [b z]) (fun _ => inf_le_left)
    (n := 𝓢.w (N.familySample i).rank) (ρ := 𝓢.w (V.familySample i).rank) (B := V.ker i)
    (fun z => by rw [← n.excess_kernel_eq_weight_rank i z, ← Hulls.excess_self_inf₃ (N.source i), Fam.ker]; gcongr; exact span_le_iff.2 (j.trans (N.lat_le_sub i)))
    (fun z => by rw [Fam.ker, Hulls.excess_self_inf₃, e.excess_kernel_eq_weight_rank]) (u ω) (by positivity) ω r t)
    (((Bdd.const _).mul (.sum t fun c => bdd_len _ _ (h.withinAll j' _ {r} {c}))).add ((Bdd.const _).mul (B Θ)))
    ((bdd_len _ _ (e₁ ▸ W _ {r} t)).add (.const _))
  simp only [v.map_add, v.const_mul, v.map_sum, h.mean_point (N := N) (fun z => by sites [a z]) (Y := Z) (by sites) j, v.const, Weight.IsMean.mass_eq, sum_const,
    nsmul_eq_mul, show lat (V.source i) = V.lat i from rfl, ← e₁, ← Weight.lenShare_def] at h₁ h₂
  have h₃ := (v.lenShare_mono (B := fun ω => C.van (fun z => N.ker i z ⊔ V.ker i z) ω {r} t (θ ω)) (fun ω => C.van_mono_kernel fun z => (ker z).trans_le inf_le_right)
    le_rfl ((W _ {r} t).of_within k.within)).trans (h.mean_le (N := N * V) (fun z => by rw [ker]; sites [a z, b z, o.source i]) (Y := J) (by sites)
      (k.trans (by rw [Fam.lat_mul]; exact inf_le_inf_right _ j)) r t)
  refine le_trans ?_ (H J k w (by sites))
  grw [← v.lenShare_mono (B := fun ω => C.van (fun z => N.ker i z ⊔ V.ker i z) ω {r} t (θ ω) ⊔ J) (fun ω => sup_le_sup_right
    ((C.van_mono subset_rfl t.subset_univ le_rfl).trans (C.van_mono_kernel fun _ => le_sup_left)) J) le_rfl (W ..).sup_left, v.lenShare_quot k _ (W ..), h₃]
  rw [show Λ * C.γ.mass t = Λ * (C.γ.ε / C.μ) * (#t * C.μ) by rw [Axis.mass]; field_simp, mul_assoc]
  have := n.rank_pos i
  gcongr _ * ?_
  linear_combination h₂ + 𝓢.w (N.familySample i).rank * h₁

end Samples
end RankTwoForms.Component.Grid
