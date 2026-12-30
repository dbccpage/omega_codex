import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.PolynomialProducts

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] (𝒜 : Line τ F) {m v : ℕ} {x : Qbar} {a c : ℝ} {ε : ℚ} {Δ : F.Sub (Fin m)}

theorem mulBy_polys (p : 0 ≤ ε) (q : 0 ≤ c) (l : c + ε ≤ m) : (𝒜.mulBy m m x ε).image (𝒜.polys m c) = 𝒜.polys m (c + ε) ⊓ 𝒜.zeros m x ε := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  have p : (0 : ℝ) ≤ ε := mod_cast p
  have := P.multiples_eq (κ := Fin m) (v := c + ε) (.root (.adm x) p) (by simpa) (by simpa)
  rw [add_sub_cancel_right, Acts.mul] at this
  rw [← e.eq_iff, Hom.map_image, onMap_mulBy o, Hom.map_inf, o.zeros, o.polys, o.polys, P.kernel_eq (.adm _) p, ← this, Acts.multiples, Acts.multiples,
    P.polys_eq_top (v := m) (by simp), top_inf_eq]

theorem mulBy_top (n : x ≠ 0) : (𝒜.mulBy m m x ε).range = ⊤ := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  obtain ⟨u, w, h, -, b⟩ := Bezout.root (R := Adm) (Q := .N τ) (s := ε) (t := m) (.adm x) (.adm 0) (distinct_adm.2 n)
  have q : IsPoly Adm _ := .root (Q := .N τ) (t := ε) (.adm x)
  have one : (P.mul (Fin m) fun i => (Width.N τ).root x ε i * u i) = 1 :=
    (P.oper_congr_cut (.mul (q.mul h)) (.of_forall fun i p _ => modByMonic_eq_of_dvd_sub (monic_X_pow _) ⟨-w i * p, by
      have := b i; simp [Width.len_nat] at this ⊢; linear_combination p * this⟩)).trans P.oper_id
  rw [← e.eq_iff, Hom.map_image, onMap_mulBy o, Lax.map_top, ← Acts.mul]
  exact top_unique fun f _ => Lin.Map.mem_image.2 ⟨P.mul _ u f, by simp, by rw [P.mul_mul q h, one, Lin.Map.one_apply]⟩

theorem mulBy_zeros (p : 0 ≤ ε) (q : 0 ≤ a) : (𝒜.mulBy m m 0 ε).image (𝒜.zeros m 0 a) ≤ 𝒜.zeros m 0 (ε + a) := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  rw [← e.le_iff, Hom.map_image, onMap_mulBy o, o.zeros, o.zeros, P.kernel_eq_ker, P.kernel_eq_ker, ← Acts.cut, P.cut_eq, ← Acts.cut,
    ← P.rem_X_pow ((Width.N τ).ratio_add (Width.ratio_len _ (Rat.cast_nonneg.2 p)) (Width.ratio_len _ q)), Lin.Map.image_le_iff]
  intro f h
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h ⊢
  have q : IsOper Adm _ := .mul (.root (Q := .N τ) (t := ε) (.adm 0))
  have this (n k) := P.oper_rem_X_pow (κ' := Fin m) ((IsOper.cut n).comp ((IsOper.cut k).comp q)) ((Width.N τ).len a) f
  simp only [h, map_zero] at this
  rw [Acts.rem, P.oper_oper_cut (.cut _) q]
  refine .trans (P.oper_ext fun i p => ?_) (this (fun i => (Width.N τ).len ε i + (Width.N τ).len a i) fun i => Nat.card (Fin m) * Width.N τ i).symm
  rw [cut_cut_eq, cut_cut_eq]
  refine modByMonic_eq_of_dvd_sub (monic_X_pow _) ((pow_dvd_pow _ (min_le_left ..)).trans ⟨p /ₘ X ^ (Width.N τ).len a i, ?_⟩)
  rw [root_zero, modByMonic_eq_sub_mul_div]; ring

theorem zeros_sup_zeros (n : x ≠ 0) (p : 0 ≤ ε) (l : (ε : ℝ) ≤ m) : 𝒜.zeros m 0 (m - ε) ⊔ 𝒜.zeros m x ε = ⊤ := by
  have k : (m - ε : ℝ) ≤ m := by simpa
  rw [← top_le_iff, ← mulBy_top 𝒜 (ε := ε) n, Lin.Map.range, ← (𝒜.isCompl_zeros (x := 0) (sub_nonneg.2 l) k).sup_eq_top, Lin.Map.image_sup,
    mulBy_polys 𝒜 p (sub_nonneg.2 l) (by simp)]
  exact sup_le_sup (isIdeal_zeros 𝒜 k ..) inf_le_right

theorem rk_le_image {ι : Type} [Finite ι] (f : F.Map ι ι) {X Y : F.Sub ι} (l : Y ≤ X) (h : rk X ≤ rk (f.image X)) : rk Y ≤ rk (f.image Y) := by
  have := f.excess_image_le₄ X Y
  rw [excess_of_ge₂ l, excess_of_ge₂ (f.image_mono l)] at this; linarith

variable {𝒜}

namespace IsIdeal

theorem image (h : IsIdeal 𝒜 Δ) (x ε) : IsIdeal 𝒜 ((𝒜.mulBy m m x ε).image Δ) := fun y δ => by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  have : (𝒜.mulBy m m y δ).comp (𝒜.mulBy m m x ε) = (𝒜.mulBy m m x ε).comp (𝒜.mulBy m m y δ) := e.onMap_injective <| Lin.Map.ext fun f => by
    simp only [Hom.onMap_comp, onMap_mulBy o, Lin.Map.comp_apply]
    rw [← Acts.mul, ← Acts.mul, P.mul_mul (.root (.adm _)) (.root (.adm _)), P.mul_mul (.root (.adm _)) (.root (.adm _))]; simp only [mul_comm]
  rw [← Lin.Map.image_comp, this, Lin.Map.image_comp]; exact Lin.Map.image_mono _ (h ..)

theorem rk_step (h : IsIdeal 𝒜 Δ) (n : x ≠ 0) (p : 0 ≤ ε) (q : 0 ≤ c) (l : c + ε ≤ m) :
    rk (Δ ⊓ 𝒜.polys m (c + ε)) ≤ rk (Δ ⊓ 𝒜.polys m c) + exc (Δ ⊓ 𝒜.polys m (c + ε)) (𝒜.zeros m x ε) := by
  have main (f : F.Map (Fin m) (Fin m)) (P) (r : f.range = ⊤) (s : f.image Δ ≤ Δ) : rk (Δ ⊓ f.image P) ≤ rk (Δ ⊓ P) := by
    have e := eq_of_le_of_rk_le (Lin.Map.image_le_iff.1 s) (by simp [f.rk_preimage, r, exc])
    rw [inf_comm, ← f.image_inf_preimage, ← e, inf_comm]; exact f.rk_image_le _
  have := main _ (𝒜.polys m c) (mulBy_top 𝒜 n) (h x ε)
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← mulBy_polys 𝒜 p q l]; linarith

theorem rk_le (h : IsIdeal 𝒜 Δ) (n : x ≠ 0) (p : 0 < (ε : ℝ)) (e : (ε : ℝ) ≤ v) (l : v ≤ m) (q : c ∈ Set.Icc (0 : ℝ) v) :
    ε * (rk (Δ ⊓ 𝒜.polys m v) - rk (Δ ⊓ 𝒜.polys m c)) ≤ (v - c + ε) * exc ((𝒜.mulBy v m 0 0).preimage Δ) (𝒜.zeros v x ε) := by
  obtain ⟨i, r, z⟩ := incl_spec 𝒜 l
  have l : (v : ℝ) ≤ m := mod_cast l
  replace r := eq_of_le_of_rk_le r (by simp [Lin.Map.rk_image_eq _ _ i, 𝒜.rk_polys v.cast_nonneg l])
  have s := (excess_mono₃ le_rfl (z x ε p.le)).trans ((𝒜.mulBy v m 0 0).excess_image_le₄ ((𝒜.mulBy v m 0 0).preimage Δ) _)
  rw [Lin.Map.image_preimage, r, inf_comm] at s
  generalize exc _ (𝒜.zeros v x ε) = σ at s ⊢
  have pos := (exc_nonneg ..).trans s
  have step (c) (q : 0 ≤ c) (k : c + ε ≤ (v : ℝ)) := (h.rk_step n (mod_cast p.le) q (k.trans l)).trans
    (add_le_add le_rfl ((excess_mono₃ (inf_le_inf_left _ (𝒜.polys_mono k)) le_rfl).trans s))
  have mono {a c} (l : a ≤ c) := rk_mono (inf_le_inf_left Δ (𝒜.polys_mono l))
  have main (k : ℕ) (c : ℝ) (q : 0 ≤ c) (l : v ≤ c + k * ε) : rk (Δ ⊓ 𝒜.polys m v) - rk (Δ ⊓ 𝒜.polys m c) ≤ k * σ := by
    induction k generalizing c with
    | zero => simpa using mono l
    | succ k ih =>
      push_cast at l ⊢
      obtain u | u := le_total (c + ε) v
      · linarith [step c q u, ih (c + ε) (by positivity) (by linarith)]
      have := step (v - ε) (sub_nonneg.2 e) (by simp)
      rw [sub_add_cancel] at this; linarith [mono (sub_le_iff_le_add.2 u), mul_nonneg k.cast_nonneg pos]
  grw [main ⌈(v - c) / ε⌉₊ c q.1 (sub_le_iff_le_add'.1 ((div_le_iff₀ p).1 (Nat.le_ceil _))), Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 q.2) p.le)]
  apply le_of_eq; field_simp

end IsIdeal

theorem rk_le_shift (p : 0 ≤ ε) (e : (ε : ℝ) ≤ c) (l : c ≤ m) : rk (Δ ⊓ 𝒜.polys m (c - ε)) ≤ rk ((𝒜.mulBy m m 0 ε).image Δ ⊓ 𝒜.polys m c) := by
  have h := mulBy_polys 𝒜 (m := m) (x := 0) p (sub_nonneg.2 e) (by simpa)
  have p : (0 : ℝ) ≤ ε := mod_cast p
  rw [sub_add_cancel] at h
  refine (rk_le_image (𝒜.mulBy m m 0 ε) inf_le_right ?_).trans
    (rk_mono (le_inf (Lin.Map.image_mono _ inf_le_left) ((Lin.Map.image_mono _ inf_le_right).trans (h.trans_le inf_le_left))))
  have := rk_le_card (𝒜.polys m c ⊔ 𝒜.zeros m 0 ε)
  rw [Nat.card_fin] at this
  rw [h, 𝒜.rk_polys (sub_nonneg.2 e) (by linarith)]
  linarith [rk_sup_add_inf (𝒜.polys m c) (𝒜.zeros m 0 ε), 𝒜.rk_polys (p.trans e) l, 𝒜.rk_zeros (x := 0) p (e.trans l)]

end RankTwoForms.Leaf.JetValueComparison
