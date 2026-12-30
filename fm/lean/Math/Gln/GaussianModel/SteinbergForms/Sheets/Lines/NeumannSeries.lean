import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericValue

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [ValuedField Ω] {ε δ κ t : ℝ} {R : Type}
  {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P) {Z : ℕ → K.Sub Unit} {θ : ℕ → ℝ}

theorem norm_power_lt (p : 0 < t) : ‖(power K t).1‖ < 1 := by simpa using Real.rpow_lt_one_of_one_lt_of_neg one_lt (neg_neg_of_pos p)

def small (p : 0 < t) : Form K := .const _ (norm_power_lt p).le

theorem value_eq (a : Form K) : F.value a = limOp P.V (F.sample a) := rfl

theorem central_small (p : 0 < t) : F.value (small p) ∈ Subring.center _ :=
  Subring.mem_center_iff.2 fun _ => ((on_limOp _ _ (.of_forall fun _ => on_power ∅ t)).central _).symm

omit [AdicField σ K] in
theorem limOp_inverse {y I : terms (ℕ × P.J) K} (l : t < 1) (n : ∀ i, ‖y.1 i‖ ≤ t) (h : ∀ i, I.1 i = ∑ n ∈ .range i.1, (-y.1 i) ^ n) :
    limOp P.V I * (1 + limOp P.V y) = 1 := by
  obtain ⟨i⟩ := nonempty_of_neBot (uiter 𝒦 P.inner : Filter (ℕ × P.J))
  rw [← map_one (limOp P.V), ← map_add, ← map_mul]
  refine limOp_eq_of_close _ fun ε p => (((tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans (n i)) l).comp
    (P.tendsto_fst.mono_right P.free)).eventually_le_const p).mono fun i l => .of_norm p.le ?_
  change ‖I.1 i * (1 + y.1 i) - 1‖ ≤ _
  grw [h, ← sub_neg_eq_add, geom_sum_mul_neg, sub_sub_cancel_left, norm_neg, norm_pow_le, norm_neg, n]; exact l

def Tight (a : Form K) : Prop := ∀ ε > 0, ∃ b : Form K, (∀ k z, (evalAt k z (a - freeze 0 a - b)).rank ≤ ε) ∧
  ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ M in atTop, ∀ k y, ‖y - .unity‖ ≤ radius M → ‖evalAt k (level k y) b‖ ≤ ℓ ^ (-(c * M))

def Congruent (ε : ℝ) (d : Bop K) (a : Form K) : Prop := ∃ b : Form K, ∀ k z, ‖z‖ ≤ 1 → (evalAt k z (a - freeze 0 a) - d * evalAt k z b).rank ≤ ε

namespace Problem

def error (s : Problem R) (ε : ℝ) : ℝ := card s.N * (3 * card s.Λ + 4) * ε

structure Witness (s : Problem R) (χ : R → Bop Ω) (ε κ : ℝ) (d p : Bop Ω) (G : s.Λ → Bop Ω) (x : s.N → Bop Ω) : Prop where
  inverse : (d - ∑ k, G k * χ (s.cond k)).rank ≤ κ + ε
  kills (m k) : (χ (s.cond k) * x m).rank ≤ ε
  reads : (∑ m, χ (s.read m) * x m - p * d).rank ≤ card s.N * ε

omit [SteinbergRankThree.Datum] in
theorem Witness.lift {s : Problem R} {χ ψ : R → Bop Ω} {d e p I G x} {b : s.Λ → Bop Ω} {c : s.N → Bop Ω} (h : s.Witness ψ ε κ d p G x) (bij : Function.Bijective (val d))
    (cd : d ∈ Subring.center _) (ce : e ∈ Subring.center _) (inv : I * (1 + e * (d * ∑ k, G k * b k)) = 1) (low : κ - ε ≤ rk (kernel (χ <| s.cond ·)))
    (hb : ∀ k, (χ (s.cond k) - ψ (s.cond k) - d * d * e * b k).rank ≤ ε) (hc : ∀ m, (χ (s.read m) - ψ (s.read m) - d * d * e * c m).rank ≤ ε) :
    exc (val (p + e * ∑ m, (d * c m - χ (s.read m) * I * ∑ k, G k * b k) * x m)).range (s.value χ) ≤ s.error ε := by
  have le : kernel (χ <| s.cond ·) ≤ (val (d - I * ∑ k, G k * χ (s.cond k))).range := bij.2.forall.2 fun y m => by
    have this (k) : val (χ (s.cond k)) y = 0 := bij.1 (by rw [map_zero, ← mem_kernel.1 m k]; exact congr(val $((cd.comm _).eq) y))
    exact Lin.Map.mem_image.2 ⟨y, by simp [this]⟩
  have onto (y) : (val (y * (d * d))).range = (val y).range := by simp only [range_mul, (Lin.Map.surjective_iff _).1 bij.2]
  have diff : (∑ k, G k * χ (s.cond k) - ∑ k, G k * ψ (s.cond k) - d * d * e * ∑ k, G k * b k).rank ≤ card s.Λ * ε :=
    rank_of_eq (rank_sum fun k => rank_left (hb k) (G k)) (by simp [mul_sub, Finset.mul_sum, ((mul_mem (mul_mem cd cd) ce).comm _).left_comm])
  have kill (m) : ((∑ k, G k * ψ (s.cond k)) * x m).rank ≤ card s.Λ * ε :=
    rank_of_eq (rank_sum fun k => rank_left (h.kills m k) (G k)) (by simp [Finset.sum_mul, mul_assoc])
  obtain ⟨inverse, -, reads⟩ := h
  generalize ∑ k, G k * b k = n, ∑ k, G k * χ (s.cond k) = A, ∑ k, G k * ψ (s.cond k) = B at *
  have eq : d - I * A = I * (d - B) - I * (A - B - d * d * e * n) := by
    nth_rw 1 [← one_mul d, ← inv]; rw [mul_assoc d d, mul_assoc d, (cd.comm (_ * n)).eq, (cd.comm e).eq]; noncomm_ring
  have rank := rank_of_eq (rank_sub (rank_left inverse I) (rank_left diff I)) eq
  rw [← onto]
  refine (s.excess_range_value_le χ (x := ((d - I * A) * x ·)) (ε := (card s.Λ + 2) * ε) (fun m => ?_) (rank_of_eq (rank_add (rank_left reads d) (rank_sum fun m =>
    rank_sub (rank_right (rank_left (hc m) d) (x m)) (rank_left (rank_add (kill m) (rank_right diff (x m))) (χ (s.read m) * I)))) ?_)).trans_eq (by unfold error; ring)
  · unfold Bop.rank at rank; grw [range_mul, le_top (a := (val (x m)).range), excess_of_ge₂ le]; linarith
  lift d to Subring.center (Bop Ω) using cd
  lift e to Subring.center (Bop Ω) using ce
  have l (d : Subring.center (Bop Ω)) : d.1 = d • 1 := (mul_one _).symm
  suffices ∀ m, χ (s.read m) * ((d - I * A) * x m) = e * ((d * c m - χ (s.read m) * I * n) * x m) * (d * d) + d * (ψ (s.read m) * x m) +
      (d * (χ (s.read m) - ψ (s.read m) - d * d * e * c m) * x m - χ (s.read m) * I * (B * x m + (A - B - d * d * e * n) * x m)) by
    rw [Finset.sum_congr rfl fun m _ => this m, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      mul_sub d.1 _ (p * d), (d.2.comm (p * d)).eq, add_mul p, mul_assoc p]; abel
  intro m
  simp only [l, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, one_mul, mul_one]
  module

structure Solves (s : Problem (Form K)) (ε κ : ℝ) (θ : ℕ → ℝ) (Z : ℕ → K.Sub Unit) : Prop where
  pos : 0 < ε
  nonempty : Nonempty s.N
  depth (j) : 0 < θ j
  cond (x) : Steady fun k => (s.cond x k).1
  read (x) : Steady fun k => (s.read x k).1
  reads (j) : ∀ᶠ k in atTop, ∀ ζ, IsPrimitiveRoot ζ (ℓ ^ (k - j)) → Reads ε κ (Z j) (power K (θ j)).1 (evalAt k ζ <| s.cond ·) (evalAt k ζ <| s.read ·)

namespace Solves
variable {s : Problem (Form K)} (h : s.Solves ε κ θ Z)
include h

theorem exists_witness (j) : ∃ (p : Bop K) (n : ‖p‖ ≤ 1) (G : s.Λ → Form K) (x : s.N → Form K), p.lattice = lat (Z j) ∧ ∀ {𝒦} {P : Power K 𝒦} (F : Fibre P),
    (F.value (.const p n)).lattice = lat (P.diag (Z j)) ∧
      s.Witness (F.value.comp (freeze j)) ε κ (F.value (small (h.depth j))) (F.value (.const p n)) (F.value <| G ·) (F.value <| x ·) := by
  obtain ⟨p, n, idem, range⟩ := exists_proj (Z j)
  have lattice {Ω : Lin} [Tensor Ω] [ValuedField Ω] {p : Bop Ω} (n : ‖p‖ ≤ 1) (e : p * p = p) : p.lattice = lat (val p).range :=
    (le_inf (span_le_iff.1 (by simp)) (norm_le_one_iff.1 n)).antisymm (((act_one _).symm.trans (act_congr (b := val p) (by
      simpa using Lin.Map.image_le_iff.2 fun x _ => by simpa [sub_eq_zero] using congr(val $e.symm x)))).trans_le (act_mono _ inf_le_right))
  have r := (h.reads j).mono fun k h => h _ (isPrimitiveRoot_level _)
  have pick {α : Type} {q : ℕ → (α → Bop K) → Prop} (h : ∀ᶠ k in atTop, ∃ G : α → Bop K, (∀ a, ‖G a‖ ≤ 1) ∧ q k G) :
      ∃ G : α → Form K, ∀ᶠ k in atTop, ∀ z, q k (evalAt k z <| G ·) := by
    obtain ⟨G, h⟩ := Eventually.choice (r := fun k (G : {G : α → Bop K // ∀ a, ‖G a‖ ≤ 1}) => q k G) (h.mono fun _ ⟨G, a, b⟩ => ⟨⟨G, a⟩, b⟩)
    exact ⟨fun a => stage (G · |>.1 a) (G · |>.2 a), h.mono fun _ h _ => h⟩
  obtain ⟨G, a⟩ := pick (r.mono fun _ h => h.inverse)
  obtain ⟨x, b⟩ := pick (r.mono fun _ h => h.sections p n range.le)
  refine ⟨p, n, G, x, range ▸ lattice n idem, fun F => ⟨?_, ?_, fun m k => ?_, ?_⟩⟩
  · have e : Form.const p n * .const p n = .const p n := funext fun _ => Subtype.ext (funext fun _ => idem)
    have l : ‖F.value (.const p n)‖ ≤ 1 := by rw [value_eq]; exact norm_limOp_le _ _
    rw [lattice l (by rw [← map_mul, e]), val_const, ← range, Hom.map_image, Lax.map_top]
  · have := rank_value F (ε := κ + ε) (a := small (h.depth j) - ∑ k, G k * freeze j (s.cond k))
      (a.mono fun k h z _ => by rw [map_sub (evalAt (K := K) k z), _root_.map_sum (evalAt (K := K) k z)]; exact h z)
    simp only [map_sub F.value, _root_.map_sum F.value, map_mul F.value] at this; exact this
  · exact rank_of_eq (rank_value F (a := freeze j (s.cond k) * x m) (b.mono fun _ h z _ => (h z).1 m k)) (map_mul F.value ..).symm
  · have := rank_value F (ε := card s.N * ε) (a := ∑ m, freeze j (s.read m) * x m - .const p n * small (h.depth j))
      (b.mono fun k h z _ => by rw [map_sub (evalAt (K := K) k z), _root_.map_sum (evalAt (K := K) k z)]; exact (h z).2)
    simp only [map_sub F.value, _root_.map_sum F.value, map_mul F.value] at this; exact this

theorem bijective (j) : Function.Bijective (val (F.value (small (h.depth j)))) := by rw [small, val_const]; exact Hom.onMap_bijective _ (scalarMap_bijective _)

theorem follows : s.Follows (s.error ε) Z := by
  have := h.pos; have := h.nonempty
  have le : card s.N * ε + card s.N * (card s.Λ * ε) ≤ s.error ε := sub_nonneg.1 (by unfold error; ring_nf; positivity)
  have le' := le_of_add_le_of_nonneg_left le (by positivity)
  refine ⟨by unfold error; positivity, h.cond, h.read, card s.N * κ, fun j => ⟨(h.reads j).mono fun k h ζ p =>
    ⟨by grw [count, ← (h ζ p).le_kernel]; linarith, (s.excess_value_le₃ _ (h ζ p).exc_le).trans le'⟩, fun F => ?_⟩⟩
  obtain ⟨p, n, G, x, -, w⟩ := h.exists_witness j
  obtain ⟨e, w⟩ := w F
  have : rk (kernel (F.value.comp (freeze j) <| s.cond ·)) ≤ κ + ε := (Lin.Map.rk_image_eq _ _ (h.bijective F j).1).ge.trans
    (le_trans (rk_mono (Lin.Map.image_le_iff.2 fun y m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨y, by simp at m; simp [m]⟩))) w.inverse)
  refine ⟨by grw [count, this]; linarith, le_trans ?_ ((s.excess_range_value_le _ (fun m => excess_kernel_le₂ fun k => range_mul _ (F.value (x m)) ▸ w.kills m k) w.reads).trans le)⟩
  rw [range_mul, (Lin.Map.surjective_iff _).1 (h.bijective F j).2, ← Lin.Map.range, ← span_lattice, e, span_lat]

theorem le_kernel : κ - ε ≤ rk (kernel (F.value <| s.cond ·)) := by
  have e {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K → Bop Ω) : (toMap ((Matrix.of fun k (_ : Unit) => s.cond k).map χ)).ker = kernel (χ <| s.cond ·) := by
    ext; simp [funext_iff, toMap_apply, Unique.forall_iff]
  rw [← e]
  exact le_rk_ker F (fun _ _ => h.cond _) (.of_forall fun j => (h.reads j).mono fun k h ζ p => e (evalAt k ζ) ▸ (h ζ p).le_kernel)

theorem exists_form (real : Realisable Z) (hb : ∀ k, Congruent ε ((power K (θ 0)).1 ^ 3) (s.cond k)) (hc : ∀ m, Congruent ε ((power K (θ 0)).1 ^ 3) (s.read m)) :
    ∃ (c d : Bop K) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ < 1) (b : Form K), c.lattice = lat (Z 0) ∧ ∀ (P : Power K 𝒦) (F : Fibre P),
      exc (val (F.value (.const c hc + .const d hd.le * b))).range (generic F Z) ≤ 49 * s.error ε := by
  rw [pow_three'] at hb hc
  choose b hb using hb; choose c hc using hc
  obtain ⟨p, n, G, x, e, w⟩ := h.exists_witness 0
  have lt := norm_power_lt (K := K) (h.depth 0)
  let d : Form K := small (h.depth 0)
  let y := d * ∑ k, G k * b k
  let I : Form K := fun k => ∑ n ∈ .range k, (-(d * y) k) ^ n
  refine ⟨p, _, n, lt, ∑ m, (d * c m - s.read m * I * ∑ k, G k * b k) * x m, e, fun P F => ?_⟩
  have near {a b : Form K} (h : ∀ k z, ‖z‖ ≤ 1 → (evalAt k z (a - freeze 0 a - d * d * d * b)).rank ≤ ε) := rank_value F (.of_forall h)
  simp only [map_sub F.value, map_mul F.value] at near
  have inv : F.value I * (1 + F.value (d * y)) = 1 := limOp_inverse lt (fun i => Zeros.mul_le' le_rfl (norm_term_le (F.sample y) i)) fun i => by
    simp only [F.sample_apply, I, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  have := (w F).2.lift (χ := F.value) (h.bijective F 0) (central_small ..) (central_small F (h.depth 0)) (by simpa [y] using inv) (h.le_kernel F) (near <| hb ·) (near <| hc ·)
  simp only [map_add F.value, map_mul F.value, map_sub F.value, _root_.map_sum F.value]
  exact (excess_triangle₄ ..).trans ((add_le_add this ((excess_le_dist₂ ..).trans (real.dist_le F h.follows))).trans_eq (by ring))

theorem near (real : Realisable Z) (hb : ∀ k, Tight (s.cond k)) (hc : ∀ m, Tight (s.read m)) : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M →
    excMod (c * M) (P.diag (Z 0)) (generic F Z) ≤ 49 * s.error ε := by
  choose b rank deep using Sum.forall (p := fun a => Tight (Sum.elim s.cond s.read a)).2 ⟨hb, hc⟩ |> fun t a => t a ε h.pos
  filter_upwards [(TendstoNhdsWithinIoi.const_mul (c := (0 : ℝ)) two_pos tendsto_id).eventually (by rw [mul_zero]; exact eventually_all.2 deep), self_mem_nhdsWithin] with c deep (c0 : 0 < c)
  filter_upwards [eventually_all.2 deep, (tendsto_id.const_mul_atTop c0).eventually_ge_atTop (2 * θ 0)] with M deep (le : _ ≤ c * M) P F circle
  have pos : 0 < c * M := by linarith [h.depth 0]
  obtain ⟨p, n, G, x, -, w⟩ := h.exists_witness 0
  let d := F.sample (small (h.depth 0))
  let u := power K (θ 0) * power K (θ 0) * power K (c * M)
  have o : u.1.On ∅ := ((on_power ..).mul (on_power ..)).mul (on_power ..)
  have this (a) : ∃ t, F.sample (b a) = d * d * F.sample (small pos) * t := by
    refine ⟨⟨fun i => u⁻¹ * (F.sample (b a)).1 i, fun i => norm_le_one_iff.1 ?_, (F.sample (b a)).2.2.imp fun S => .imp_right fun k i =>
      ((o.of_mul_eq_one u.mul_inv).mono S.empty_subset).mul (k i)⟩, Subtype.ext (funext fun i => (u.mul_inv_cancel_left _).symm)⟩
    have mul (t) (y : Bop K) := y.exists_on.elim fun S k => (on_power (K := K) ∅ t).norm_mul k.2 S.empty_disjoint
    have := deep a i.1 _ (circle.near i)
    rw [← u.mul_inv_cancel_left (evalAt _ _ _), Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, mul, mul, mul] at this
    simp only [norm_power, ← mul_assoc _ _ (‖_‖), ← Real.rpow_add (one_pos.trans one_lt)] at this
    exact (mul_le_iff_le_one_right (Real.rpow_pos_of_pos (one_pos.trans one_lt) _)).1 (this.trans (Real.rpow_le_rpow_of_exponent_le one_lt.le (by dsimp; linarith)))
  choose t eq using this
  have near (a) := rank_value F (.of_forall fun k z _ => rank a k z)
  simp only [map_sub F.value, show ∀ a, F.value (b a) = _ from fun a => congrArg (limOp P.V) (eq a), map_mul (limOp P.V)] at near
  let y := d * ∑ k, F.sample (G k) * t (.inl k)
  let z := F.sample (small pos) * y
  have inv := limOp_inverse (y := z) (I := ⟨fun i => (∑ n ∈ .range i.1, (-z) ^ n).1 i, fun i => Subtype.property (p := (· ∈ terms _ K)) _ |>.1 i,
    z.2.2.imp fun S => .imp_right fun k i => by simpa using Bop.On.sum fun n _ => (k i).neg.pow n⟩) (norm_power_lt (K := K) pos)
      (fun i => Zeros.mul_le' le_rfl (norm_term_le y i)) (by simp)
  obtain ⟨I, inv⟩ : ∃ I, limOp P.V I * (1 + limOp P.V z) = 1 := ⟨_, inv⟩
  simp only [z, y, map_mul (limOp P.V), _root_.map_sum (limOp P.V)] at inv
  have := (w F).2.lift (χ := F.value) (h.bijective F 0) (central_small ..) (central_small F pos) inv (h.le_kernel F) (near <| .inl ·) (near <| .inr ·)
  refine (excMod_triangle ..).trans ((add_le_add (le_of_eq ((excMod_eq_zero pos).2 ?_)) ((reducedExcess_le_excess ..).trans ((excess_triangle₄ ..).trans
    (add_le_add this ((excess_le_dist₂ ..).trans (real.dist_le F h.follows)))))).trans_eq (by ring))
  rw [← (w F).1]
  refine (lattice_le_sup_ball ?_).trans (sup_le_sup_right (span_le_iff.1 (span_lattice _).le) _)
  rw [sub_add_cancel_left, norm_neg]
  have int (a) : limOp P.V a ∈ aux _ ∅ := ⟨norm_limOp_le .., (Bop.exists_on _).elim fun _ k => k.2.mono (by simp)⟩
  exact Zeros.mul_le' (norm_limOp _ pos fun _ => (norm_power _).le) (sum_mem fun _ _ => mul_mem (sub_mem (mul_mem (int _) (int _))
    (mul_mem (mul_mem (int _) (int _)) (sum_mem fun _ _ => mul_mem (int _) (int _)))) (int _)).1

end Solves
end Problem
end SteinbergForms.Sheets.Lines
