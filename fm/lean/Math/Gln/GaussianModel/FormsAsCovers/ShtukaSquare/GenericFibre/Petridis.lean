import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] (j : F →ₒ F') {A C P S T : Set F} {B : Set F'}
  {X Y : Submodule Kᵐᵒᵖ F} {y : F} {w : F'} {μ μ' k η ρ e r r' δ Λ : ℝ}

variable (K') in
def lift (B : Set F') (Z : Submodule Kᵐᵒᵖ F) : Submodule K'ᵐᵒᵖ F' := span K'ᵐᵒᵖ (tens (j '' Z) B)

theorem lift_mono (l : X ≤ Y) : lift K' j B X ≤ lift K' j B Y := Submodule.span_mono (tens_mono (image_mono l) subset_rfl)

theorem lift_map (c : F) (X : Submodule Kᵐᵒᵖ F) : lift K' j B (X.map (lmul K c)) = (lift K' j B X).map (lmul K' (ev (j c))) := by
  simp only [lift, Submodule.map_span, tens_eq, Submodule.map_coe, image_image2, image2_image_left, lmul_apply, map_mul, mul_assoc]

theorem lift_ideal (h : w ∣ ev (j y)) : lift K' j B (ideal K y) ≤ ideal K' w :=
  span_le.2 (tens_subset.2 (forall_mem_image.2 fun _ m _ _ => (h.trans (map_dvd ev (map_dvd j m))).mul_right _))

theorem close_of_union (s : S.Finite) (t : T.Finite) (p : 0 < μ) (h : Close K δ r (T ∪ S) ∅) (full : e ≤ excess K μ T ∅) : Close K δ (r - μ * (e - δ)) S T := by
  obtain ⟨pos, y, n, l⟩ := h
  rw [Submodule.span_empty, bot_sup_eq] at l
  replace l : rk _ _ ≤ r := ENNReal.toReal_le_of_le_ofReal pos l
  rw [rk_add (t.union s) le_rfl (Submodule.span_mono subset_union_left)] at l
  have : rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ r - μ * (e - δ) :=
    (rk_mono (t.union s) le_rfl (Submodule.span_mono subset_union_right) le_rfl).trans (by nlinarith [le_rk (K := K) t p y])
  exact ⟨(rk_nonneg ..).trans this, y, n, (ENNReal.ofReal_toReal (ne_top s le_rfl)).ge.trans (ENNReal.ofReal_le_ofReal this)⟩

theorem excess_le_of_close (p : 0 < Λ) : Close K δ r S T → excess K Λ S T ≤ r / Λ + δ
  | ⟨pos, _, n, l⟩ => (excess_le (div_nonneg pos p.le) (by rwa [mul_div_cancel₀ _ p.ne'])).trans (add_le_add le_rfl n)

theorem exists_fraction {ε : ℝ} (pos : 0 < ε) : ∃ θ > 0, ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {a c : F} {A B : Set F} {Λ : ℝ}, A.Finite → B.Finite →
    IsScalar c → 0 < Λ → excess K Λ (tens {a} A) (od '' B) < θ → 1 - θ ≤ excess K Λ A ∅ →
      ∃ τ ∈ span Kᵐᵒᵖ (A ∪ {c}), IsUnit τ ∧ ∃ (g : 𝔖), ∃ q ∈ span Kᵐᵒᵖ B, ‖ev a * od τ - g • q‖ ≤ ε := by
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt (half_pos pos)
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt (half_pos pos) (m + 3)
  refine ⟨θ, θ0, fun {K F _ _ _ _ a c A B Λ} fa fb C p k full => ?_⟩
  obtain ⟨b, h, inv⟩ := C.exists_inv
  rw [(h.commute c).eq] at inv
  obtain ⟨s, j, u, g, y, ny, mem⟩ := exists_unit_denominator (K := K) (θ := θ) (finite_singleton a) (fa.image (b * ·)) (fb.image (b * ·)) p
    (by rwa [h.tens_right, h.odd_image_mul, h.excess_eq]) m.succ_pos
  obtain ⟨q, x, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (mem _ rfl)
  rw [← h.excess_eq, image_empty] at full
  replace j := Submodule.apply_mem_span_image_of_mem_span (lmul K c) j
  replace x := copy_mem_span g⁻¹ (Submodule.apply_mem_span_image_of_mem_span (lmul K c) x)
  simp only [image_union, image_image, image_one, lmul_apply, smul_mul' g, h.fixed, ← mul_assoc, inv, one_mul, mul_one, inv_smul_smul, image_id'] at j x
  refine ⟨c * s, j, C.1.mul u, g, _, x, ?_⟩
  rw [smul_inv_smul, map_mul, C.odd_eq_self, ← (C.commute _).left_comm, ← e, mul_add, add_sub_cancel_left, ← mul_assoc]
  rw [one_div] at lm; push_cast at ny; linarith [rank_mul_le_mid c y w]

variable (const : ∀ a, j (emb K F a) ∈ range (emb K' F'))
include const

theorem lift_span (A : Set F) (B) : lift K' j B (span Kᵐᵒᵖ A) = span K'ᵐᵒᵖ (tens (j '' A) B) := by
  refine (span_le.2 (tens_subset_span (forall_mem_image.2 fun x m => ?_) subset_span)).antisymm (Submodule.span_mono (tens_mono (image_mono subset_span) subset_rfl))
  induction m using Submodule.span_induction with
  | mem x m => exact subset_span ⟨x, m, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => obtain ⟨b, e⟩ := const c.unop; simpa [e] using Submodule.smul_mem _ (MulOpposite.op b) a

theorem lift_sup (X Y : Submodule Kᵐᵒᵖ F) : lift K' j B (X ⊔ Y) = lift K' j B X ⊔ lift K' j B Y := by
  conv_lhs => rw [← X.span_eq, ← Y.span_eq, ← Submodule.span_union, lift_span j const]
  simp only [lift, tens_eq, image_union, image2_union_left, Submodule.span_union]

theorem Rk_lift_le (d : w ∣ ev (j y)) (h : ∀ Z ≤ X, Rk (lift K' j B X) (lift K' j B Z ⊔ ideal K' w) ≤ .ofReal k * Rk X Z + .ofReal η) (S : Finset F) (s : ∀ c ∈ S, IsScalar c) :
    Rk (lift K' j B (S.sup fun c => X.map (lmul K c))) (ideal K' w) ≤ .ofReal k * Rk (S.sup fun c => X.map (lmul K c)) (ideal K y) + S.card * .ofReal η := by
  classical
  induction S using Finset.induction with
  | empty => exact (Rk.eq_zero ((lift_mono j (by simp)).trans (lift_ideal (K := K) j d))).trans_le bot_le
  | insert c S n i =>
    rw [Finset.forall_mem_insert] at s
    rw [Finset.sup_insert, sup_comm, lift_sup j const, Rk.sup_left, Rk.sup_left, Finset.card_insert_of_notMem n]
    specialize i s.2
    generalize (S.sup fun c => X.map (lmul K c)) = V at i
    have : Rk (lift K' j B (X.map (lmul K c))) (lift K' j B V ⊔ ideal K' w) ≤ .ofReal k * Rk (X.map (lmul K c)) (V ⊔ ideal K y) + .ofReal η := by
      rw [lift_map, Rk.map_left, Rk.map_left, ← Rk.self_inf X]
      refine (Rk.anti_right (sup_le ?_ ?_)).trans (h _ inf_le_left)
      · rw [← Submodule.map_le_iff_le_comap, ← lift_map]
        exact (lift_mono j (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans ((lift_sup j const ..).trans_le (sup_le_sup_left (lift_ideal j d) _))
      · rw [(s.1.map j).ev_eq]; exact ((s.1.map j).comap_ideal w).ge.trans (Submodule.comap_mono le_sup_right)
    exact (add_le_add i this).trans_eq (by push_cast; ring)

variable [Serves K F] [Serves K' F']

set_option maxHeartbeats 400000 in
theorem close_of_lift (a : A.Finite) (b : B.Finite) (fin : C.Finite) (f : P.Finite) (scalar : ∀ c ∈ C, IsScalar c) (sub : C * A ⊆ span Kᵐᵒᵖ P) (p : 0 < μ) (p' : 0 < μ')
    (hρ : ρ ∈ Ioo 0 1) (pos : 0 < e) (lo : 1 - e ≤ excess K' μ (j '' C * B) ∅) (lo' : 1 - e ≤ excess K μ' P ∅) (hi : Close K e (μ' * (1 + e)) P ∅)
    (few : Close K' e r (tens (j '' A) B) ∅) (lt : r < r') : Close K (8 * e / (1 - ρ)) (r' / (ρ * μ / μ')) A ∅ := by
  lift C to Finset F using fin
  obtain ⟨ρ0, ρ1⟩ := hρ
  obtain ⟨h0, y, ny, hi⟩ := hi
  obtain ⟨r0, u, nu, few⟩ := few
  rw [Submodule.span_empty, bot_sup_eq] at hi few
  obtain ⟨w, uw, d, nw⟩ := exists_ideal_sup K' u (ev (j y))
  replace d := d (dvd_refl (ev (j y)))
  rw [norm_hom, j.rank_map] at nw
  replace hi : rk _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal h0 hi
  replace few : rk _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal r0 ((Rk.anti_right uw).trans few)
  have k0 : 0 < ρ * μ / μ' := by positivity
  have kμ : ρ * μ / μ' * μ' = ρ * μ := div_mul_cancel₀ _ p'.ne'
  generalize ρ * μ / μ' = k at k0 kμ
  obtain ⟨η, q, ηr, small⟩ : ∃ η > 0, η < r' - r ∧ C.card * η < μ * e :=
    ((eventually_lt_nhds (sub_pos.2 lt)).and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (mul_pos p pos))).exists_gt
  have ab := finite_tens (a.image j) b
  have le {X} (l : X ≤ span Kᵐᵒᵖ A) := (lift_mono (K' := K') (B := B) j l).trans (lift_span j const ..).le
  obtain ⟨X, xa, ⟨S, gen⟩, best⟩ : ∃ X ≤ span Kᵐᵒᵖ A, X.FG ∧ ∀ X' ≤ span Kᵐᵒᵖ A,
      k * rk X' (ideal K y) - rk (lift K' j B X') (ideal K' w) ≤ k * rk X (ideal K y) - rk (lift K' j B X) (ideal K' w) + η := by
    let f (X : Iic (span Kᵐᵒᵖ A)) := k * rk X.1 (ideal K y) - rk (lift K' j B X.1) (ideal K' w)
    have bdd : BddAbove (range f) := ⟨_, forall_mem_range.2 fun X => (sub_le_self _ (rk_nonneg ..)).trans (mul_le_mul_of_nonneg_left (rk_mono a le_rfl X.2 le_rfl) k0.le)⟩
    obtain ⟨⟨V, v⟩, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ X, f X) (half_pos q))
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos q) k
    obtain ⟨X, x, g, near⟩ := Rk.exists_fg_near (ne_top (Y := ideal K y) a v) (ENNReal.ofReal_pos.2 d).ne'
    refine ⟨X, x.trans v, g, fun X' m => (le_ciSup bdd ⟨X', m⟩).trans ?_⟩
    have h : rk V (X ⊔ ideal K y) ≤ δ := ENNReal.toReal_le_of_le_ofReal d.le near.le
    have := rk_mono (Y := ideal K' w) ab (le v) (lift_mono j x) le_rfl
    change _ < k * rk V _ - rk (lift K' j B V) _ at big
    rw [rk_add a v x] at big
    linarith [mul_le_mul_of_nonneg_left h k0.le]
  have grow := Rk_lift_le (B := B) (X := X) (k := k) (η := η) j const d (fun V v => by
    rw [← ENNReal.ofReal_toReal (ne_top a xa), ← ENNReal.ofReal_mul k0.le, ← ENNReal.ofReal_add (by positivity) q.le,
      ENNReal.le_ofReal_iff_toReal_le (ne_top ab (le xa)) (by positivity)]
    have := best V (v.trans xa)
    rw [rk_add a xa v, rk_add ab (le xa) (lift_mono j v)] at this
    have m := mul_le_mul_of_nonneg_left (rk_mono a xa le_rfl (le_sup_left (a := V) (b := ideal K y))) k0.le
    change rk _ _ ≤ k * rk _ _ + η; linarith) C scalar
  obtain ⟨z, mem, dvd⟩ := exists_sample K S.finite_toSet
  replace dvd : X ≤ ideal K z := gen ▸ span_le.2 dvd
  rw [gen] at mem
  have part {c} (m : c ∈ C) : X.map (lmul K c) ≤ C.sup fun c => X.map (lmul K c) := Finset.le_sup (f := fun c => X.map (lmul K c)) m
  have vp : (C.sup fun c => X.map (lmul K c)) ≤ span Kᵐᵒᵖ P := Finset.sup_le fun c m => (Submodule.map_mono xa).trans <| by
    rw [Submodule.map_span]; exact span_le.2 (image_subset_iff.2 fun s i => sub (mul_mem_mul m i))
  have vz : (C.sup fun c => X.map (lmul K c)) ≤ ideal K z := Finset.sup_le fun c m => Submodule.map_le_iff_le_comap.2 (dvd.trans ((scalar c m).comap_ideal z).ge)
  generalize (C.sup fun c => X.map (lmul K c)) = V at grow part vp vz
  have up : rk V (ideal K y) ≤ μ' * (‖z‖ + 3 * e) := by
    obtain ⟨u, i, j, n⟩ := exists_ideal_sup K z y
    have := (le_rk f p' u).trans (rk_mono f le_rfl le_rfl (sup_le (vz.trans i) j))
    rw [rk_add f le_rfl vp] at hi
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add lo' n) ny) p'.le]
  replace up := mul_le_mul_of_nonneg_left up k0.le
  rw [← mul_assoc, kμ] at up
  have low : μ * (‖z‖ - 3 * e) ≤ rk (lift K' j B V) (ideal K' w) := by
    have cb := (C.finite_toSet.image j).mul b
    refine le_trans (mul_le_mul_of_nonneg_left ?_ p.le) ((le_rk (finite_tens (finite_singleton (j z)) cb) p w).trans
      (rk_mono (finite_tens (f.image j) b) ((lift_mono j vp).trans (lift_span j const ..).le) (span_le.2 (tens_subset.2 ?_)) le_rfl))
    · linarith [j.rank_map z ▸ le_excess_single (K := K') cb p (j z), mul_le_mul_of_nonneg_left lo (norm_nonneg z), mul_le_mul_of_nonneg_left (GaussianFoundations.Laurent.rank_le_one z) pos.le]
    rintro _ rfl _ ⟨_, ⟨c, m, rfl⟩, s, i, rfl⟩
    have h := (scalar c m).map j
    exact subset_span (mem_tens.2 ⟨_, ⟨c * z, part m ⟨z, mem, rfl⟩, rfl⟩, s, i, by simp only [map_mul, h.ev_eq, h.odd_eq_self, ← mul_assoc, (h.commute (ev (j z))).eq]⟩)
  replace grow : rk (lift K' j B V) (ideal K' w) ≤ k * rk V (ideal K y) + C.card * η := by
    have := rk_nonneg V (ideal K y)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (grow.trans_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul k0.le, rk, ENNReal.ofReal_toReal (ne_top f vp), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast]
  have share : ‖z‖ - 3 * e ≤ ρ * (‖z‖ + 3 * e) + e := le_of_mul_le_mul_left (by linarith) p
  obtain ⟨x, zx, yx, nx⟩ := exists_ideal_sup K z y
  have final := div_nonneg (r0.trans lt.le) k0.le
  refine ⟨final, x, nx.trans ((le_div_iff₀ (by linarith)).2 (by linarith [mul_le_mul_of_nonneg_left ρ1.le pos.le, mul_nonneg (norm_nonneg y) ρ0.le])), ?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top a le_rfl) final]
  refine (rk_mono a le_rfl le_rfl (le_sup_of_le_right (sup_le (dvd.trans zx) yx))).trans ((le_div_iff₀' k0).2 ?_)
  have := best _ le_rfl
  rw [rk_add a le_rfl xa, lift_span j const] at this
  linarith [rk_nonneg (lift K' j B X) (ideal K' w)]

end FormsAsCovers.Blur.Bridge
