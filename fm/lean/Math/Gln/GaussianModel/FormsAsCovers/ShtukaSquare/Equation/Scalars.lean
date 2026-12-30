import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology
open QuaternionForms hiding red ulim
open scoped Pointwise ENNReal

open Tower in
theorem le_of_near {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] {d : ℕ} [NeZero d] (X : Tower K F late σ d) {t : σ → ℝ} {Q : (σ → ℝ) → Prop}
    (near : ∀ᶠ a in 𝓝 t, Q a) {e : σ → ℚ} (p : Pos e) (l : Pos (t - real e)) {Z} (sat : Saturated Z)
    (h : ∀ a, Q (real a) → Pos (a - e) → ∀ θ ∈ X.𝒜 (t - real a), ∀ c ∈ X.scalars (a - e), X.im (θ * .mk late fun _ => c) (real e) ≤ Z) : X.Γ t ≤ Z := by
  have fin : Rk (X.Γ t ⊓ Z) ⊥ ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (X.fg_Γ t) ⊥) (Rk.mono_left inf_le_left)
  refine inf_eq_left.1 (((X.saturated_Γ t).inf sat).eq_of_le inf_le_left bot_le ?_ fin)
  rw [Tower.Rk_Γ, ENNReal.ofReal_le_iff_le_toReal fin]
  refine le_of_forall_gt_imp_ge_of_dense fun u lt => not_lt.1 fun big => ?_
  have u0 := ENNReal.toReal_nonneg.trans_lt lt
  obtain ⟨a, ⟨near, big, ea⟩, lt'⟩ := exists_below (near.and <| ((X.continuous_len.tendsto t).eventually_const_lt big).and ((isOpen_pos.preimage (continuous_sub_right (real e))).eventually_mem l))
  have a0 : Pos (a - e) := fun j => by simpa [real] using ea j
  obtain ⟨C, sub, f, lo⟩ := X.generate a0 p u0 (by rwa [← X.len_real (a0.add p), sub_add_cancel])
  have := f.fintype
  obtain ⟨θ, m⟩ := ((approx_pos lt').mono fun _ p => X.nonempty p).choice
  have s := isScalar_mk (m.mono fun _ => X.scalar)
  have le : Rk (X.image (fun c : C => .mk late fun _ => c.1) fun _ => real e) ⊥ ≤ .ofReal (Rk (X.Γ t ⊓ Z) ⊥).toReal := by
    rw [ENNReal.ofReal_toReal fin, ← X.Rk_map s.1, image, Submodule.map_iSup]
    refine Rk.mono_left (iSup_le fun c => ?_)
    have i : UltraPower.mk late θ * .mk late (fun _ => c.1) ∈ X.𝒜 (t - real e) := by
      convert X.mul_mem (X.scalar_mem m) (X.scalar_mem (c := fun _ => c.1) (a := real (a - e)) (.of_forall fun n => (approx_rat (a - e) n).symm ▸ sub c.2)) using 2
      ext; simp [real]
    rw [← im_mul]; exact le_inf (by simpa using X.mem_𝒜.1 i (real e)) (h a near a0 _ (X.scalar_mem m) c (sub c.2))
  rw [image_mk] at le
  nth_rw 1 [← Ambient.of_empty] at le
  obtain ⟨w, w1, w2⟩ := exists_between lt
  obtain ⟨w', w3, w4⟩ := exists_between w2
  obtain ⟨q, up, low⟩ := ((Ambient.dimLe_of_Rk (fun _ => X.κ_pos _) (fun _ => finite_row ..) (by simp) (X.exists_dimLe (fun (c : C) _ => c.1) fun _ => real e).choose_spec
    ENNReal.toReal_nonneg le u u0 _ (sub_pos.2 w1)).and (tendsto_snd_pairFilter.eventually (lo _ ((div_lt_one u0).2 w4)))).exists
  rw [div_le_iff₀' u0, ← excess_image_oddEmbedding (f.mul (X.finite ..)) Set.finite_empty, Set.image_empty] at low
  rw [add_sub_cancel] at up
  refine w3.not_ge (low.trans (le_trans (mul_le_mul_of_nonneg_left (excess_mono le_rfl ?_ subset_rfl) u0.le) up))
  rintro _ ⟨_, ⟨c, i, s, j, rfl⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨⟨c, i⟩, mem_tens.2 ⟨c, rfl, s, by simpa, by rw [map_mul, (X.scalar (sub i)).odd_eq_self, (X.scalar (sub i)).ev_eq]⟩⟩

namespace HodgeSquare
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}
  (S : HodgeSquare M)

set_option maxHeartbeats 1600000 in
theorem fixed_generate {D : ℝ × ℝ} (z : 0 ≤ D) {a b : ℝ} (p : 0 < a) (q : 0 < b) : Rk (S.tower.Γ (deg (D + (a, b))))
    (⨆ φ : Bool → {φ : V // φ.1 ∈ thetas n}, S.tower.im (S.pair.fst (theta M (fun _ => φ false) D.1) * S.pair.snd (theta M (fun _ => φ true) D.2)) (deg (a, b))) = 0 := by
  have pos : Pos (deg (a, b)) := Fin.forall_fin_two.2 ⟨p, q⟩
  obtain ⟨e, e0, l⟩ := exists_below (isOpen_pos.eventually_mem pos)
  let Z : Submodule (Values (Op (ground 𝓖).k.lin))ᵐᵒᵖ S.tower.AmbientFunctions :=
    ⨆ φ : Bool → {φ : V // φ.1 ∈ thetas n}, S.tower.im (S.pair.fst (theta M (fun _ => φ false) D.1) * S.pair.snd (theta M (fun _ => φ true) D.2)) (deg (a, b))
  obtain ⟨W, zero, all⟩ : ∃ W, Rk W Z = 0 ∧ ∀ Y, Rk Y Z = 0 → Y ≤ W := ⟨⨆ (Y) (_ : Rk Y Z = 0), Y, Rk.iSup_eq_zero.2 fun _ => Rk.iSup_eq_zero.2 id, fun Y h => le_iSup₂_of_le Y h le_rfl⟩
  have down {Y} (h : Rk Y W = 0) : Rk Y Z = 0 := nonpos_iff_eq_zero.1 ((Rk.triangle Y W Z).trans (by rw [h, zero, add_zero]))
  refine down <| Rk.eq_zero (le_of_near S.tower (Q := fun r => Pos (r - real e - deg D)) (t := deg (D + (a, b))) (Z := W) (e := e) 
    ((isOpen_pos.preimage (f := fun r => r - real e - deg D) (by fun_prop)).eventually_mem (show Pos (_ - _ - _) by rwa [map_add, add_sub_assoc, add_sub_cancel_left]))
    (fun j => Rat.cast_pos.1 (e0 j)) (fun j => ?_) (by intro _ h; exact all _ (down h)) ?_)
  · rw [map_add, add_sub_assoc]; exact add_pos_of_nonneg_of_pos ((Fin.forall_fin_two (p := fun j => 0 ≤ deg D j)).2 z j) (l j)
  rintro r big r0 θ m _ ⟨c, i, c', j, rfl⟩
  obtain ⟨_, ⟨u, mu, rfl⟩, rfl⟩ := (M.scalars (r0 0).le).le i
  obtain ⟨_, ⟨w, mw, rfl⟩, rfl⟩ := (M.scalars (r0 1).le).le j
  let T (t : Fin 2 → ℝ) : UltraPower S.F late := S.pair.fst (theta M (fun _ => u) (t 0)) * S.pair.snd (theta M (fun _ => w) (t 1))
  have scalar (γ t) : IsScalar (theta M γ t) := isScalar_mk (.of_forall fun _ => M.scalar _)
  have rat (q : ℚ) (i) : approx (fun _ : Unit => (q : ℝ)) i () = q := congrFun (approx_rat (fun _ : Unit => q) i) ()
  have split : UltraPower.mk late (fun _ => S.y (M.x ((r - e) 0 • u)) * S.x (M.x ((r - e) 1 • w))) = T (deg D) * T (real r - real e - deg D) := by
    simp only [T]; rw [(((scalar _ _).map S.pair.snd).commute _).mul_mul_mul_comm]
    simp only [← map_mul, ← AddChar.map_add_eq_mul, Pi.sub_apply, add_sub_cancel, real, ← Rat.cast_sub]
    simp only [theta, AddChar.coe_mk, UltraPower.map_mk, rat]
    exact map_mul (UltraPower.mk late) (fun _ => _) fun _ => _
  rintro _ ⟨ξ, k, rfl⟩
  refine all Z (Rk.eq_zero le_rfl) <| (le_iSup_of_le (fun b => bif b then ⟨w, mw⟩ else ⟨u, mu⟩) le_rfl : S.tower.im (T (deg D)) (deg (a, b)) ≤ Z)
    ⟨(θ * T (real r - real e - deg D)) • ξ, ?_, (mul_smul ..).symm.trans (congrArg (· • ξ)
      ((((((scalar _ _).map S.pair.fst).mul ((scalar _ _).map S.pair.snd)).commute θ).left_comm _).trans (congrArg (θ * ·) split.symm)))⟩
  have := S.tower.mul_mem m (S.theta_mem (fun _ => mu) (fun _ => mw) (big 0).le (big 1).le).1 _ _ k
  rwa [show deg (D + (a, b)) - real r + deg ((real r - real e - deg D) 0, (real r - real e - deg D) 1) + real e = deg (a, b) by
    ext j; fin_cases j <;> simp [deg, -Matrix.cons_sub, -Matrix.sub_cons, -Matrix.add_cons, -Matrix.cons_add] <;> ring] at this

end HodgeSquare
end FormsAsCovers.Blur.True
