import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ZeroEstimate

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms Submodule Filter Topology Total
open scoped ENNReal

variable {E κ 𝔾 R : Type} [AddCommGroup E] [Module ℚ E] {S : Set (Val E)} {𝔅 : Point S} {d : ℕ} [Ring R] {X : Total R S d} {σ : R} {W D D' k : Val E → ℝ} {η : ℝ} {w t μ : ℚ}

theorem Total.nakayama {I : Submodule X.Λ X.Amb} (p : IsPolytope k) (ideal : ∀ φ, (∀ c, 𝔅 c φ ≤ 0) → I.map (X.act (X.x φ)) ≤ I) (pos : 0 < μ) (pη : 0 ≤ η)
    (h : X.G (X.V 𝔅 k) (I ⊔ X.V 𝔅 (k + (μ : ℝ) • 𝔅.B)) ≤ .ofReal (μ ^ 2 * η)) :
    ∀ᶠ M : ℚ in atTop, X.G (X.V 𝔅 k) (I ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) ≤ .ofReal (M ^ 2 * (16 * η)) := by
  let L (s : ℚ) := X.V 𝔅 (k + (s : ℝ) • 𝔅.B)
  have anti : Antitone L := fun s s' l => V_le fun c => add_le_add le_rfl (mul_le_mul_of_nonpos_right (Rat.cast_le.2 l) (𝔅.B_nonpos c))
  have zero : L 0 = X.V 𝔅 k := by simp [L]
  have layer (j : ℕ) (s : ℚ) (z : 0 ≤ s) (l : s ≤ 2 ^ j * (μ / 2)) : X.G (L s) (I ⊔ L (s + μ / 2)) ≤ 2 ^ j * .ofReal (μ ^ 2 * η) := by
    induction j generalizing s with
    | zero => rw [pow_zero, one_mul] at l ⊢; exact (X.G.mono (zero ▸ anti z) (sup_le_sup_left (anti (by linarith)) _)).trans h
    | succ j ih =>
      let y (b : Bool) := bif b then 𝔅.ϖ else 𝔅.ϖ'
      have e : hull y = 𝔅.B := funext fun G => le_antisymm (ciSup_le (by simp [y, Point.B])) (max_le (le_hull y true G) (le_hull y false G))
      have gen := generate_V (X := X) (𝔅 := 𝔅) y (a := fun _ => s / 2) (T := s) (M := μ / 2) (k := k + (s : ℝ) • 𝔅.B)
        (Z := ⨆ b, (L (s / 2)).map (X.act (X.x ((s / 2) • y b)))) p (fun _ => by positivity) (by simp; linarith) (by positivity) (by simp [e]) fun b ξ m =>
          mem_sup_left <| mem_iSup_of_mem b ⟨X.x (-((s / 2) • y b)) • ξ, (X.isSection_x _).mem_V m fun c => by
            rw [e]; poles [map_neg (𝔅 c) ((s / 2) • y b), Val.map_rat (𝔅 c) (s / 2) (y b)], by simp [← mul_smul, ← AddChar.map_add_eq_mul]⟩
      rw [e, add_assoc, ← add_smul, ← Rat.cast_add] at gen
      refine (X.G.triangle _ _ _).trans ((add_le_add gen.le le_rfl).trans ?_)
      grw [zero_add, X.G.sup_le_add, X.G.eq_zero (X := X.V ..) le_sup_right, add_zero, X.G.iSup_le_sum]
      refine (Finset.sum_le_sum fun b _ => le_trans ?_ (ih (s / 2) (by positivity) (by rw [pow_succ] at l; linarith))).trans_eq (by simp; ring)
      have n (c) : 𝔅 c ((s / 2) • y b) ≤ 0 := by
        rw [Val.map_rat]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by cases b; exacts [(𝔅.neg c).2, (𝔅.neg c).1])
      refine le_trans (X.G.anti_right ?_) (X.G.map_le ..)
      rw [Submodule.map_sup]
      refine sup_le_sup (ideal _ n) ((X.isSection_x _).map_le fun c => ?_)
      poles [Val.map_rat (𝔅 c) (s / 2) (y b), mul_le_mul_of_nonneg_left (e ▸ le_hull y b (𝔅 c)) (Rat.cast_nonneg.2 z)]
  filter_upwards [eventually_ge_atTop (μ / 2)] with M l
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near ((one_le_div (half_pos pos)).2 l) one_lt_two
  rw [le_div_iff₀ (half_pos pos)] at lo; rw [div_lt_iff₀ (half_pos pos)] at hi
  refine le_trans (X.G.mono (by simp [zero]) (sup_le_sup_left (anti (by simpa using hi.le)) _)) ((X.G.le_sum_chain (fun i => I ⊔ L (i * (μ / 2))) (2 ^ (j + 1))).trans ?_)
  refine (Finset.sum_le_sum fun (i : ℕ) (m : i ∈ Finset.range (2 ^ (j + 1))) => le_trans ?_
    (layer (j + 1) (i * (μ / 2)) (by positivity) (by gcongr; exact mod_cast (Finset.mem_range.1 m).le))).trans ?_
  · grw [X.G.sup_le_add, X.G.eq_zero le_sup_left]; simp [add_mul]
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), Finset.sum_const, ← ENNReal.ofReal_nsmul]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [← lo]; simp only [Finset.card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

theorem Total.eventually_global [Finite κ] {s : κ → R} {W : κ → Val E → ℝ} {P} (h : ∀ v, X.IsSection (s v) (W v)) (p : IsPolytope D) (p' : IsPolytope D') (q : IsPolytope k)
    (l : ∀ c, D (𝔅 c) ≤ k (𝔅 c)) (pos : 0 < η) (le : P ≤ ⨆ v, (X.V 𝔅 D').map (X.act (s v))) : ∀ᶠ M : ℚ in atTop,
    X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) (⨆ v, (X.Γ (D' + (M : ℝ) • 𝔅.A)).map (X.act (s v))) ≤ X.G (X.V 𝔅 k) (P ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) + .ofReal (M ^ 2 * η) := by
  obtain ⟨K, pK, kK, DK, WK⟩ : ∃ K, IsPolytope K ∧ k ≤ K ∧ D ≤ K ∧ ∀ v, W v + D' ≤ K := by
    have := Fintype.ofFinite κ
    let f (v : Option κ) := v.elim (k ⊔ D) (W · + D')
    have l (v) := Finset.le_sup' f (Finset.mem_univ v)
    exact ⟨_, .finsetSup' Finset.univ_nonempty (P := f) (by rintro (_ | v) -; exacts [q.sup p, (h v).1.add p']), le_sup_left.trans (l none), le_sup_right.trans (l none), fun v => l (some v)⟩
  filter_upwards [eventually_ge_atTop 0, X.eventually_vol_B 𝔅 pK pos] with M z small
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  set I := ⨆ v, (X.Γ (D' + (M : ℝ) • 𝔅.A)).map (X.act (s v))
  have sub : I ≤ X.Γ (K + (M : ℝ) • 𝔅.A) := iSup_le fun v => map_le_iff_le_comap.2 fun ξ m =>
    X.Γ_le ((h v).1.add (p'.add pA)) (pK.add pA) (fun G => by poles [WK v G]) ((h v).2 (p'.add pA) m)
  refine (X.G.triangle _ (I ⊔ X.Γ (K + (M : ℝ) • 𝔅.B)) _).trans (add_le_add ?_ ((X.G.self_sup ..).trans_le ((X.G.anti_right bot_le).trans small)))
  refine le_trans ?_ (X.G.mono (Y := I ⊔ X.V 𝔅 (K + (M : ℝ) • 𝔅.B)) (Γ_le_V (p.add pA) (by simpa)) (sup_le (le.trans (iSup_le fun v => ?_))
    (le_sup_of_le_right (V_le fun c => by poles [kK (𝔅 c)]))))
  · rw [← X.G.inf_self _ (I ⊔ X.V ..)]
    refine X.G.anti_right ?_
    grw [X.Γ_le (p.add pA) (pK.add pA) fun G => by poles [DK G], sup_inf_assoc_of_le _ sub, inf_comm, inf_V_le pK z]
  · grw [V_le_sup (X := X) (𝔅 := 𝔅) p' z, Submodule.map_sup]
    exact sup_le_sup (le_iSup_of_le v le_rfl) ((h v).map_le fun c => by poles [WK v (𝔅 c)])

variable [Fintype κ] {lam u : 𝔅.C → ℝ} {Q δ e : ℚ} {r r' : ℝ}

theorem Frame.coker_le [Nonempty κ] (F : Frame 𝔅 d lam Q δ u) {ζ : κ → E} {I : Submodule X.Λ X.Amb} (near : ∀ c, Q * |hull ζ (𝔅 c) - lam c| ≤ u c) (pe : 0 ≤ e) (ew : e ≤ w)
    (pδ : 0 ≤ δ) (pt : 3 * δ ≤ t) (big : Fintype.card κ * w ≤ w + t) (hQ : w + t + 16 * δ ≤ Q) (pM : 0 ≤ μ)
    (long : .ofReal (μ ^ 2 * r) ≤ X.G ((X.V 𝔅 (F.poly (w + t) (-3))).map (X.act 1)) (X.V 𝔅 (F.poly (w + t) 6 + (μ : ℝ) • 𝔅.B))) :
    X.G (X.V 𝔅 (F.poly (w + t) 6)) (I ⊔ X.V 𝔅 (F.poly (w + t) 6 + (μ : ℝ) • 𝔅.B)) ≤ .ofReal (μ ^ 2 * (X.deg 𝔅 (F.poly (w + t) 6) - r)) +
      ∑ v, X.G (X.V 𝔅 (F.poly (e + t) 3 + lin ((w - e) • ζ v))) (I ⊔ X.V 𝔅 (F.poly (w + t) 6 + (μ : ℝ) • 𝔅.B)) := by
  have pκ : (1 : ℚ) ≤ Fintype.card κ := mod_cast Fintype.card_pos
  obtain ⟨T, eT⟩ : ∃ T, T = Fintype.card κ * (w - e) := ⟨_, rfl⟩
  have lT : w - e ≤ T ∧ T ≤ w + t := by constructor <;> nlinarith only [eT, pκ, ew, pe, big]
  have rest (c) := F.bounds (w + t - T) 0 c
  have out (c) := F.bounds (w + t) 6 c
  have src (c) := F.bounds (w + t) (-3) c
  have gen := generate_V (X := X) (𝔅 := 𝔅) ζ (a := fun _ => w - e) (T := T) (k := F.poly (w + t) 6) (Z := ⨆ v, X.V 𝔅 (F.poly (e + t) 3 + lin ((w - e) • ζ v)))
    (F.isFlat (w + t - T) 0).1 (fun _ => sub_nonneg.2 ew) (by rw [Finset.sum_const, eT]; simp) pM
    (fun c => by poles [rest c, out c, scale le_rfl (near c) T]) fun v => le_sup_of_le_left <| le_iSup_of_le v <| V_le fun c => by
      poles [rest c, F.bounds (e + t) 3 c, scale le_rfl (near c) (T - (w - e)), Val.map_rat (𝔅 c) (w - e) (ζ v)]
  have sub : (X.V 𝔅 (F.poly (w + t) (-3))).map (X.act 1) ≤ X.V 𝔅 (F.poly (w + t - T) 0 + (T : ℝ) • hull ζ) :=
    X.isSection_one.map_le fun c => by poles [rest c, src c, scale le_rfl (near c) T]
  refine (X.G.triangle _ _ _).trans (add_le_add (Total.coker_le (F.isFlat (w + t) 6) pM (fun _ => le_rfl)
    (X.G.eq_zero (le_sup_of_le_left (X.isSection_one.map_le fun c => by poles [out c, src c]))) long) ?_)
  grw [X.G.sup_le_add, X.G.eq_zero (X := X.V ..) le_sup_right, add_zero, sub]
  refine (X.G.triangle _ _ _).trans ((add_le_add gen.le le_rfl).trans ?_)
  grw [zero_add, X.G.sup_le_add, X.G.eq_zero (X := X.V ..) le_sup_right, add_zero, X.G.iSup_le_sum]

variable {ι : Type} [Fintype ι] [Nonempty ι] [Group 𝔾] [MulAction 𝔾 𝔅.C] [DistribMulAction 𝔾 E] [MulSemiringAction 𝔾 R] {g : ι → 𝔾} {τ : ι → E} {z : E} {b : ℚ}

theorem Grid.exists_monomial {k N : ℕ} {ε} (h : Grid κ 𝔅 d lam ε k N (fun i c => lam (g i • c) + 𝔅 c (τ i)) z) (sym : X.Symmetric 𝔾) (fix : 𝔅.Fixed 𝔾)
    (F : Frame 𝔅 d lam Q δ u) (hσ : X.IsSection σ W) (hW : ∀ c, W (𝔅 c) ≤ w * lam c - u c) (hε : ∀ c, Q * ε c ≤ u c) (hε' : ∀ i c, Q * ε c ≤ u (g i • c)) {ρ K : ℚ}
    (eρ : ρ = 2 * t + b) (eK : K = ρ * k) (eb : e = Fintype.card κ * b) (pδ : 0 ≤ δ) (ew : e ≤ w) (pb : 0 ≤ b) (pt : 3 * δ ≤ t) (big : w + t + K + ρ + 16 * δ ≤ Q) (pη : 0 ≤ η)
    (long : .ofReal ((ρ * N : ℚ) ^ 2 * r) ≤ X.G ((X.V 𝔅 (F.poly (t + K) (-2))).map (X.act σ)) (X.V 𝔅 (F.poly (w + t + K) 2 + ((ρ * N : ℚ) : ℝ) • 𝔅.B)))
    (long' : .ofReal ((b * N : ℚ) ^ 2 * r') ≤ X.G ((X.V 𝔅 (F.poly t (-3))).map (X.act 1)) (X.V 𝔅 (F.poly t 16 + ((b * N : ℚ) : ℝ) • 𝔅.B)))
    (count : ρ ^ 2 * (X.deg 𝔅 (F.poly (w + t + K) 2) - r) ≤ Fintype.card ι * (b ^ 2 * η)) :
    ∃ i, X.G (X.V 𝔅 (F.poly (e + t) 3 + lin ((w - e) • g i • (z - τ i)))) ((X.V 𝔅 (F.poly t (-3))).map (X.act (g i • (σ * X.x (-(w • τ i))))) ⊔
      X.V 𝔅 (F.poly (w + t) 6 + ((b * N : ℚ) : ℝ) • 𝔅.B)) ≤ .ofReal ((b * N : ℚ) ^ 2 * (X.deg 𝔅 (F.poly (e + t) 3) - (r' - η))) := by
  have pρ : 0 ≤ ρ := by linarith only [eρ, pb, pt, pδ]
  have pK : 0 ≤ K := eK ▸ by positivity
  refine (h.exists_long sym fix F (fun _ _ => rfl) hσ hW hε hε' eρ eK pδ (le_trans (eb ▸ by positivity) ew) pb pt big pη long long' count).imp fun i best => ?_
  obtain ⟨y, o, rfl, near⟩ := h.zoom i
  have : Nonempty κ := ⟨o⟩
  refine F.zoom (lam₀ := fun c => lam c - 𝔅 c (τ i)) (y := (y · - τ i)) (ε := ε) sym fix (fun c => sub_le_iff_le_add.2 (h.inside i c).1)
    (fun c => ⟨?_, fun j n => ?_⟩) (hσ.mul (X.isSection_x _)) (fun c => ?_) (hε' i) (sub_add_cancel w e).symm eb pδ (sub_nonneg.2 ew) pb pt (by linarith only [big, pρ, pK]) best
  · simpa only [hull, map_sub, ← ciSup_sub (Set.finite_range _).bddAbove, sub_sub_sub_cancel_right] using (near c).1
  · poles [(near c).2 j n, map_sub (𝔅 c) (y j) (τ i)]
  · have : 0 ≤ e := eb ▸ by positivity
    poles [hW c, F.bounds 0 0 c, map_neg (𝔅 c) (w • τ i), Val.map_rat (𝔅 c) w (τ i)]

end FormsAsCovers.Blur.Periods
