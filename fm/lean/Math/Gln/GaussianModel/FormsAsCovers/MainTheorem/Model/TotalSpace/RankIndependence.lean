import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace FormsAsCovers.Summit.Lengths
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf.Ring Filter Topology Finset
open Grand.Toric (seg)
open Grand.Lower (cube isPolytope_cube cube_nonneg)
open scoped ENNReal

section
variable {R M : Type} [OpField R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {U V : Submodule Rᵐᵒᵖ M}

def dim (U : Submodule Rᵐᵒᵖ M) : ℝ := (Rk U ⊥).toReal

theorem dim_sup {g : M →ₗ[Rᵐᵒᵖ] M} (i : Function.Injective g) (u : Rk U ⊥ ≠ ∞) (v : Rk V ⊥ ≠ ∞) : dim (U.map g ⊔ V) + dim (U ⊓ V.comap g) = dim U + dim V := by
  have := Rk.sup_add_inf (X := U.map g) (Y := V) bot_le
  rw [Submodule.map_inf_eq_map_inf_comap, gauge_map_eq _ i, gauge_map_eq _ i] at this
  have fin := ENNReal.add_ne_top.1 (this.trans_ne (ENNReal.add_ne_top.2 ⟨u, v⟩))
  rw [dim, dim, ← ENNReal.toReal_add fin.1 fin.2, this, ENNReal.toReal_add u v]; rfl

end

variable {K F E E' ι β γ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d d' : ℕ}

section
variable (X : Variety K E d) {D C : Val E → ℝ}

theorem exact_seg (p : IsPolytope D) (φ : E) : letI A := X.Γ fun G => D G + seg φ G + G φ; letI B := X.Γ fun G => D G + seg φ G
    A ⊓ B = X.Γ (fun G => D G + G φ) ∧ A ⊔ B = X.Γ fun G => D G + 2 * seg φ G := by
  convert Γ_exact X (D := fun G => D G + G φ) (by fun_prop) φ using 4 <;> simp only [seg] <;> grind

theorem cover_seg (φ : E) (n : ℕ) {Y} (p : IsPolytope D) (h : ∀ i ≤ n, X.Γ (fun G => D G + seg φ G + i * G φ) ≤ Y) :
    X.Γ (fun G => D G + (n + 1) * seg φ G) ≤ Y := by
  induction n generalizing D with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    refine (X.Γ_mono fun G => ?_).trans ((exact_seg X (p.add ((Toric.isPolytope_seg φ).nsmul n)) φ).2.ge.trans (sup_le
      ((X.Γ_mono fun G => ?_).trans (ih (D := fun G => D G + G φ) (by fun_prop) fun i l => (X.Γ_mono fun G => ?_).trans (h (i + 1) (by omega))))
      ((X.Γ_mono fun G => ?_).trans (ih p fun i l => h i (by omega))))) <;> simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul n (seg φ G), Nat.cast_succ] <;> linarith

omit [Module ℚ E'] in
theorem exists_cover (f : E' →+ E) (e : ι → E') (n : ℕ) (I : Finset ι) : ∃ s : Finset E', #s ≤ (n + 1) ^ #I ∧ (∀ φ ∈ s, ∀ G : Val E', G φ ≤ n * ∑ j ∈ I, seg (e j) G) ∧
    ∀ {D Y}, IsPolytope D → (∀ φ ∈ s, X.Γ (fun G => D G + ∑ j ∈ I, seg (f (e j)) G + G (f φ)) ≤ Y) → X.Γ (fun G => D G + (n + 1) * ∑ j ∈ I, seg (f (e j)) G) ≤ Y := by
  classical
  induction I using Finset.cons_induction with
  | empty => exact ⟨{0}, by simp⟩
  | cons a I _ ih =>
    obtain ⟨s, card, le, h⟩ := ih
    refine ⟨image₂ (· + · • e a) s (Iic n), (card_image₂_le ..).trans (by grw [card_cons, pow_succ, card, Nat.card_Iic]), ?_⟩
    simp only [forall_mem_image₂, sum_cons, map_add, map_nsmul, nsmul_eq_mul, mem_Iic]
    refine ⟨fun φ m i l G => ?_, fun {D Y} p k => ?_⟩
    · have : 0 ≤ seg (e a) G := le_max_right ..
      grw [le φ m G, show G (e a) ≤ seg (e a) G from le_max_left .., l]; linarith
    have q : IsPolytope fun G => ∑ j ∈ I, seg (f (e j)) G := by fun_prop
    refine (X.Γ_mono fun G => ?_).trans (h (p.add ((Toric.isPolytope_seg (f (e a))).nsmul (n + 1))) fun φ m => (X.Γ_mono fun G => ?_).trans
      (cover_seg X (f (e a)) n ((p.add q).add (isPolytope_unit (f φ))) fun i l => (X.Γ_mono fun G => ?_).trans (k φ m i l))) <;>
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (seg _ G), Nat.cast_succ] <;> linarith

theorem exists_cube : ∃ e : Fin d → E, 0 < X.vol (cube e) := by
  obtain ⟨s, ne, eq⟩ := X.polytope
  have := (vol_pos X).trans_le (vol_mono X (W := cube fun φ : s => φ.1) (eq.le.trans fun G => sup'_le _ _ fun φ m =>
    (le_max_left ..).trans (single_le_sum (fun (φ : s) _ => Toric.seg_nonneg φ.1) (mem_univ ⟨φ, m⟩) G)))
  rw [X.vol_eq (isPolytope_cube _), div_pos_iff_of_pos_right (by positivity), cube, Chow.of_sum fun _ _ => Toric.isToric_seg _, Fintype.sum_pow, map_sum] at this
  obtain ⟨e, -, pos⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt this)
  refine ⟨(e ·), ?_⟩
  rw [X.vol_eq (isPolytope_cube _)]
  rw [cube, Chow.of_sum fun _ _ => Toric.isToric_seg _, Fintype.sum_pow, map_sum]
  refine div_pos (sum_pos' (fun p _ => ?_) ⟨id, mem_univ _, pos⟩) (by positivity)
  cases d
  · simpa using pos.le
  rw [Fin.prod_univ_succ]
  exact Place.num_nonneg _ (Toric.seg_nonneg _) (prod_mem fun _ _ => Place.of_mem_nef (Toric.isPolytope_seg _))

theorem eventually_vol_lt (p : IsPolytope D) (c : IsPolytope C) {r} (l : X.vol D < r) : ∀ᶠ n : ℕ in atTop, X.vol (D + (n : ℝ)⁻¹ • C) < r := by
  filter_upwards [(((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (X.vol (D + C) - X.vol D)).const_add (X.vol D)).eventually_lt_const (u := r) (by simpa)] with n h
  exact h.trans_le' (by simpa using vol_add_smul_le X p c (q := (n : ℚ)⁻¹) (by positivity) n.cast_inv_le_one)

theorem exists_into (c : IsPolytope C) (big : 0 < X.vol C) (p : IsPolytope D) : ∃ (k : ℕ) (σ : X.Lim), IsUnit σ ∧ (X.Γ D).map (X.act σ) ≤ X.Γ (k • C) := by
  have step (φ : E) : ∃ (k : ℕ) (σ : X.Lim), IsUnit σ ∧ σ ∈ X.𝒜 (k • C) ∧ X.unit φ * σ ∈ X.𝒜 (k • C) := by
    obtain ⟨k, z, lt⟩ := ((eventually_gt_atTop 0).and (eventually_vol_lt X c (Toric.isPolytope_seg φ) (lt_add_of_pos_left _ big))).exists
    have e : k • C + seg φ = (k : ℝ) • (C + (((k : ℚ)⁻¹ : ℚ) : ℝ) • seg φ) := by simp [smul_smul, z.ne', Nat.cast_smul_eq_nsmul ℝ k C, -nsmul_eq_mul]
    replace lt : X.vol (k • C + seg φ) < X.vol (k • C) + X.vol (k • C) := by
      rw [e, ← Nat.cast_smul_eq_nsmul ℝ, vol_nat_smul X c, vol_nat_smul X (c.add ((Toric.isPolytope_seg φ).ratCast_smul (by positivity))), ← mul_add]
      exact mul_lt_mul_of_pos_left (by simpa using lt) (by positivity)
    obtain ⟨_, ⟨⟨ξ, a, rfl⟩, b⟩, ne⟩ := (Submodule.ne_bot_iff ((X.Γ (k • C)).map (X.act (X.unit φ)) ⊓ X.Γ (k • C))).1 fun e => lt.not_ge <| by
      have := Rk.sup_add_inf (X := (X.Γ (k • C)).map (X.act (X.unit φ))) (Y := X.Γ (k • C)) bot_le
      rw [e, Rk.self, add_zero, gauge_map_eq _ (injective_act X (X.unit.val_isUnit φ)), Rk_Γ, ← ENNReal.ofReal_add (by simp) (by simp)] at this
      refine (ENNReal.ofReal_le_ofReal_iff (by simp)).1 (this.ge.trans (Rk_le_vol X (sup_le ?_ (X.Γ_mono (le_add_of_nonneg_right (Toric.seg_nonneg φ)))) _))
      exact (X.map_Γ ..).trans_le (X.Γ_mono fun G => add_le_add le_rfl (le_max_left ..))
    obtain ⟨s, m, e, u⟩ := exists_isUnit X (g := fun _ : Unit => ![X.unit φ, -1]) (p := ![1, 0]) (D := fun _ => k • C) (ξ := ![ξ, X.unit φ • ξ])
      (by simp [X.commute_unit]) (by simp) (Fin.forall_fin_two.2 ⟨a, b⟩) (by simp) (by contrapose ne; simp_all)
    exact ⟨k, s 0, by simpa using u, m 0, Set.mem_of_eq_of_mem (by simpa [add_neg_eq_zero] using e ()) (m 1)⟩
  have all (s : Finset E) : ∃ (k : ℕ) (σ : X.Lim), IsUnit σ ∧ ∀ {D}, IsPolytope D → (X.Γ (D + ∑ φ ∈ s, seg φ)).map (X.act σ) ≤ X.Γ (D + k • C) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, 1, isUnit_one, by rintro _ _ _ ⟨_, m, rfl⟩; simpa using m⟩
    | cons φ s _ ih =>
      obtain ⟨⟨k, σ, u, h⟩, l, τ, v, a, b⟩ := And.intro ih (step φ)
      refine ⟨k + l, τ * σ, v.mul u, fun {D} p => Submodule.map_le_iff_le_comap.2 fun ξ m => ?_⟩
      replace m := h (p.add (Toric.isPolytope_seg φ)) ⟨ξ, by rwa [sum_cons, ← add_assoc] at m, rfl⟩
      have := X.unit_mem (φ := -φ) (fun _ => le_rfl) _ _ ((exact_seg X (p.add (c.nsmul (k + l))) φ).1.le
        ⟨X.Γ_mono (fun G => by simp; linarith) (X.mul_mem (X.unit_mem (φ := φ) fun _ => le_rfl) a _ _ m), X.Γ_mono (fun G => by simp; linarith) (b _ _ m)⟩)
      simpa [smul_smul, ← mul_assoc, ← AddChar.map_add_eq_mul, Pi.add_def] using this
  obtain ⟨s, ne, rfl⟩ := p
  refine (all s).imp fun k => .imp fun σ => .imp_right fun h => le_trans (Submodule.map_mono (X.Γ_mono fun G => sup'_le _ _ fun φ m =>
    (le_max_left ..).trans (single_le_sum (fun φ _ => Toric.seg_nonneg φ) m G))) (by simpa only [zero_add] using h .zero)

def spread (f : E' → E) (s : Finset E') (U : Submodule (Values K)ᵐᵒᵖ X.Amb) := s.sup fun φ => U.map (X.act (X.unit (f φ)))

omit [AddCommGroup E'] [Module ℚ E'] in
theorem Rk_spread (f : E' → E) (s U V) : Rk (spread X f s U) (spread X f s V) ≤ #s * Rk U V := (Rk.finsetSup_le ..).trans <|
  (sum_le_sum (g := fun _ => Rk U V) fun _ m => (Rk.anti_right (le_sup (f := fun φ => V.map (X.act (X.unit (f φ)))) m)).trans (Rk.map_le ..)).trans (by simp)

omit [AddCommGroup E'] [Module ℚ E'] in
theorem Rk_spread_bot (f : E' → E) (s U) : Rk (spread X f s U) ⊥ ≤ #s * Rk U ⊥ := by simpa [spread] using Rk_spread X f s U ⊥

theorem comap_unit (φ) (U : Submodule (Values K)ᵐᵒᵖ X.Amb) : U.comap (X.act (X.unit φ)) = U.map (X.act (X.unit (-φ))) :=
  le_antisymm (fun _ m => ⟨_, m, by simp [smul_smul, ← AddChar.map_add_eq_mul]⟩) (by rintro _ ⟨_, m, rfl⟩; simpa [smul_smul, ← AddChar.map_add_eq_mul])

end

variable [OpField F] [Consts K F] [HasPoints K F] {A : Chart K F E d} {B : Chart K F E' d'} {f : E →+ E'} {C D : Val E → ℝ}
  {U : Submodule (Values K)ᵐᵒᵖ A.variety.Amb} {V : Submodule (Values K)ᵐᵒᵖ B.variety.Amb}

variable (A B f C) in
abbrev Paired := IsPair (UltraPower F late) A.variety.Γ fun D => B.variety.Γ fun G => (D + C) (G.comp f)

theorem paired_Γ (D) : Paired A B f C (A.variety.Γ D) (B.variety.Γ fun G => (D + C) (G.comp f)) :=
  ⟨⟨Unit, Empty, fun _ => D, Empty.elim, 1⟩, by and_intros <;> ext <;> simp [SectionFormula.mem_eval, (Equiv.funUnique Unit _).exists_congr_left]⟩

variable (h : A.Maps B id f) (same : ∀ {Q}, IsPolytope Q → (B.variety.vol fun G => Q (G.comp f)) = A.variety.vol Q)
include h

theorem exists_sample (k : Paired A B f C U V) (l : U ≤ A.variety.Γ D) :
    ∃ b q : UltraPower F late, ‖q‖ = 1 - ‖b‖ ∧ U ≤ (A.variety.act q).ker ∧ (B.variety.Γ fun G => C (G.comp f)).map (B.variety.act b) ≤ V := by
  obtain ⟨S, rfl, rfl⟩ := k
  obtain ⟨b, q, m, e, r, z⟩ := Tests.Sec.exists_greatest (X := A.variety) (ι := Option S.ι) (β := Option S.β)
    (·.elim (·.elim (-1) S.p) fun k => (·.elim 0 (S.g k))) (·.elim D S.D) none
  refine ⟨_, q, r, fun v i => ?_, Submodule.map_le_iff_le_comap.2 fun v i => (S.mem_eval _).2 ⟨fun j => b j • v, ⟨fun j => h.mem (m j) _ _ i, fun k => ?_⟩, ?_⟩⟩
  · obtain ⟨ξ, ⟨x, y⟩, w⟩ := (S.mem_eval _).1 i
    exact z (·.elim v ξ) (Option.rec (l i) x) (by simp [Option.forall, y, w])
  · simpa [sum_smul, mul_smul] using congrArg (· • v) (e k)
  · simpa [add_smul, sum_smul, mul_smul, neg_add_eq_sub, sub_smul, sub_eq_zero] using congrArg (· • v) (e none)

include same

theorem dim_le_of_cube (e : Fin d → E) (k : ℕ) (pair : Paired A B f (cube e) U V) (le : U ≤ A.variety.Γ ((k + 1 : ℝ) • cube e)) (fin : Rk V ⊥ ≠ ∞) : dim U ≤ dim V := by
  classical
  generalize hQ : (k + 1 : ℝ) • cube e = Q at le
  have q : IsPolytope Q := hQ ▸ mod_cast (isPolytope_cube e).natCast_smul (k + 1)
  let S := {r | ∃ U V, Paired A B f (cube e) U V ∧ U ≤ A.variety.Γ Q ∧ Rk V ⊥ ≠ ∞ ∧ dim U - dim V = r}
  obtain ⟨M, lub⟩ := Real.exists_isLUB (s := S) ⟨_, U, V, pair, le, fin, rfl⟩ ⟨A.variety.vol Q, fun _ ⟨_, _, _, l, _, e⟩ =>
    e ▸ (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal (vol_nonneg ..) (Rk_le_vol _ l _))⟩
  suffices M ≤ 0 from sub_nonpos.1 ((lub.1 ⟨U, V, pair, le, fin, rfl⟩).trans this)
  suffices ∀ n : ℕ, (n + 1) ^ d * M ≤ ((n + 1 + 1) ^ d - (n + 1) ^ d) * A.variety.vol Q by
    refine ge_of_tendsto' ((((tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1).pow d).sub_const 1).mul_const (A.variety.vol Q)) (b := M) (fun n => ?_) |>.trans (by simp)
    refine le_of_mul_le_mul_left ((this n).trans_eq ?_) (by positivity)
    rw [← mul_assoc, mul_sub_one, ← mul_pow, mul_one_add, mul_one_div_cancel (by positivity)]
  intro n
  obtain ⟨s, card, small, coarse⟩ := exists_cover A.variety (.id E) ((k + 1) • e) n univ
  obtain ⟨t, -, small', fine⟩ := exists_cover B.variety f e (n * k + n + k) univ
  have value (G) : Q G = (k + 1) * ∑ j, seg (e j) G := by simp [← hQ, cube]
  have wide (G) : ∑ j, seg (((k + 1) • e) j) G = Q G := by simp [Toric.seg_nsmul, value, mul_sum]
  simp only [AddMonoidHom.id_apply, wide, card_fin] at small coarse card
  replace card : (#s : ℝ) ≤ (n + 1) ^ d := mod_cast card
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ε, pos, tiny⟩ := exists_pos_mul_lt pos ((n + 1) ^ d + #t)
  obtain ⟨_, ⟨U, V, pair, le, fin, rfl⟩, near, -⟩ := lub.exists_between_sub_self pos
  have fin' := Rk_ne_top A.variety le ⊥
  have unit (φ) : B.variety.unit (f φ) = A.variety.unit φ := congrArg (UltraPower.diag late) (h.x φ).symm
  have pairs (s) : Paired A B f (cube e) (spread A.variety id s U) (spread B.variety f s V) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⟨Empty, Empty, Empty.elim, Empty.elim, Empty.elim⟩, by simp [SectionFormula.eval, row, spread]⟩
    | cons φ s _ ih => simp only [spread, sup_cons, unit] at ih ⊢; exact (pair.map _).sup ih
  have grow (t : Finset E) : dim (spread A.variety id s U) - dim (spread B.variety f s V) ≤
      dim (spread A.variety id (t ∪ s) U) - dim (spread B.variety f (t ∪ s) V) + #t * ε := by
    induction t using Finset.induction with
    | empty => simp
    | insert φ t out ih =>
      have x := dim_sup (injective_act A.variety (A.variety.unit.val_isUnit φ)) fin' (ne_top_of_le_ne_top (by finiteness) (Rk_spread_bot A.variety id (t ∪ s) U))
      have y := dim_sup (injective_act B.variety (B.variety.unit.val_isUnit (f φ))) fin (ne_top_of_le_ne_top (by finiteness) (Rk_spread_bot B.variety f (t ∪ s) V))
      have z := lub.1 ⟨U ⊓ (spread A.variety id (t ∪ s) U).comap (A.variety.act (A.variety.unit φ)), V ⊓ (spread B.variety f (t ∪ s) V).comap
        (B.variety.act (B.variety.unit (f φ))), by rw [comap_unit A.variety, comap_unit B.variety, ← map_neg, unit]; exact pair.inf ((pairs _).map _),
        inf_le_left.trans le, ne_top_of_le_ne_top fin (Rk.mono_left inf_le_left), rfl⟩
      simp only [spread, insert_union, sup_insert, card_insert_of_notMem out, Nat.cast_succ, id] at x y z ih ⊢
      linarith
  have first : (n + 1) ^ d * dim U ≤ dim (spread A.variety id s U) := by
    have top : A.variety.Γ (((n + 1 : ℕ) : ℝ) • Q) ≤ spread A.variety id s (A.variety.Γ Q) := (A.variety.Γ_mono fun _ => by simp).trans <| coarse .zero fun φ m =>
      le_sup_of_le m ((A.variety.Γ_mono fun _ => by simp).trans (A.variety.map_Γ φ Q).ge)
    have a := Rk_ne_top A.variety (le_refl (A.variety.Γ Q)) U
    have b := ne_top_of_le_ne_top (by finiteness) (Rk_spread_bot A.variety id s U)
    have x := ENNReal.toReal_le_add ((Rk.triangle _ (spread A.variety id s U) ⊥).trans (add_le_add ((Rk.mono_left top).trans (Rk_spread ..)) le_rfl)) (by finiteness) b
    have y := congrArg ENNReal.toReal (Rk.add_of_le le bot_le)
    rw [Rk_Γ A.variety, ENNReal.toReal_ofReal (vol_nonneg ..)] at x y
    rw [ENNReal.toReal_add a fin'] at y
    grw [vol_nat_smul _ q, ← y, ENNReal.toReal_mul, ENNReal.toReal_natCast, card, Nat.cast_succ] at x
    unfold dim; linarith
  have second : dim (spread B.variety f s V) ≤ (n + 1) ^ d * dim V := (ENNReal.toReal_mono (by finiteness) (Rk_spread_bot ..)).trans <| by
    grw [ENNReal.toReal_mul, ENNReal.toReal_natCast, card]; rfl
  obtain ⟨b, c, rank, ker, sub⟩ := exists_sample h pair le
  have third : dim (spread A.variety id (t ∪ s) U) ≤ A.variety.vol (((n + 1 + 1 : ℕ) : ℝ) • Q) * ‖b‖ := by
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (vol_nonneg ..) (norm_nonneg _)) (sub_sub_cancel 1 ‖b‖ ▸ rank ▸ (Rk.mono_left ?_).trans (Rk_ker_le A.variety c _))
    refine Finset.sup_le fun φ m => le_inf ((Submodule.map_mono le).trans ((A.variety.map_Γ ..).trans_le (A.variety.Γ_mono fun G => ?_))) ?_
    · have z : 0 ≤ ∑ j, seg (e j) G := sum_nonneg fun _ _ => le_max_right ..
      have := (mem_union.1 m).imp (small' φ · G) (small φ · G)
      simp only [Pi.smul_apply, smul_eq_mul, value, id] at this ⊢
      push_cast at this ⊢
      cases this <;> nlinarith [mul_nonneg k.cast_nonneg z]
    rintro _ ⟨v, m, rfl⟩
    change c • A.variety.unit φ • v = 0
    rw [smul_smul, ← A.variety.commute_unit, mul_smul, show c • v = 0 from ker m, smul_zero]
  have fourth : A.variety.vol (((n + 1 : ℕ) : ℝ) • Q) * ‖b‖ ≤ dim (spread B.variety f (t ∪ s) V) := by
    have top : (B.variety.Γ fun G => (((n + 1 : ℕ) : ℝ) • Q) (G.comp f)).map (B.variety.act b) ≤ spread B.variety f (t ∪ s) V := by
      refine Submodule.map_le_iff_le_comap.2 ((B.variety.Γ_mono fun G => le_of_eq ?_).trans (fine .zero fun φ m => ?_))
      · simp [value, seg]; ring
      refine ((B.variety.Γ_mono fun _ => by simp [cube, seg]).trans (B.variety.map_Γ (f φ) fun G => cube e (G.comp f)).ge).trans ?_
      rintro _ ⟨v, i, rfl⟩
      exact le_sup (f := fun φ => V.map (B.variety.act (B.variety.unit (f φ)))) (mem_union_left s m) ⟨_, sub ⟨v, i, rfl⟩,
        (smul_smul ..).trans ((congrArg (· • v) (B.variety.commute_unit ..)).trans (mul_smul ..))⟩
    have := ENNReal.toReal_le_add ((Rk.map_add_ker ..).ge.trans (add_le_add (Rk.mono_left top) (Rk_ker_le B.variety b _)))
      (ne_top_of_le_ne_top (by finiteness) (Rk_spread_bot ..)) ENNReal.ofReal_ne_top
    rw [Rk_Γ B.variety, ENNReal.toReal_ofReal (vol_nonneg ..), ENNReal.toReal_ofReal (mul_nonneg (vol_nonneg ..) (rank ▸ norm_nonneg c)), same (q.natCast_smul _)] at this
    unfold dim; linarith
  rw [vol_nat_smul _ q] at third fourth
  push_cast at third fourth
  have gap : 0 ≤ (((n : ℝ) + 1 + 1) ^ d - (n + 1) ^ d) * A.variety.vol Q := mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by positivity) (by simp) _)) (vol_nonneg ..)
  linarith [grow t, mul_le_of_le_one_right gap (rank_le_one b), mul_le_mul_of_nonneg_left near.le (show (0 : ℝ) ≤ (n + 1) ^ d by positivity)]

theorem Rk_le_of_paired {e : Fin d → E} (big : 0 < A.variety.vol (cube e)) (pair : Paired A B f (cube e) U V) (p : IsPolytope D) (le : U ≤ A.variety.Γ D) :
    Rk U ⊥ ≤ Rk V ⊥ := by
  obtain top | fin := eq_or_ne (Rk V ⊥) ∞
  · simp [top]
  obtain ⟨k, σ, u, into⟩ := exists_into A.variety (isPolytope_cube e) big p
  have a := gauge_map_eq Rk (injective_act A.variety u) U
  have b := gauge_map_eq Rk (injective_act B.variety u) V
  rw [← ENNReal.toReal_le_toReal (Rk_ne_top A.variety le _) fin, ← a, ← b]
  exact dim_le_of_cube h same e k (pair.map σ) (((Submodule.map_mono le).trans into).trans (A.variety.Γ_mono fun G => by simpa [add_mul] using cube_nonneg e G)) (b.trans_ne fin)

variable [Fintype ι] [Finite β] {D : ι → Val E → ℝ} (poly : ∀ j, IsPolytope (D j))
include poly

theorem Rk_sols_le [Fintype γ] (g : β → ι → UltraPower F late) {p : γ → ι → UltraPower F late} (c : IsPolytope C) (m : ∀ k j, p k j ∈ A.variety.𝒜 C) :
    Rk (sols A.variety.Γ D g) (⨅ k, (row (p k)).ker) ≤ Rk (sols (fun D => B.variety.Γ fun G => D (G.comp f)) D g) (⨅ k, (row (p k)).ker) := by
  refine ENNReal.le_of_forall_pos_le_add fun δ pos _ => ?_
  obtain ⟨ε, pos, tiny⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 pos) (Fintype.card ι)
  obtain ⟨e, big, near⟩ : ∃ e : Fin d → E, 0 < A.variety.vol (cube e) ∧ ∀ j, A.variety.vol (D j + cube e) < A.variety.vol (D j) + ε := by
    obtain ⟨e, big⟩ := exists_cube A.variety
    obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_vol_lt A.variety (poly j) (isPolytope_cube e) (lt_add_of_pos_right _ pos))).exists
    have : cube ((n : ℚ)⁻¹ • e) = (((n : ℚ)⁻¹ : ℚ) : ℝ) • cube e := by simp [cube, Toric.seg_smul, smul_sum]
    exact ⟨(n : ℚ)⁻¹ • e, by rw [this, Sheaf.Ring.vol_smul _ (isPolytope_cube e) (by positivity)]; positivity, by simpa [this] using l⟩
  let Γ (D : Val E → ℝ) := B.variety.Γ fun G => (D + cube e) (G.comp f)
  have key (s : Finset γ) : Rk (sols A.variety.Γ D g) (s.inf fun k => (row (p k)).ker) ≤ Rk (sols Γ D g) (s.inf fun k => (row (p k)).ker) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ ih =>
      simp only [inf_cons, inf_comm (LinearMap.ker _), Rk.inf_right, ← Rk.map_bot]
      refine add_le_add ih (Rk_le_of_paired h same big ⟨⟨ι, β ⊕ s, D, Sum.elim g (p ·), p k⟩, by and_intros <;> refine congrArg (Submodule.map (row (p k))) ?_ <;> ext <;> simp [and_assoc, Γ]⟩
        (c.add (.sum (s := univ) fun j _ => (poly j).sup .zero)) ?_)
      rintro _ ⟨ξ, i, rfl⟩
      rw [row_apply]
      exact sum_mem fun j _ => m k j _ _ (A.variety.Γ_mono (le_sup_left.trans (single_le_sum (f := (D · ⊔ 0)) (fun _ _ => le_sup_right) (mem_univ j))) ((mem_sols.1 i.1).1 j))
  replace key := key univ
  simp only [inf_univ_eq_iInf] at key
  refine key.trans ((Rk.triangle ..).trans ((add_comm ..).trans_le (add_le_add le_rfl ((Rk.inf_inf ..).trans ?_))))
  rw [Rk.self, add_zero, Rk.pi, ← ENNReal.ofReal_coe_nnreal]
  refine (sum_le_sum (g := fun _ => .ofReal ε) fun j _ => ?_).trans (by grw [← tiny]; simp)
  have := Rk.add_of_le (X := Γ (D j)) (Y := B.variety.Γ fun G => D j (G.comp f)) (B.variety.Γ_mono fun _ => le_add_of_nonneg_right (cube_nonneg e _)) bot_le
  rw [Rk_Γ B.variety, Rk_Γ B.variety, same (poly j), same ((poly j).add (isPolytope_cube e))] at this
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (this.trans_le (by grw [near, add_comm, ENNReal.ofReal_add_le]))

theorem rank_eq {g : β → ι → UltraPower F late} (c : IsPolytope C) (m : ∀ k j, g k j ∈ A.variety.𝒜 C) :
    Rk (.pi .univ fun j => A.variety.Γ (D j)) (⨅ k, (row (g k)).ker) = Rk (.pi .univ fun j => B.variety.Γ fun G => D j (G.comp f)) (⨅ k, (row (g k)).ker) := by
  classical
  have := Fintype.ofFinite β
  refine le_antisymm (by simpa [sols, Function.comp_def] using Rk_sols_le h same poly Empty.elim c m) ?_
  have zero {M : Type} [AddCommGroup M] [Module (Values K)ᵐᵒᵖ M] [Module (UltraPower F late) M] [SMulCommClass (UltraPower F late) (Values K)ᵐᵒᵖ M] :
      ⨅ k : ι, (row (Λ := (Values K)ᵐᵒᵖ) (M := M) fun j => if j = k then (1 : UltraPower F late) else 0).ker = ⊥ := by ext; simp [funext_iff]
  have ker := Rk_sols_le h same poly g (p := fun k j => if j = k then 1 else 0) .zero fun _ _ => by split; exacts [fun _ _ => by simp, zero_mem _]
  rw [zero, zero, sols, sols, inf_comm, inf_comm (Submodule.pi ..)] at ker
  have a := gauge_split Rk (.pi .univ fun j => A.variety.Γ (D j)) (⨅ k, (row (g k)).ker)
  have b := gauge_split Rk (.pi .univ fun j => B.variety.Γ fun G => D j (G.comp f)) (⨅ k, (row (g k)).ker)
  nth_rw 1 [← Submodule.pi_univ_bot, Rk.pi] at a b
  simp only [Rk_Γ A.variety, Rk_Γ B.variety, same (poly _)] at a b
  exact ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 (a.symm.trans_ne (by simp))).2 ((add_le_add le_rfl ker).trans (b.ge.trans a.le))

end Lengths

open Grand FormsAsCovers.Sheaf.Ring in
theorem Model.Over.rank_eq {P ι β : Type} [Limit.Divisors P] {d m n : ℕ} {X : Model P d} (Y : X.Over) {f : X.E m →+ X.E n} (h : (X.chart m).Maps (X.chart n) id f)
    (val : ∀ p, (X.val n p).comp f = X.val m p) [Fintype ι] [Finite β] {D : ι → _} (poly : ∀ j, IsPolytope (D j)) {g : β → ι → _} {C} (c : IsPolytope C)
    (mem : ∀ k j, g k j ∈ (Y.variety m).𝒜 C) : QuaternionForms.Rk (.pi .univ fun j => (Y.variety m).Γ (D j)) (⨅ k, (row (g k)).ker) =
      QuaternionForms.Rk (.pi .univ fun j => (Y.variety n).Γ fun G => D j (G.comp f)) (⨅ k, (row (g k)).ker) := by
  refine Lengths.rank_eq (A := (X.chart m).map Y.change) (Chart.Maps.map (c := .id ..) h Y.change) (fun q => ?_) poly c mem
  rw [Chart.vol_map, Chart.vol_map]
  exact (X.vol_eq (q.comp f)).trans ((congrArg X.vol (funext fun p => congrArg _ (val p))).trans (X.vol_eq q).symm)

end FormsAsCovers.Summit
