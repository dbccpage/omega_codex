import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Main

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Lifting Finset Filter CategoryTheory Limits RamanujanBound Degrees Nets
variable {n : ℕ} {C : LenCat ℚ} {A : Nets (Fin 2) n} {e : ℝ}

universe u
variable (n) in
theorem exists_defect (W : ℕ) : ∃ U : ℕ, ∀ {A : Nets (Fin 2) n} {C : Type u} [Category.{0} C] [Abelian C] [SemiLength C] {M N : A.Mod C} (u : M ⟶ N),
    A.defect W N ≤ U * (A.defect U M + ∑ a ∈ window (Fin 2) U, isoError (u.app a)) ∧ A.defect W M ≤ U * (A.defect U N + ∑ a ∈ window (Fin 2) U, isoError (u.app a)) := by
  refine ⟨W + n + #(window (Fin 2) W) * (2 * 2 ^ n), fun {A C _ _ _ M N} u => ?_⟩
  generalize hU : W + n + _ = U
  suffices ∀ P Q : A.Mod C, (∀ (a : Fin 2 → ℕ) (k : Fin 2), |P.homology (fun j => a + Pi.single k j) (A.x k) - Q.homology (fun j => a + Pi.single k j) (A.x k)| ≤
      ∑ I : Finset (Fin n), isoError (u.app (a + Pi.single k #I))) → A.defect W Q ≤ U * (A.defect U P + ∑ a ∈ window (Fin 2) U, isoError (u.app a)) by
    have h (a k) := Degrees.Mod.abs_homology_sub_le (A.isChain a k) u
    exact ⟨this M N h, this N M fun a k => by rw [abs_sub_comm]; exact h a k⟩
  intro P Q near
  have z := A.defect_nonneg U P
  have p := sum_nonneg (s := window _ U) fun a _ => (by simp : 0 ≤ isoError (u.app a))
  refine (sum_le_card_nsmul _ _ _ fun a m => sum_le_card_nsmul _ _ (2 ^ n * (A.defect U P + ∑ a ∈ window _ U, isoError (u.app a))) fun k _ => ?_).trans ?_
  · have h := (neg_le_abs _).trans ((near a k).trans (sum_le_card_nsmul _ _ _ fun I _ =>
      single_le_sum (f := fun a => isoError (u.app a)) (s := window _ U) (by simp) (mem_window.2 fun j => by
        have := mem_window.1 m j; have := I.card_le_univ; simp [Pi.single_apply] at this ⊢; split <;> omega)))
    have := A.homology_le_defect P (W := U) (mem_window.2 fun j => (mem_window.1 m j).trans (by omega)) k
    simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    nlinarith [one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two]
  · simp only [nsmul_eq_mul, ← mul_assoc]; gcongr; norm_cast; simp [← hU, mul_assoc]

open GaussianFoundations in
theorem exists_cokernel [CauchyComplete C] {ι : Type} {X : C} {Z : ι → C} (f : ∀ i, Z i ⟶ X) : ∃ (U : C) (u : U ⟶ X), (∀ {T} (g : X ⟶ T), u ≫ g = 0 ↔ ∀ i, f i ≫ g = 0) ∧
    ∀ e, (∀ s : Finset ι, rank (biproduct.desc fun i : s => f i) ≤ e) → rank u ≤ e := by
  classical
  let F (s : Finset ι) := s.sup fun i => imageSubobject (f i)
  have m : Monotone F := fun _ _ => sup_mono
  have t := (tendsto_atTop_ciSup (rk_strictMono.monotone.comp m) ⟨rk (⊤ : Subobject X), Set.forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  obtain ⟨U, t⟩ := cauchySeq_tendsto_of_complete (u := F) <| Metric.cauchySeq_iff'.2 fun ε p =>
    (Metric.cauchySeq_iff'.1 t ε p).imp fun s h r l => by rw [dist_comm, dist_of_le (m l)]; exact (le_abs_self _).trans_lt (h r l)
  refine ⟨_, U.arrow, fun g => ⟨fun e i => ?_, fun h => ?_⟩, fun e h => ?_⟩
  · have l : imageSubobject (f i) ≤ U := ge_of_tendsto t ((eventually_ge_atTop {i}).mono fun s l => by simpa [F] using m l)
    rw [← imageSubobject_arrow_comp_assoc, ← Subobject.ofLE_arrow_assoc l, e]; simp
  · have l : U ≤ kernelSubobject g := le_of_tendsto' t fun s => Finset.sup_le fun i _ => imageSubobject_le _ _ (factorThruKernelSubobject_comp_arrow _ _ (h i))
    rw [← Subobject.ofLE_arrow_assoc l, kernelSubobject_arrow_comp, comp_zero]
  rw [rank_of_mono]
  refine le_of_tendsto' (f := fun s => rk (F s)) ((continuous_rk.tendsto U).comp t) fun s => le_trans (rk_mono (Finset.sup_le fun i m =>
    show _ ≤ imageSubobject (biproduct.desc fun i : s => f i) by simpa using imageSubobject_comp_le (biproduct.ι (fun i : s => Z i) ⟨i, m⟩) (biproduct.desc fun i : s => f i)))
    (le_trans (by
      rw [← imageSubobject_arrow_comp (biproduct.desc _), rank_epi_comp, rank_of_mono, imageSubobject_arrow_comp]; rfl) (h s))

def HasShortJointImage (N : A.Mod C) (I : (Fin 2 → ℕ) → Submodule ℚ A.B) (w a : Fin 2 → ℕ) (e : ℝ) : Prop := ∀ {J : Type} [Fintype J] (b : J → _) (s : J → A.B),
  (∀ j, ∃ d ≥ w, b j + d = a ∧ s j ∈ I d) → rank (biproduct.desc fun j => N.act (b j) a (s j)) ≤ e

theorem HasShortJointImage.down {N : A.Mod C} {P : A.Parts} {p w a W} (k) (h : HasShortJointImage N (P.ideal p) (w + Pi.single k 1) (a + Pi.single k 1) e) (m : a ∈ window _ W) :
    HasShortJointImage N (P.ideal p) w a (n * e + A.defect W N) := fun b s mem => by
  have := fun X => N.rank_le_sum (X := X) (A.isChain a k)
  rw [Pi.single_zero, add_zero] at this
  refine (this _ _).trans (add_le_add ((sum_le_card_nsmul _ _ e fun i _ => ?_).trans (by simp)) (A.homology_le_defect N m k))
  choose d l z mem using mem
  refine le_trans (le_of_eq (congrArg _ ?_)) (h b (A.x k i * s ·) fun j => ⟨_, by grw [add_comm, l j], by rw [← z j]; abel, (P.isIdeal p).mul_left (A.x_mem k i) (mem j)⟩)
  ext j; simp [N.act_mul (Forms.mem_hom (A.x_mem k i) rfl) (Forms.mem_hom ((P.isIdeal p).le _ (mem j)) (z j))]

theorem exists_transfer (n W U T : ℕ) {ν : Sides Unit (Fin 2)} (h : ∀ p, ν p ∈ Nets.within (Fin 2) U) : ∃ V : ℕ, ∀ {A : Nets (Fin 2) n} {S : Unit → A.Parts}
    (F : Functional S ν W) {C : LenCat ℚ} {M N : A.Mod C} (u : M ⟶ N) {e}, Tors S M → Tors S N → A.defect V M ≤ e ∨ A.defect V N ≤ e → (∀ a ∈ window _ V, isoError (u.app a) ≤ e) →
      (A.defect T M ≤ V * e ∧ A.defect T N ≤ V * e) ∧ ∀ p, |F M.ranks - ν p (fun a => len (M.obj a)) - (F N.ranks - ν p fun a => len (N.obj a))| ≤ V * e := by
  obtain ⟨V, near⟩ := Functional.nearIso.{0} Unit (Fin 2) n W
  obtain ⟨R, reg⟩ := exists_defect.{0} n (V + T)
  obtain ⟨B, bound⟩ := (eventually_all.2 fun p => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (∑ a ∈ window _ U, |ν p (Pi.single a 1)|)).exists
  obtain ⟨X, one, hX⟩ := exists_ge_ge 1 (R * (1 + #(window (Fin 2) R)))
  obtain ⟨Y, wide, big⟩ := exists_ge_ge (V + T + R + U + X) (V * (X + #(window (Fin 2) V)) + B)
  refine ⟨Y, fun {A S} F C M N u e t t' small err => ?_⟩
  replace err {a W} (m : a ∈ window _ W) (l : W ≤ Y := by omega) := err a (mem_window.2 fun k => (mem_window.1 m k).trans l)
  have pe : 0 ≤ e := small.elim (defect_nonneg ..).trans (defect_nonneg ..).trans
  have H {P Q : A.Mod C} (l : A.defect Y P ≤ e) (c : A.defect (V + T) Q ≤ R * (A.defect R P + ∑ a ∈ window _ R, isoError (u.app a))) :
      A.defect (V + T) P ≤ X * e ∧ A.defect (V + T) Q ≤ X * e := ⟨(A.defect_mono P (by omega)).trans (l.trans (le_mul_of_one_le_left pe (mod_cast one))), by
    grw [c, show A.defect R P ≤ e from (A.defect_mono P (by omega)).trans l, sum_le_card_nsmul _ _ e fun a m => err m, ← hX]; simp [mul_assoc, add_mul]⟩
  have c := small.elim (H · (reg u).1) fun l => (H l (reg u).2).symm
  have up {P : A.Mod C} (l : A.defect (V + T) P ≤ X * e) : A.defect T P ≤ Y * e := (A.defect_mono P le_add_self).trans (l.trans (by gcongr; omega))
  refine ⟨c.imp up up, fun p => ?_⟩
  have d : |ν p (fun a => len (M.obj a)) - ν p fun a => len (N.obj a)| ≤ B * e := by
    grw [← map_sub, ← sum_within (h _), abs_sum_le_sum_abs, ← bound p, sum_mul]
    exact sum_le_sum fun a m => by
      rw [abs_mul]; gcongr; have := err m; rw [isoError_eq] at this; rw [Pi.sub_apply, abs_le]; constructor <;> linarith [rank_le_src (u.app a), rank_le_tgt (u.app a)]
  grw [sub_sub_sub_comm, abs_sub, d, near F u t t', show A.defect V N ≤ _ from (A.defect_mono N le_self_add).trans c.2, sum_le_card_nsmul _ _ e fun a m => err m, ← big]
  simp [mul_assoc, add_mul]

theorem exists_bound_of_hasShortJointImage (n W U : ℕ) {ν : Sides Unit (Fin 2)} (h : ∀ p, ν p ∈ Nets.within (Fin 2) U) : ∃ V : ℕ, ∀ {A : Nets (Fin 2) n} {P : A.Parts}
    (F : Functional (fun _ => P) ν W) {C : LenCat ℚ} {N : A.Mod C} (p e), N.Torsion P.ϖ → (∀ a ∈ window _ V, HasShortJointImage N (P.ideal p) 1 a e) →
      |F N.ranks - ν (fun _ => p) fun a => len (N.obj a)| ≤ V * (A.defect V N + e) := by
  obtain ⟨R, near⟩ := exists_transfer n W U W h
  obtain ⟨T, wide, big⟩ := exists_ge_ge (R + 2) ((R + W * R) * (n * n + n + 1))
  refine ⟨T, fun {A P} F C N p e tor slim => ?_⟩
  have pe : 0 ≤ e := (rank_nonneg _).trans (slim 0 (mem_window.2 (by simp)) (J := Empty) nofun nofun nofun)
  have pd := A.defect_nonneg T N
  obtain ⟨E, hE⟩ : ∃ E, E = n * (n * e + A.defect T N) + A.defect T N := ⟨_, rfl⟩
  have le : A.defect R N ≤ E := (A.defect_mono N (show R ≤ T by omega)).trans (hE ▸ le_add_of_nonneg_left (by positivity))
  replace slim {a : Fin 2 → ℕ} (m : ∀ k, a k + 2 ≤ T) : HasShortJointImage N (P.ideal p) 0 a E := by
    have w (d : Fin 2 → ℕ) (l : ∀ k, d k ≤ 2) : a + d ∈ window _ T := mem_window.2 fun k => by grw [Pi.add_apply, l, m]
    have h : HasShortJointImage N (P.ideal p) (0 + Pi.single 0 1 + Pi.single 1 1) (a + Pi.single 0 1 + Pi.single 1 1) e := by
      rw [add_assoc, add_assoc, show (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℕ) = 1 by decide, zero_add]; exact slim _ (w 1 (by simp))
    have k : HasShortJointImage N (P.ideal p) (0 + Pi.single 0 1) (a + Pi.single 0 1) (n * e + A.defect T N) := HasShortJointImage.down 1 h (w _ (by decide))
    rw [hE]; intro J _; exact HasShortJointImage.down (J := J) 0 k (add_zero a ▸ w 0 (by simp))
  obtain ⟨D, _, ⟨G⟩⟩ := Toric.exists_complete C
  let M := N.map G.toFunctor
  choose Z u zero small using fun a => exists_cokernel fun x : {x : _ × A.B // ∃ d ≥ 0, x.1 + d = a ∧ x.2 ∈ P.ideal p d} => M.act x.1.1 a x.1.2
  have kill {a b d s} (e : b + d = a) (m : s ∈ P.ideal p d) : M.act b a s ≫ cokernel.π (u a) = 0 := (zero a _).1 (cokernel.condition _) ⟨(b, s), d, zero_le, e, m⟩
  have st (a b s) (m : s ∈ A.hom a b) : u a ≫ M.act a b s ≫ cokernel.π (u b) = 0 := (zero a _).2 fun ⟨⟨c, t⟩, d, _, e, i⟩ => by
    rw [← Category.assoc, ← M.act_mul m (Forms.mem_hom ((P.isIdeal p).le _ i) e)]
    obtain rfl | ⟨d', rfl, x⟩ := Forms.hom_cases m; exacts [by simp, kill (d := d' + d) (by rw [← e]; abel) ((P.isIdeal p).mul_left x i)]
  have err {a W} (m : a ∈ window _ W) (l : W + 2 ≤ T := by omega) : isoError ((M.toQuot u st).app a) ≤ E := by
    have := small a E fun s => le_trans (by
      rw [← one_mul (rank (biproduct.desc fun i : s => N.act _ _ _)), ← rank_map G.toFunctor, ← biproduct.mapBiproduct_inv_map_desc]
      exact rank_comp_le_right ..) (slim (fun k => by grw [mem_window.1 m k, l]) _ _ fun i : s => i.1.2)
    simpa [isoError_eq, rank_of_epi, len_cokernel, two_mul]
  have t : Tors (fun _ : Unit => P) M := Tors.map (fun _ => tor) _
  have t' : Tors (fun _ : Unit => P) (M.quot u st) := fun i => (t i).imp fun k z a => (cancel_epi (cokernel.π _)).1 (by
    rw [comp_zero]; exact ((M.toQuot u st).comm (P.pow_hom k a)).symm.trans (by rw [z, zero_comp]))
  obtain ⟨⟨-, c⟩, a⟩ := near F (M.toQuot u st) t t' (.inl (by rwa [defect_map, one_mul])) fun a m => err m
  have b := F.valid.side (p := fun _ => p) t' fun _ a d s m => (cancel_epi (cokernel.π _)).1 (by
    rw [comp_zero]; exact ((M.toQuot u st).comm (Forms.mem_hom ((P.isIdeal p).le _ m) rfl)).symm.trans (kill rfl m))
  replace a := sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (a fun _ => p))
  grw [b, c] at a; rw [N.ranks_map, one_smul] at a
  simp only [show ∀ a, len (M.obj a) = _ from fun _ => Scales.len_obj (F := G.toFunctor) _, one_mul] at a
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 big) (by positivity)))
  rw [hE]; push_cast; rw [← sub_nonneg]; ring_nf; positivity

end SteinbergForms.Canonical.Limit
