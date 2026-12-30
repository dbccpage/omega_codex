import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.Frames Finset
open SteinbergRankThree (Bop)
open Divisor (mono std)
open scoped NNReal
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {D E : Divisor n} {e : Fin 2 → Fin n → ℝ≥0} {v w : Fin 2 → ℝ} {θ : ℝ}
  {σ : Y.Pt → Bop K}

variable (Y) in
def corner (e : Fin 2 → Fin n → ℝ≥0) (D : Divisor n) : K.Sub (Fin (Y.dim D)) := univ.sup fun p : Fin 2 × {i : Fin n // i ≠ 0} => Y.part D (.single (.coord p.1 p.2) (e p.1 p.2))

theorem height_single (j i x) : Y.gauss.height (.single (.coord j i) x) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

theorem image_corner (h : Y.Acts D E σ) : (Y.act D E σ).image (corner Y e D) ≤ corner Y e E := Lin.Map.image_le_iff.2 <| Finset.sup_le fun p m =>
  Lin.Map.image_le_iff.1 <| le_sup_of_le m <| by
    have o (D) := Acts.one (Y := Y.toFrames) (sub_le_self D (b := .single (.coord p.1 p.2) (e p.1 p.2 : ℝ)) (by simp))
    have e := (h.act_mul (o D)).symm.trans ((congrArg _ (Commute.one_right σ).eq).trans ((o E).act_mul (.of_mem h.mem h.off)))
    rw [Frames.part, ← (o D).image_frame, ← Lin.Map.image_comp, e, Lin.Map.image_comp]; exact (Lin.Map.image_mono _ le_top).trans (by simp [Frames.part])

theorem image_part' {F G} (p : 0 ≤ F) (q : 0 ≤ G) (z : D + F = E) : (Y.act D E 1).image (Y.part D G) = Y.part E (G + F) := by
  obtain rfl := eq_sub_of_add_eq z; exact image_part p q

theorem lattice_le_corner {δ : ℝ} (p : 0 < δ) (pv : 0 ≤ v) (big : ∀ j, v j + (n + 1) * δ ≤ Divisor.deg E j) {N} (h : Y.gauss.lattice E ⊓ sub (Y.part E (std n v)) ≤ N)
    (k : ∀ j, ∀ i ≠ 0, Y.gauss.lattice E ⊓ sub (Y.part E (.single (.coord j i) δ)) ≤ N) : Y.gauss.lattice E ≤ N := by
  obtain ⟨s, cell, full⟩ := exists_cells (Y := Y) (D := E) p fun j => (add_nonneg (pv j) (by positivity)).trans (big j)
  refine (Y.gauss_lattice E).trans_le ((inf_le_inf_right _ (sub.mono full)).trans ((lat_parts s).trans_le (Finset.sup_le fun f m => ?_)))
  have one (j i) := single_le_sum (f := fun i => Finsupp.single (Wall.coord j i) (f j i : ℝ)) (by simp) (mem_univ i)
  by_cases! z : ∃ j, ∃ i ≠ 0, δ ≤ f j i
  · obtain ⟨j, i, ne, l⟩ := z
    exact (inf_le_inf_left _ (sub.mono (part_anti (by simpa using p.le) ((Finsupp.single_le_single.2 l).trans ((one j i).trans
      (single_le_sum (f := fun j => ∑ i, Finsupp.single (Wall.coord j i) (f j i : ℝ)) (fun _ _ => sum_nonneg (by simp)) (mem_univ j))))))).trans (k j i ne)
  refine (inf_le_inf_left _ (sub.mono (part_anti (Divisor.std_nonneg pv) ((Divisor.std_apply ..).trans_le (sum_le_sum fun j _ =>
    (Finsupp.single_le_single.2 ?_).trans (one j 0)))))).trans h
  have a := (cell f m j).2; have b := sum_le_card_nsmul {0}ᶜ (f j · : _ → ℝ) δ fun i m => (z j i (by simpa using m)).le
  rw [Fintype.sum_eq_add_sum_compl 0] at a; grw [card_le_univ, Fintype.card_fin, nsmul_eq_mul] at b; linarith [big j]

theorem one_corner (p : 0 ≤ w) (z : D + std n w = E) : sub (Y.frame D) ⊓ (Y.act D E 1).submodulePreimage (sub (corner Y e E) ⊔ ball θ) ≤ sub (corner Y e D) ⊔ ball θ := by
  classical
  lift w to Fin 2 → ℝ≥0 using p
  have pos : 0 ≤ std n (w ·) := Divisor.std_nonneg fun _ => NNReal.coe_nonneg _
  have acts := Acts.one (Y := Y.toFrames) (z ▸ le_add_of_nonneg_right pos : D ≤ E)
  have m : mono .coord (Pi.single 0 <| w ·) = std n (w ·) := by simp [Divisor.mono, Divisor.std_apply, Pi.single_apply, apply_ite NNReal.toReal, apply_ite (Finsupp.single _)]
  have key := inf_parts (Y := Y) (D := E) (t := θ) {(Pi.single 0 <| w ·)} (univ.image fun p : Fin 2 × {i : Fin n // i ≠ 0} => Pi.single p.1 (Pi.single p.2.1 (e p.1 p.2)))
  simp only [parts, sup_singleton, image₂_singleton_left, sup_image, Function.comp_def, Divisor.mono_single, m] at key
  replace key := key.trans (sup_le_sup_right (sub.mono (Finset.sup_le fun p i => le_trans (by
    rw [image_part' pos (by simp) z, ← m, ← Divisor.mono_single .coord, ← Divisor.mono_add]
    exact part_anti (mono_nonneg _) (sum_le_sum fun j _ => sum_le_sum fun i _ => by
      by_cases a : i = 0 <;> simp [Pi.single_apply, ite_apply, a, p.2.2.symm])) ((Y.act D E 1).image_mono (le_sup i : _ ≤ corner Y e D)))) _)
  intro x h
  obtain ⟨fr, h⟩ := Lin.Sub.mem_inf.1 h
  rw [← act_sub, part_eq z, ← acts.image_frame, ← act_sub] at key
  obtain ⟨_, a, b, hb, eq⟩ := Lin.Sub.mem_sup.1 (key (Lin.Sub.mem_inf.2 ⟨(le_sup_left : (_ : K.Mod _) ≤ _ ⊔ ball θ) ((mem_act _).2 ⟨x, fr, rfl⟩), (mem_preact _).1 h⟩))
  obtain ⟨y, hy, rfl⟩ := (mem_act _).1 a
  have := preact_unit (t := θ) Y.gauss acts (Divisor.deg_le (z ▸ le_add_of_nonneg_right pos)) (by simp [← z, Divisor.std_apply, height_single])
    ⟨by simp, by simp [Frames.List.length, lenIn, len_ball_ball]⟩
  simp only [Y.gauss_lattice, lat, Hom.map_inf, twist_sub, twist_ball, add_zero] at this
  replace fr := sub_mem fr (sub.mono (Finset.sup_le fun _ _ => Y.part_le D (by simp)) hy)
  exact Lin.Sub.mem_sup.2 ⟨y, hy, x - y, (Lin.Sub.mem_inf.1 (this (Lin.Sub.mem_inf.2 ⟨fr, (mem_preact _).2 (Lin.Sub.mem_inf.2
    ⟨acts.act_le_sub _ ((mem_act _).2 ⟨_, fr, rfl⟩), by rwa [map_sub, ← eq, add_sub_cancel_left]⟩)⟩))).2, by simp⟩

variable (Y) in
def Inverts (w : Fin 2 → ℝ) (σ : Y.Pt → Bop K) : Prop := ∃ v ≥ 0, ∃ δ > (0 : ℝ≥0), ∃ t > 0, ∃ (J : Type) (_ : Fintype J) (h : _) (a : J → _),
  (Y.gauss.Integral (std n v - std n w) h ∧ Off Y.sites h) ∧ (∀ m, Off Y.sites (a m) ∧ ∃ l ≠ 0, Y.gauss.Integral (std n v - .single (.coord 1 l) δ) (a m)) ∧
    Y.gauss.Vanishes (std n v) t (σ * h + ∑ m, a m - 1)

theorem Inverts.onto (H : Inverts Y w σ) (int : Y.gauss.Integral (std n w) σ) (o : Off Y.sites σ) (e) :
    ∃ b, ∀ D E, b ≤ Divisor.deg E → D + std n w = E → Y.gauss.lattice E ≤ (Y.act D E σ).act (Y.gauss.lattice D) ⊔ sub (corner Y e E) := by
  obtain ⟨v, pv, δ, pδ, t, pt, J, _, h, a, ⟨ih, oh⟩, H, rel⟩ := H
  choose oa l ne ia using H
  obtain ⟨k, lt⟩ := exists_lt_nsmul pδ (∑ j, ∑ i, e j i)
  refine ⟨(v · + (n + k) * δ), fun D E big z => nakayama (t := t) ?_ pt (Y.gauss.bounded _)⟩
  induction k generalizing e D E with
  | zero => simp at lt
  | succ k ind =>
  have acts {D E} (z : D + std n w = E) : Y.Acts D E σ := .of_mem int.mem o (by rw [← z]; abel)
  generalize hN : _ ⊔ twist t (Y.gauss.lattice E) = N
  have part (j i) (ne : i ≠ 0) : Y.gauss.lattice E ⊓ sub (Y.part E (.single (.coord j i) δ)) ≤ N := by
    subst hN
    obtain l | l := le_total (e j i) δ
    · exact inf_le_of_right_le (le_sup_of_le_left (le_sup_of_le_right (sub.mono (le_sup_of_le (mem_univ (j, ⟨i, ne⟩)) (part_anti (by simp) (by simpa))))))
    obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single j (Pi.single i δ) ≤ e from fun a b => by by_cases a = j <;> by_cases b = i <;> simp [*])
    have p : (0 : Divisor n) ≤ .single (.coord j i) δ := by simp
    have one (D) := Y.gauss.lattice_inf_part p (sub_add_cancel D _)
    simp only [height_single, neg_zero, twist_zero] at one
    grw [one, ind e (by simpa [sum_add_distrib, Pi.single_apply, ite_apply, add_mul, add_comm δ] using lt) (D - .single (.coord j i) δ) _ (fun a => by
      have := big a; simp [Pi.single_apply] at this ⊢; split <;> linarith [δ.coe_nonneg]) (by rw [← z]; abel), act_sup, act_sup, act_twist, ← one, inf_le_left, ← act_comp,
      ← (Acts.one (sub_le_self E p)).act_mul (acts (by rw [← z]; abel)), one_mul, ← mul_one σ, (acts z).act_mul (.one (sub_le_self D p)), act_comp, ← one, inf_le_left, mul_one, act_sub]
    gcongr; refine Lin.Map.image_le_iff.2 (Finset.sup_le fun x m => Lin.Map.image_le_iff.1 (le_sup_of_le m ?_))
    rw [image_part p (by simp)]
    exact part_anti (Finsupp.single_nonneg.2 (NNReal.coe_nonneg _)) (by by_cases x.1 = j <;> by_cases x.2.1 = i <;> simp [*, add_comm])
  refine lattice_le_corner (δ := δ) pδ pv (fun j => le_trans (by dsimp only; gcongr; simp) (big j)) ?_ part
  have ma (m) : Y.Acts (E - std n v) E (a m) := ⟨Y.forms_mono (by simp) (ia m).mem, oa m⟩
  have mh : Y.gauss.Integral (D - (E - std n v)) h := by convert ih using 1; rw [← z]; abel
  have add {M : K.Mod (Fin (Y.dim (E - std n v)))} {f g : K.Map _ _} (a : f.act M ≤ N) (b : g.act M ≤ N) : (f + g).act M ≤ N := by
    simpa using (Filling.Limit.sum_act_le (by simp [a, b]) : (∑ i, ![f, g] i).act M ≤ N)
  have one := Acts.one (Y := Y.toFrames) (sub_le_self E (Divisor.std_nonneg pv))
  have sum := (((acts z).mul ⟨mh.mem, oh⟩).add (.sum (s := univ) fun m _ => ma m))
  have err := Y.gauss.act_le (D := E - std n v) (E := E) (by rwa [sub_sub_cancel]) (sum.sub one).off
  rw [Y.gauss.lattice_inf_part (Divisor.std_nonneg pv) (sub_add_cancel E _), show Y.gauss.height _ = 0 by simp [Divisor.std_apply, height_single], neg_zero, twist_zero,
    ← sub_sub_cancel (Y.act _ E (σ * h + ∑ m, a m)) (Y.act _ E 1), ← sum.act_sub one]
  refine act_le_iff.2 fun x m => (mem_preact _).2 ?_
  rw [Hom.onMap_sub]; refine sub_mem ((?_ : _ ≤ N) ((mem_act _).2 ⟨x, m, rfl⟩)) ((hN ▸ le_sup_of_le_right err : _ ≤ N) ((mem_act _).2 ⟨x, m, rfl⟩))
  rw [((acts z).mul ⟨mh.mem, oh⟩).act_add (.sum fun m _ => ma m), (acts z).act_mul ⟨mh.mem, oh⟩, Acts.act_sum fun m _ => ma m]
  refine add (by grw [act_comp, Y.gauss.act_le_lattice mh oh, ← hN, ← le_sup_left, ← le_sup_left]) (Filling.Limit.sum_act_le fun m => le_trans ?_ (part 1 _ (ne m)))
  have i : Y.gauss.Integral (E - .single (.coord 1 (l m)) δ - (E - std n v)) (a m) := by rw [sub_sub_sub_cancel_left]; exact ia m
  grw [Y.gauss.lattice_inf_part (by simp) (sub_add_cancel E _), height_single, neg_zero, twist_zero, ← Y.gauss.act_le_lattice i (oa m), ← act_comp,
    ← (Acts.one (by simp)).act_mul ⟨i.mem, oa m⟩, one_mul]

theorem Inverts.into (H : Inverts Y w σ) (p : 0 ≤ w) (int : Y.gauss.Integral (std n w) σ) (o : Off Y.sites σ) (z : D + std n w = E) :
    lat (Y.frame D) ⊓ (Y.act D E σ).submodulePreimage (sub (corner Y e E) ⊔ ball θ) ≤ sub (corner Y e D) ⊔ ball θ := by
  obtain ⟨b, onto⟩ := H.onto int o e
  obtain ⟨v, pv, big⟩ := exists_ge_ge 0 (b - Divisor.deg E)
  have one {v} (p : 0 ≤ v) : Y.gauss.Integral (std n v) 1 := ((Y.gauss.vanishes_one (Divisor.std_nonneg p)).mono (by simp [Divisor.std_apply, height_single])).integral
  have keeps {D E w σ} (z : D + std n w = E) (i : Y.gauss.Integral (std n w) σ) (o : Off Y.sites σ) :
      sub (corner Y e D) ⊔ ball θ ≤ (Y.act D E σ).submodulePreimage (sub (corner Y e E) ⊔ ball θ) := by
    rw [eq_sub_of_add_eq' z] at i
    grw [← act_le_iff, act_sup, act_sub, image_corner ⟨i.mem, o⟩, ← add_zero θ, ← twist_ball, act_twist, Y.act_le (Fibre.integral_iff.1 i) o, twist_ball]
  have z' : D + std n v + std n w = E + std n v := by rw [← z]; abel
  have wide : Y.gauss.lattice (D + std n v) ⊓ (Y.act _ (E + std n v) σ).submodulePreimage (sub (corner Y e _) ⊔ ball θ) ≤ sub (corner Y e _) ⊔ ball θ := by
    have W {D M} (l : M ≤ Y.gauss.lattice D) : M ≲ sub (corner Y e D) ⊔ ball θ := (l.trans_within (Y.gauss.bounded _)).trans (by within)
    have A {σ} (i : Y.gauss.Integral (std n w) σ) := Y.gauss.act_le_lattice (eq_sub_of_add_eq' z' ▸ i)
    have x := len_mono_left (((A (one p) .one).trans (onto _ _ (by simpa [add_comm] using big) z')).trans (sup_le_sup_left le_sup_left _)) _ ((W (A int o)).sup .rfl)
    rw [len_sup, FilledFibreForms.len_act_eq _ _ _ (W (A int o)), FilledFibreForms.len_act_eq _ _ _ (W (A (one p) .one)), len_congr_right (le_antisymm (le_inf inf_le_left
      ((inf_le_inf_right _ (Y.gauss.lattice_le_sub _)).trans (one_corner p z'))) (inf_le_inf_left _ (keeps z' (one p) .one))),
      len_eq_of_le_right _ (keeps z' int o) (W le_rfl)] at x
    exact le_of_len (W inf_le_left) (by linarith)
  refine le_trans (le_inf (inf_le_of_left_le (lat_le_sub _)) (act_le_iff.1 (le_trans (le_inf ?_ (act_le_iff.1 ?_)) wide))) (one_corner pv rfl)
  · grw [inf_le_left, ← Y.gauss_lattice, Y.gauss.act_le_lattice (by simpa using one pv) .one]
  have u (D) := Acts.one (Y := Y.toFrames) (le_add_of_nonneg_right (a := D) (Divisor.std_nonneg pv))
  rw [← act_comp, ← (Acts.of_mem int.mem o (eq_sub_of_add_eq' z')).act_mul (u D), ← (Commute.one_left σ).eq, (u E).act_mul (.of_mem int.mem o (eq_sub_of_add_eq' z)), act_comp]
  exact act_le_iff.2 ((act_le_iff.2 inf_le_right).trans (keeps rfl (one pv) .one))

end SteinbergForms.Canonical.Limit
