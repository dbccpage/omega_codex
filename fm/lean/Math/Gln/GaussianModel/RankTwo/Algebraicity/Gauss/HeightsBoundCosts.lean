import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.UniformAuxiliarySystem
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {F : Ground} {v θ η : ℝ} {X : Sys (Fun F.k)}

theorem sq_hull_le {Z} (z : F.S.V.family.Rational Z) (p : 0 < v) (t : 0 ≤ θ) : letI 𝓕 := F.S.V.family
    (𝓕.hull Z ((1 + θ) ^ 2 * v) + (1 + θ) * 𝓕.hull Z v) ^ 2 ≤ (2 + θ) ^ 2 * v * 𝓕.vol (𝓕.cls Z) := by
  obtain ⟨s, p, rfl⟩ : ∃ s > 0, s ^ 2 = v := ⟨_, Real.sqrt_pos.2 p, Real.sq_sqrt p.le⟩
  grw [← Varieties.volume_eq_vol (.cls _), ← Varieties.bogomolov (s := .univ) (c := ![1 / ((2 + θ) * s), (1 + θ) / ((2 + θ) * s)]) (Λ := ![(1 + θ) ^ 2 * s ^ 2, s ^ 2]) z]
  · simp only [Fin.sum_univ_two, Matrix.cons_val, Fintype.card_fin]; exact le_of_eq (by field)
  · simp only [Fin.forall_fin_two, Matrix.cons_val]; exact ⟨fun _ => ⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
  intro r r0
  simp only [Fin.sum_univ_two, Matrix.cons_val, Fintype.card_fin, div_mul_eq_mul_div, ← add_div]
  rw [div_le_iff₀ (by positivity)]
  obtain a | a := le_total r s
  · grw [min_le_left, min_le_left]; linear_combination r * (2 + θ) * a
  obtain b | b := le_total r ((1 + θ) * s)
  · grw [min_le_left, min_le_right]; linear_combination mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
  · grw [min_le_right, min_le_right]; linear_combination s * (2 + θ) * b

theorem eventually_stable_le (x : F.S.Fixed X) (vol : dot (F.S.cls X) (F.S.cls X) = 2 * v) (v0 : 0 < v) (t : 0 ≤ θ) (e : 0 < η) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (A : Ground) (f : F.Hom A) (Y), A.S.V.Subsheaf Y →
      stable f (X ^ m) (fun _ => w * m) ((1 + θ) ^ 2 * v * m ^ 2) Y / m ^ 2 - v * (1 - rk Y) ≤
        (1 + θ / 2) * dot (f.cl (F.S.cls X + (fun _ => w, 0))) (A.S.poles Y) / m + η := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 + 3 * θ / 2)
  have volume := Varieties.hasVolume x v v0.le δ d
  rw [Varieties.volume_eq_vol (.cls _), Varieties.vol, Fintype.card_fin, sq (Varieties.Cl.toChow _), ← dot_cls, vol] at volume
  have c : Continuous fun w : ℝ => dot (F.S.cls X + (fun _ => w, 0)) (F.S.cls X + (fun _ => w, 0)) := by fun_prop
  filter_upwards [volume, self_mem_nhdsWithin, nhdsWithin_le_nhds ((c.tendsto 0).eventually_le_const (u := 2 * v + δ) (by simpa [vol]))] with w volume (w0 : 0 < w) (hi : dot _ _ ≤ _)
  filter_upwards [volume, eventually_gt_atTop 0] with m volume m0 A f Y y
  have n : Nef ((fun _ => w, 0) : F.S.SystemClass₂) := F.S.nef_rulings fun _ => w0.le
  have lo : 2 * v ≤ dot (F.S.cls X + (fun _ => w, 0)) (F.S.cls X + (fun _ => w, 0)) := by
    rw [dot_add_left, dot_add_right]; linarith [n.dot_nonneg ((nef_cls X).add n), (nef_cls X).dot_nonneg n]
  replace n := f.change.nef ((nef_cls X).add n)
  rw [← f.change.dot_cl] at lo hi
  obtain z | z := (rk_le_one Y).eq_or_lt
  · have := n.dot_nonneg (nef_poles Y)
    exact le_trans (b := 0) (by simp [stable, z]) (by positivity)
  have q : A.S.Fixed (sys ⊤ Y) := fixed_sys.2 ⟨Class.top _, y.1, by simpa, by simpa⟩
  have p : A.S.Fixed (lift f (X ^ m)) := f.change.fixed (x.pow m)
  have pos (_ : Fin 2) : 0 < w * m := by positivity
  obtain ⟨B, b⟩ := A.S.V.family.exists_box fun i => (pos i).le
  have r := b.even.rational.mul (p.mul q)
  have full : (v - δ) * m ^ 2 ≤ A.S.V.family.hull (B * fun _ => lift f (X ^ m) * sys ⊤ Y) (v * m ^ 2) := by
    refine ((le_div_iff₀ (by positivity)).1 (by simpa using! sub_le_comm.1 (abs_sub_le_iff.1 volume).2)).trans
      (((change f).family.hullAt (x.pow m).over pos (Λ := v * m ^ 2) (by positivity)).ge.trans ?_)
    convert (Varieties.covers_mul (b.even.over.mul p.over) q.over).hull_le ((b.even.over.mul p.over).mul q.over) (b.even.over.mul p.over) (Λ := v * m ^ 2) (by positivity) using 1
    · rw [← hull_eq_box p b pos (by positivity), ← Variety.hullAt_family, ← change_sys]; rfl
    · rw [mul_assoc]; rfl
  have bog := sq_hull_le (v := v * m ^ 2) r (by positivity) t
  have le := inter_le_dot_proj (A.S.V.family.cls (B * fun _ => lift f (X ^ m) * sys ⊤ Y))
  rw [show A.S.proj (A.S.V.family.cls (B * fun _ => lift f (X ^ m) * sys ⊤ Y)) = (m : ℝ) • f.cl (F.S.cls X + (fun _ => w, 0)) + A.S.cls (sys ⊤ Y) by
    rw [Varieties.cls_mul b.even.rational (p.mul q), map_add, proj_cls, cls_mul p q, ← f.change.cl_cls (x.pow m), cls_pow x, b.cls_eq, ← add_assoc]
    congr 1; ext i
    · fin_cases i <;> simp <;> ring
    · simp] at le
  generalize f.change.cl (F.S.cls X + (fun _ => w, 0)) = α at *
  have k := (n.smul m.cast_nonneg).add (nef_cls (sys ⊤ Y))
  have h := hodge (n.dot_nonneg n) ((m : ℝ) • α + A.S.cls (sys ⊤ Y))
  have := k.dot_nonneg k
  have := n.dot_nonneg k
  rw [Varieties.vol, Fintype.card_fin, sq (Varieties.Cl.toChow _), Nat.factorial_two, Nat.cast_two, ← mul_assoc _ v, ← hull_eq_box (p.mul q) b pos (by positivity)] at bog
  replace bog := le_of_sq_le_sq (b := (1 + θ / 2) * m * dot α ((m : ℝ) • α + A.S.cls (sys ⊤ Y))) (bog.trans (by
    linear_combination (2 + θ) ^ 2 * v * (m : ℝ) ^ 2 / 2 * le + (2 + θ) ^ 2 * (m : ℝ) ^ 2 / 4 * ((mul_le_mul_of_nonneg_right lo (k.dot_nonneg k)).trans h))) (by positivity)
  rw [dot_add_right, dot_smul_right] at bog
  rw [poles_eq_chern, chern, dot_smul_right, stable]
  have z0 := sub_pos.2 z
  refine le_trans ?_ (add_le_add_right ((mul_le_of_le_one_left (by positivity) (sub_le_self 1 (rk_nonneg Y))).trans small.le) _)
  generalize A.S.V.hull _ _ _ = H at bog ⊢
  field_simp
  linear_combination 2 * bog + 2 * (1 + θ) * full + (2 + θ) * (m : ℝ) ^ 2 * hi

end RankTwoForms.Algebraicity₂.Gauss
