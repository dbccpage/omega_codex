import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Trivialisation
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Fraction

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable {K : Lin} [Tensor K] [ValuedField K] {θ e ρ : ℝ} {ι κ m : Type} [Fintype ι] [Fintype κ] [Fintype m] [DecidableEq m] {L : Set Site}

def axis (j : m) : Mat Unit m := .of fun x i => if i = j then x () else 0

theorem sum_axis (f : K.Map m κ) : ∑ j, (f.comp (.ofMat (axis j))).comp (.ofMat (.pull fun _ => j)) = f := by
  ext1 x; simp only [Lin.Map.sum_apply, Lin.Map.comp_apply, ← _root_.map_sum f]; congr 1; ext; simp [axis]

theorem act_eq_sup (f : K.Map m κ) : f.act (ball 0) = Finset.univ.sup fun j => (f.comp (.ofMat (axis j))).act (ball 0) := by
  have i {a b : Type} [Finite a] [Finite b] (g : Mat a b) : (Lin.Map.ofMat g : K.Map a b).act (ball 0) ≤ ball 0 := by simpa using map_le_iff.2 (ball_le_comap ..)
  refine le_antisymm ?_ (Finset.sup_le fun _ _ => by grw [act_comp, i])
  conv_lhs => rw [← sum_axis f]
  exact Finset.sum_induction _ (fun g : K.Map m κ => g.act _ ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp)
    fun j h => Finset.le_sup_of_le h (by rw [act_comp]; exact act_mono _ (i _))

theorem len_le_sum_axis (f : K.Map m κ) (i : f.act (ball 0) ≤ ball (-1)) :
    clip θ (f.act (ball 0)) (ball θ) ≤ ∑ j, clip θ ((f.comp (.ofMat (axis j))).act (ball 0)) (ball θ) := by
  rw [act_eq_sup] at i ⊢
  rw [clip_eq_len i le_rfl, Finset.sum_congr rfl fun j h => clip_eq_len (Finset.sup_le_iff.1 i j h) le_rfl]
  exact len_finsetSup_le _ _ _ (finsetSup_within_iff.1 (torsion i le_rfl))

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {u v w t' : Fin 2 → ℝ}

theorem exists_isMat {φ : K.Map ι κ} (i : φ.act (ball 0) ≤ ball 0) (o : On Y.sitesᶜ φ.graph) : ∃ f, IsMat Y 0 f ∧ ∀ y, valueAt f y = φ := by
  classical
  obtain ⟨a, rfl⟩ := FilledFibreForms.exists_toMap i.within
  have e k j : (Lin.Map.ofMat (.pull fun _ : Unit => k)).comp ((Bop.toMap a).comp (.ofMat (axis j))) = Bop.val (a k j) := by
    ext x u; simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Bop.toMap_apply]
    rw [Fintype.sum_eq_single j fun i h => by simp [axis, h, ← Pi.zero_def]]; simp [axis]
  refine ⟨a.map fun a _ => a, fun k j => ⟨?_, fun _ => ?_⟩, fun _ => rfl⟩
  · rw [_root_.map_zero]; refine .const (Bop.norm_le_one_iff.2 ?_)
    rw [act_eq_sup] at i; grw [Bop.lattice, ← e, act_comp, Finset.sup_le_iff.1 i j (by simp)]; simpa using map_le_iff.2 (ball_le_comap ..)
  · change On _ (Bop.val (a k j)).graph; rw [← e]; exact Class.HasMap.comp (Class.HasMap.ofMat _) (Class.HasMap.comp o (Class.HasMap.ofMat _))

omit [Fintype m] in
theorem isMat_diagonal {c : m → _} (h : ∀ j, Y.Integral (std n v) (c j) ∧ Off Y.sites (c j)) : IsMat Y v (.diagonal c) := fun k j => by
  rw [Matrix.diagonal_apply]; split; exacts [h k, ⟨.zero, .zero⟩]

omit [DecidableEq m] in
theorem valueAt_mul {P : Type} (f : Matrix κ ι (P → Bop K)) (g : Matrix ι m (P → Bop K)) (y) : valueAt (f * g) y = (valueAt f y).comp (valueAt g y) :=
  (congrArg _ (Matrix.map_mul (f := Pi.evalRingHom _ y))).trans (Bop.toMap_mul ..)

theorem valueAt_diagonal {P : Type} (c : m → P → Bop K) (y x) : valueAt (.diagonal c) y x = fun j => Bop.val (c j y) (fun _ => x j) () :=
  funext fun j => by rw [Bop.toMap_apply, Fintype.sum_eq_single j fun i h => by simp [h.symm]]; simp

theorem size_diagonal {c : m → _} (h : ∀ j, Y.Integral (std n v) (c j) ∧ Off Y.sites (c j)) : size Y θ (valueAt (.diagonal c)) = ∑ j, size Y θ (Bop.val <| c j ·) := by
  unfold size; rw [← Weight.map_sum]
  refine Y.gauss.mean.congr_ae ((isMat_diagonal h).valued.1.mono fun y i => ?_)
  have e : (valueAt (.diagonal c) y).act (ball 0) = (Lin.Sub.pi fun j => (c j y).lattice).reindex (.prodPUnit m) := by
    ext z; simp only [mem_act, Bop.lattice, ← ball_pow (ι := m), mem_pow, mem_reindex, Lin.Sub.mem_pi]
    have e x j : sub.onMap (valueAt (.diagonal c) y) x j = sub.onMap (Bop.val (c j y)) (fun _ => x j) () := by
      rw [Bop.onMap_toMap_apply, Fintype.sum_eq_single j fun i h => by simp [h.symm]]; simp
    simp only [funext_iff, e, Unique.forall_iff]
    exact ⟨fun ⟨_, a, b⟩ j => ⟨_, a j, b j⟩, fun k => ⟨fun j => (k j).choose (), fun j => (k j).choose_spec.1, fun j => (k j).choose_spec.2⟩⟩
  have b t : (ball t : K.Mod m) = (Lin.Sub.pi fun _ => ball t).reindex (.prodPUnit m) := by simp
  have l j : (Bop.val (c j y)).act (ball 0) ≤ ball 0 := fun x k => by
    simpa using mem_pow.1 ((ball_pow 0).ge (i (x := Pi.single j (x ())) (e ▸ Lin.Sub.mem_pi.2 fun l => by by_cases h : l = j <;> simp [h, k, ← Pi.zero_def, Bop.lattice]))) j
  rw [clip_eq_len (le_pole i) le_rfl, e, b θ, len_reindex _ _ _ (torsion (s := 0) (θ := θ) (by simpa [Bop.lattice] using Lin.Sub.pi_mono l) (by simp)),
    len_pi (fun j => (c j y).lattice) _ fun j => torsion (l j) le_rfl]
  exact Finset.sum_congr rfl fun j _ => (clip_eq_len (le_pole (l j)) le_rfl).symm

variable [DecidableEq κ] {π : Y.Pt → K.Map ι Unit} {τ : K.Map Unit ι} {A : Y.Pt → K.Sub Unit} {q : Y.Pt → K.Map Unit Unit} {t : Y.Pt → K.Map κ Unit} {B : Y.Pt → K.Sub κ}

theorem exists_row {a : Matrix Unit κ _} {c₀ : Matrix κ κ _} {g : K.Map m (ι × κ)} {X} (h : ∀ y, Evaluates L θ e (π y) τ (A y) (q y) (t y) (B y)) (pθ : 0 < θ) (pe : 0 < e)
    (r : Reads Y (fun y => (B y ⊔ (A y).pow κ).right ι) X) (few : HasFewSections₂ Y ⊤ (fun y => (B y ⊔ (A y).pow κ).right ι) (std n (u + v)) ρ e)
    (ha : IsMat Y w a) (hc : IsMat Y v c₀) (pu : ∀ k, 0 < u k) (pv : 0 ≤ v) (pw : 0 ≤ w) (iτ : τ.act (ball 0) ≤ ball 0) (oτ : On Y.sitesᶜ τ.graph)
    (ig : g.act (ball 0) ≤ ball 0) (og : On Y.sitesᶜ g.graph) (e₁ : (Y.gauss.mean fun y => dist (π y).graph (along τ ((A y).pow ι))) ≤ e)
    (e₂ : (Y.gauss.mean fun y => dist (t y).ker (B y)) ≤ e) (e₃ : θ - e ≤ size Y θ q) (e₄ : θ - e ≤ size Y θ t)
    (e₅ : size Y θ (fun y => valueAt a y - (q y).comp ((t y).comp (valueAt c₀ y))) ≤ e) : ∃ c s : m → Y.Pt → Bop K,
      (∀ j, (Y.Integral (std n u) (c j) ∧ Off Y.sites (c j)) ∧ (Y.Integral (std n (w + u)) (s j) ∧ Off Y.sites (s j)) ∧
        size Y θ (fun y => Bop.val (s j y) - (q y).comp ((((π y).comp ((rows ι (t y)).comp g)).comp (.ofMat (axis j))).comp (Bop.val (c j y)))) ≤ 21 * (θ + 1) * e) ∧
      ∀ d, θ * ρ - len ((onFrames Y u (u + w) a).act (ball 0)) (ball θ) + 7 * (θ + 1) * e * (2 * rk (Y.frame (std n (u + w))) + rk (Y.frame (std n u))) ≤
        rk (Y.frame (std n u)) * d → (∀ j, θ - d ≤ size Y θ (Bop.val <| c j ·)) ∧ ∀ t',
          len (g.act (ball 0) ⊡ lat (germs Y (t' + u) (t' + (w + u)))) ((ball θ ⊔ sub X).left _) ≤
            len ((onFrames Y t' (t' + (w + u)) (.of fun _ : Unit => s)).act (ball 0)) (ball θ) +
              θ * Fintype.card m * (rk (Y.frame (std n (t' + u))) - rk (Y.frame (std n t'))) +
                rk (Y.frame (std n (t' + (w + u)))) * (7 * (θ + 1) * e + Fintype.card m * (21 * (θ + 1) * e) + Fintype.card m * d) := by
  have pθe := mul_pos pθ pe
  have b y := (h y).bound'
  have kill y := (h y).kill; have back y := (h y).back; have ker y := (h y).ker
  have eP y j c : (q y).comp ((((π y).comp ((rows ι (t y)).comp g)).comp (.ofMat (axis j))).comp c) =
    ((q y).comp ((π y).comp (rows ι (t y)))).comp ((g.comp (.ofMat (axis j))).comp (c : K.Map Unit Unit)) := rfl
  obtain ⟨P, hP⟩ : ∃ P : Y.Pt → _, ∀ y, (q y).comp ((π y).comp (rows ι (t y))) = P y := ⟨_, fun _ => rfl⟩
  simp only [eP, hP] at b kill back ker ⊢
  obtain ⟨σ, hσ, eσ⟩ := exists_isMat (Y := Y) (cols_le (κ := κ) iτ) (Class.HasMap.comp (Class.HasMap.left oτ) (Class.HasMap.ofMat _))
  obtain ⟨D, Z, Γ, rD, out, rank, jets⟩ := few
  have near : size Y θ (fun y => valueAt a y - (P y).comp (valueAt (σ * c₀) y)) ≤ 7 * (θ + 1) * e := by
    refine (Y.gauss.mean.mono_ae (g := fun y => clip θ ((valueAt a y - (q y).comp ((t y).comp (valueAt c₀ y))).act (ball 0)) (ball θ) +
      (θ + 1) * dist (π y).graph (along τ ((A y).pow ι))) ?_).trans (by unfold size at e₅; grw [Weight.map_add, Weight.const_mul, e₅, e₁]; linarith)
    filter_upwards [ha.valued.1, hc.valued.1] with y i j
    have x : (valueAt a y - (q y).comp ((t y).comp (valueAt c₀ y))).act (ball 0) ≤ ball (-1) :=
      le_pole ((act_sub_le ..).trans (sup_le i (by grw [act_comp, act_comp, j, (h y).le.2.2.2, (h y).le.2.2.1])))
    have l := (act_comp ..).trans_le (act_mono ((q y).comp (t y) - (P y).comp (cols κ τ)) j)
    rw [show valueAt a y - (P y).comp (valueAt (σ * c₀) y) = valueAt a y - (q y).comp ((t y).comp (valueAt c₀ y)) +
      ((q y).comp (t y) - (P y).comp (cols κ τ)).comp (valueAt c₀ y) by rw [valueAt_mul, eσ]; ext1; simp,
      clip_eq_len ((act_add_le ..).trans (sup_le x (l.trans (back y).1))) le_rfl, clip_eq_len x le_rfl]
    grw [len_add_maps _ _ x (l.trans (back y).1), len_mono_left l _ (torsion (back y).1 le_rfl), (back y).2]
  have one j : ∃ c s : Y.Pt → Bop K, _ ∧ _ ∧ size Y θ (fun y => Bop.val (s y) - (P y).comp ((g.comp (.ofMat (axis j))).comp (Bop.val (c y)))) ≤ 21 * (θ + 1) * e ∧ _ :=
    let ⟨f, hf, ef⟩ := exists_isMat (Y := Y) (Finset.sup_le_iff.1 ((act_eq_sup g).ge.trans ig) j (by simp)) (Class.HasMap.comp og (Class.HasMap.ofMat _))
    (exists_fraction (rD.sees θ) pθ (.of_forall b) (hf.mono pv) ((hσ.mul hc).mono (zero_add v).le) ha pu pw (by positivity) (Γ := Γ) (ρ := ρ) (by simpa [tens] using rank)
      (fun E => by grw [act_sub, jets, Lax.map_left]; exact left_mono le_sup_right)
      ((Y.gauss.mean.mono fun y => (clip_eq_len ((act_mono _ inf_le_left).trans (b y)) le_rfl).trans_le (kill y (D y))).trans (by
        simp only [Weight.map_add, Weight.const_mul, mean_const]; grw [out, e₁, e₂]; linarith)) near).imp fun _ => .imp fun _ =>
      And.imp_right <| And.imp_right <| And.imp_left fun k => by simp only [ef] at k; linarith
  choose c s fc fs small unit using one
  refine ⟨c, s, fun j => ⟨fc j, fs j, small j⟩, fun d l => ?_⟩
  have pos : 0 < rk (Y.frame (std n u)) := by rw [Y.rk_frame]; exact mul_pos Y.unit_pos (Divisor.Ample.volume_pos (by simpa [Divisor.Ample, -Fin.forall_fin_two]))
  replace unit j : θ - d ≤ size Y θ (Bop.val <| c j ·) := le_of_mul_le_mul_left (by linarith [unit j]) pos
  have ms : IsMat Y (w + u) (.of fun _ : Unit => s) := fun _ => fs
  refine ⟨unit, fun t' => len_le_numerators (r.sees θ) pθ (.of_forall b) ig og (isMat_diagonal fc) ms (fun k => (pu k).le) (le_add_of_nonneg_left pw) ?_ ?_ ?_⟩
  · refine (Y.gauss.mean.mono (g := fun y => e + 2 * (θ + 1) * (dist (t y).ker (B y) + dist (π y).graph (along τ ((A y).pow ι))) +
      (2 * θ - clip θ ((q y).act (ball 0)) (ball θ) - clip θ ((t y).act (ball 0)) (ball θ))) fun y => ?_).trans ?_
    · rw [clip_eq_len (le_pole inf_le_left) le_sup_left, clip_eq_len (le_pole (h y).le.2.2.1) le_rfl, clip_eq_len (le_pole (h y).le.2.2.2) le_rfl]; exact ker y
    · simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, mean_const]; unfold size at e₃ e₄; grw [e₁, e₂]; linarith
  · refine le_trans ?_ ((Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => small j).trans_eq (by simp))
    unfold size; rw [← Weight.map_sum]
    refine Y.gauss.mean.mono_ae ((ms.valued.1.and (isMat_diagonal fc).valued.1).mono fun y i =>
      (len_le_sum_axis _ ((act_sub_le ..).trans (sup_le (le_pole i.1) (by grw [act_comp, act_comp, i.2, ig, b])))).trans_eq ?_)
    congr! 3 with j; ext1 x
    simp only [Lin.Map.comp_apply, Lin.Map.sub_apply, valueAt_diagonal]; congr 1
    · ext; rw [Bop.toMap_apply, Fintype.sum_eq_single j fun i h => by simp [axis, h, ← Pi.zero_def]]; simp [axis]
    · congr 2; ext i; by_cases h : i = j <;> simp [axis, h, ← Pi.zero_def]
  · rw [size_diagonal fc]; refine le_trans ?_ (Finset.sum_le_sum fun j _ => unit j); simp; linarith

end SteinbergForms.Canonical
