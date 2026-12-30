import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.DirectSum
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.Ground.Product.Projection

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

open RealFiltration CatZeroCone EuclideanCone CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {ε η : ℝ} {κ : Type*}

variable (G) in
theorem mass_one : mass G.Sub = 1 := G.dim_eq

theorem dist_le_one (S T : G.Sub) : dist S T ≤ 1 := by
  rw [MetricLattice.dist_eq]; linarith [val_le_one' (S ⊔ T), val_nonneg (S ⊓ T)]

theorem relVal_le_dist (S T : G.Sub) : relVal S T ≤ dist S T := by
  linarith [dist_eq_relVal_add_relVal S T, relVal_nonneg T S]

theorem relVal_le_dist' (S T : G.Sub) : relVal T S ≤ dist S T := dist_comm T S ▸ relVal_le_dist T S

theorem dist_twoValued_sq_le {x : RealFiltration G.Sub} {a : ℝ} {w : ℝ≥0} (ge : const a ≤ x) (le : x ≤ const (a + w)) (Y : G.Sub) :
    dist x ((w • RealFiltration.indicator Y).translate a) ^ 2 ≤
      w * (x.mean - a + (2 * a + w) * val Y - 2 * ⟪RealFiltration.indicator Y, x⟫) := by
  have near : x.IsInterleaved (const (a + w / 2)) (w / 2) := by
    simp only [IsInterleaved, const, RealFiltration.translate_translate, add_neg_cancel_right, add_assoc a (w / 2 : ℝ) (w / 2), add_halves]
    exact ⟨ge, le⟩
  have sq := pow_le_pow_left₀ dist_nonneg (near.dist_le (by positivity)) 2
  simp only [EuclideanCone.dist_sq_eq, RealFiltration.norm_const, inner_const_right, mass_one, sqrt_one, mul_one, sq_abs] at sq
  have key (z : RealFiltration G.Sub) : ⟪z, (w • RealFiltration.indicator Y).translate a⟫ =
      w * ⟪RealFiltration.indicator Y, z⟫ + a * z.mean := by
    rw [inner_translate, RealFiltration.inner_comm, CatZeroCone.inner_smul_left]
  rw [EuclideanCone.dist_sq_eq, ← EuclideanCone.inner_self (RealFiltration.translate _ _)]
  simp only [key, inner_indicator_indicator, inf_idem, mean_translate, mean_smul, mean_indicator, mass_one]
  linarith

def majority (N : ℕ) (c : ℝ) (V : G.Sub) : G.Sub :=
  atLeast (fun k => (G.copy₂ (Nat.succ_ne_zero k).symm).sub V) N ⌈c * N⌉₊

theorem dist_majority_le {F F' V : G.Sub} {N : ℕ} {c r : ℝ} (pos : 0 < N) (hr : 0 < r) (ge : G.tensor.right F ≤ V)
    (le : V ≤ G.tensor.right F') (low : val F + r < c) (high : c + r ≤ val F') (y : G.Sub) :
    dist (majority N c V) ((G.copy 0).sub y) * r ^ 2 ≤
      4 / N + 4 * ((val F' - val F) * (val V - val F + (val F + val F') * val y - 2 * val (G.tensor.left y ⊓ V))) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, val F' = val F + w := ⟨⟨val F' - val F, by linarith⟩, (add_sub_cancel _ _).symm⟩
  have ne (k : ℕ) : 0 ≠ k.succ := (Nat.succ_ne_zero k).symm
  have run := G.dist_runningMean_copy₂_sq_le Nat.succ_injective ne (.indicator V) pos
  simp only [Embedding.filt_indicator, ← EuclideanCone.inner_self, inner_indicator_indicator, inf_idem] at run
  have on {s : Set ℕ} {S : G.Sub} (h : G.IsSupportedOnFactors s S) : G.FiltOn s (.indicator S) := fun a => by
    rw [step_indicator]; split_ifs <;> simp [h]
  have ends (F : G.Sub) : G.proj {0} (.indicator ((G.copy₂ (ne 0)).sub (G.tensor.right F))) = const (val F) := by
    rw [G.copy₂_right, (on (G.on_copy (s := {0}ᶜ) (by simp) F)).proj_eq_const, mean_indicator, Embedding.val_sub]
  have mono : Monotone fun V => G.proj {0} (.indicator ((G.copy₂ (ne 0)).sub V)) := fun _ _ h =>
    G.proj_mono _ (RealFiltration.indicator_mono (OrderHomClass.mono _ h))
  have two := dist_twoValued_sq_le ((ends F).ge.trans (mono ge)) ((mono le).trans (hw ▸ (ends F').le)) ((G.copy 0).sub y)
  have test := (on (G.on_copy_self (i := 0) y)).inner_le_proj (.indicator ((G.copy₂ (ne 0)).sub V))
  conv_lhs at test => rw [inner_indicator_indicator, ← G.copy₂_left (ne 0), ← InfHomClass.map_inf, Embedding.val_sub]
  simp only [Ground.mean_proj, mean_indicator, Embedding.val_sub] at two
  rw [majority, ← step_runningMean_indicator _ pos, hw]
  set m := runningMean (fun k => RealFiltration.indicator ((G.copy₂ (ne k)).sub V)) N
  set x := G.proj {0} (.indicator ((G.copy₂ (ne 0)).sub V))
  set z := (w • RealFiltration.indicator ((G.copy 0).sub y)).translate (val F) with hz
  have step {t : ℝ} (a : val F < t) (b : t ≤ val F') : z.step t = (G.copy 0).sub y := by
    rw [hz, step_translate, step_smul_indicator, if_neg (by linarith), if_pos (by linarith)]
  have a := relVal_mul_sq_le z m c hr.le
  have b := relVal_mul_sq_le m z (c - r) hr.le
  rw [step (by linarith) high, dist_comm] at a
  rw [step (by linarith) (by linarith), sub_add_cancel] at b
  have tri := pow_le_pow_left₀ dist_nonneg (dist_triangle m x z) 2
  have small : val V / N ≤ 1 / N := by gcongr; exact val_le_one' V
  rw [dist_eq_relVal_add_relVal, show (4 : ℝ) / N = 4 * (1 / N) by ring]
  linarith [sq_nonneg (dist m x - dist x z), mul_le_mul_of_nonneg_left test w.coe_nonneg]

variable [IsThick 𝓠]

theorem algebraic_atLeast {V : ℕ → ℝ → G.Sub} (h : ∀ k, Algebraic P atTop 𝓠 (V k)) (N j : ℕ) :
    Algebraic P atTop 𝓠 fun u => atLeast (V · u) N j := by
  induction N generalizing j with
  | zero => cases j <;> simp only [atLeast_zero, atLeast_zero_succ]; exacts [.top, .bot]
  | succ N ih => simpa only [atLeast_succ] using (ih _).sup ((ih _).inf (h N))

theorem algebraic_finsetSup {Z : κ → ℝ → G.Sub} (h : ∀ k, Algebraic P atTop 𝓠 (Z k)) (s : Finset κ) :
    Algebraic P atTop 𝓠 fun u => s.sup (Z · u) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons k s _ ih => simpa only [Finset.sup_cons] using (h k).sup ih

theorem exists_coefficient {F F' V : ℝ → G.Sub} (hF : Algebraic P atTop 𝓠 F) (hF' : Algebraic P atTop 𝓠 F')
    (hV : Algebraic P atTop 𝓠 V) (ge : ∀ u, G.tensor.left (F u) ≤ V u) (le : ∀ u, V u ≤ G.tensor.left (F' u)) (pos : 0 < ε) :
    ∃ C : ℝ → G.Sub, Algebraic P atTop 𝓠 C ∧ ∀ᶠ u in atTop, ∀ y, (val (F' u) - val (F u)) * dist (C u) (G.tensor.left y) ≤
      64 * (val (V u) - val (F u) + (val (F u) + val (F' u)) * val y - 2 * val (V u ⊓ G.tensor.right y)) + ε := by
  have nonneg (u y) : 0 ≤ val (V u) - val (F u) + (val (F u) + val (F' u)) * val y - 2 * val (V u ⊓ G.tensor.right y) := by
    have a := relVal_mono (ge u) (le_refl (G.tensor.right y))
    have b := val_mono (inf_le_inf_right (G.tensor.right y) (le u))
    simp only [relVal, Tensor.val_inf, Tensor.val_left, G.dim_eq] at a b
    linarith
  obtain ⟨a, ha⟩ := hF.exists_tendsto_val
  obtain ⟨b, hb⟩ := hF'.exists_tendsto_val
  rcases lt_or_ge (b - a) ε with thin | thick
  · refine ⟨F, hF, ((hb.sub ha).eventually_le_const thin).mono fun u h y => ?_⟩
    linarith [mul_le_mul h (dist_le_one (F u) (G.tensor.left y)) dist_nonneg pos.le, nonneg u y]
  obtain ⟨r, rfl⟩ : ∃ r, b = a + 3 * r := ⟨(b - a) / 3, by ring⟩
  have hr : 0 < r := by linarith
  obtain ⟨N, hN, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const
    (by positivity : 0 < ε * r / 4))).exists
  obtain ⟨f, hf, -⟩ := IndexRelabelling.exists_glue (IndexRelabelling.factor 0).injective IndexRelabelling.even.injective IndexRelabelling.odd (fun m n => by simp; omega)
  have back (y : G.Sub) : G.tensor.left y = (G.rename f).sub ((G.copy 0).sub y) := by
    rw [Ground.copy, G.rename_rename_sub, G.left_eq, show (IndexRelabelling.factor 0).trans f = IndexRelabelling.even from DFunLike.ext _ _ hf]
  obtain ⟨σ, left, right⟩ : ∃ σ : Embedding G.toBundle G.toBundle, (∀ S, σ.sub (G.tensor.left S) = G.tensor.right S) ∧
      ∀ S, σ.sub (G.tensor.right S) = G.tensor.left S :=
    ⟨G.rename (IndexRelabelling.join IndexRelabelling.odd IndexRelabelling.even fun m n => by simp; omega), by simp [G.left_eq, G.right_eq, G.rename_rename_sub]⟩
  refine ⟨fun u => (G.rename f).sub (majority N (a + 3 * r / 2) (σ.sub (V u))),
    (algebraic_atLeast (fun k => (hV.map σ).map _) _ _).map _, ?_⟩
  filter_upwards [ha.eventually_lt_const (by linarith : a < a + r / 2), hb.eventually_const_le (by linarith : a + 5 * r / 2 < _),
    (hb.sub ha).eventually_le_const (by linarith : _ < 4 * r)] with u low high wide y
  have key := dist_majority_le (c := a + 3 * r / 2) hN hr (left _ ▸ σ.sub_le_sub.2 (ge u)) (left _ ▸ σ.sub_le_sub.2 (le u))
    (by linarith) (by linarith) y
  rw [← right y, ← InfHomClass.map_inf, σ.val_sub, σ.val_sub, inf_comm] at key
  rw [back, Embedding.dist_sub]
  refine (mul_le_mul_of_nonneg_right wide dist_nonneg).trans (le_of_mul_le_mul_left ?_ hr)
  linarith [mul_le_mul_of_nonneg_right wide (nonneg u y)]

theorem exists_coefficients_aux {Z : κ → ℝ → G.Sub} {B : ℝ → G.Sub} (hZ : ∀ k, Algebraic P atTop 𝓠 (Z k))
    (hB : Algebraic P atTop 𝓠 B) (pos : 0 < η) (s : Finset κ) :
    ∃ C : κ → ℝ → G.Sub, (∀ k, Algebraic P atTop 𝓠 (C k)) ∧ ∀ᶠ u in atTop, ∀ y : κ → G.Sub,
      ∑ k ∈ s, val (Z k u) * dist (C k u) (G.tensor.left (y k)) ≤ 64 * (val (B u ⊓ G.tensor.left (s.sup (Z · u))) -
        ∑ k ∈ s, val (Z k u) * val (y k) + 2 * relVal (dirSum s (Z · u) y) (B u)) + 65 * overlap s (Z · u) + s.card * η := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨Z, hZ, .of_forall fun u y => by simp [overlap, dirSum, relVal, val_bot]⟩
  | cons j s out ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have hF := algebraic_finsetSup hZ s
    have hF' := (hZ j).sup hF
    obtain ⟨A, hA, new⟩ := exists_coefficient hF hF' ((hB.inf hF'.left).sup hF.left) (fun _ => le_sup_right)
      (fun _ => sup_le inf_le_right (G.tensor.left_mono le_sup_right)) pos
    refine ⟨fun k => if k = j then A else C k, fun k => by dsimp only; split_ifs; exacts [hA, hC k], ?_⟩
    filter_upwards [ih, new] with u ih new y
    specialize ih y
    specialize new (y j)
    rw [Finset.sum_cons, if_pos rfl, Finset.sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_of_not_mem hk out)]]
    have below (s : Finset κ) : dirSum s (Z · u) y ≤ G.tensor.left (s.sup (Z · u)) :=
      Finset.sup_le fun k hk => inf_le_left.trans (G.tensor.left_mono (Finset.le_sup (f := (Z · u)) hk))
    have below' := below (s.cons j out)
    specialize below s
    have eq : dirSum (s.cons j out) (Z · u) y = G.tensor.left (Z j u) ⊓ G.tensor.right (y j) ⊔ dirSum s (Z · u) y := Finset.sup_cons _
    simp only [overlap, Finset.sum_cons, Finset.sup_cons, Finset.card_cons, Nat.cast_succ] at ih below' ⊢
    generalize dirSum (s.cons j out) (Z · u) y = D' at *
    generalize dirSum s (Z · u) y = D at *
    generalize s.sup (Z · u) = F at *
    have slab {X X' : G.Sub} (le : X ≤ X') : val (B u ⊓ X' ⊔ X) = val (B u ⊓ X') + val X - val (B u ⊓ X) := by
      have := val_sup_add_val_inf (B u ⊓ X') X
      rw [inf_assoc, inf_of_le_right le] at this
      linarith
    have le : D ≤ D' := eq ▸ le_sup_right
    have a := slab (G.tensor.left_mono (le_sup_right : F ≤ Z j u ⊔ F))
    set V := B u ⊓ G.tensor.left (Z j u ⊔ F) ⊔ G.tensor.left F
    have b : relVal (G.tensor.left (Z j u ⊔ F) ⊓ G.tensor.right (y j)) V ≤ relVal D' (B u ⊓ D' ⊔ D) := by
      rw [Tensor.left_sup_inf_right, relVal_sup_eq_of_le (inf_le_left.trans le_sup_right)]
      exact relVal_mono (eq ▸ le_sup_left) (sup_le_sup (inf_le_inf_left _ below') below)
    rw [relVal_of_ge (sup_le inf_le_right le), slab le, relVal, Tensor.val_inf] at b
    have c : val (G.tensor.left (Z j u ⊔ F) ⊓ G.tensor.right (y j) ⊓ V) ≤ val (V ⊓ G.tensor.right (y j)) :=
      val_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    have o := sub_nonneg.2 (val_sup_le (Z j u) F)
    rw [Tensor.val_left, G.dim_eq] at a
    simp only [relVal, inf_comm _ (B u)] at ih ⊢
    linarith [mul_le_mul_of_nonneg_left (dist_le_one (A u) (G.tensor.left (y j))) o, mul_le_mul_of_nonneg_left (val_le_one' (y j)) o]

theorem relVal_dirSum_le_of_dist {s : Finset κ} {Z Z' y y' : κ → G.Sub} (hZ : ∀ k ∈ s, dist (Z k) (Z' k) ≤ η)
    (hy : ∀ k ∈ s, dist (y k) (y' k) ≤ ε) : relVal (dirSum s Z y) (dirSum s Z' y') ≤ s.card * η + (∑ k ∈ s, val (Z k)) * ε := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact (relVal_dirSum_le ..).trans (Finset.sum_le_sum fun k hk => add_le_add
    ((mul_le_of_le_one_right (relVal_nonneg ..) (val_le_one' _)).trans ((relVal_le_dist ..).trans (hZ k hk)))
    (mul_le_mul_of_nonneg_left ((relVal_le_dist ..).trans (hy k hk)) (val_nonneg _)))

variable (G) in
theorem exists_regroup : ∃ e : Embedding G.toBundle G.toBundle,
    (∀ S, e.sub (G.tensor.left (G.tensor.left S)) = G.tensor.left (G.tensor.left S)) ∧
      ∀ S, e.sub (G.tensor.left (G.tensor.right S)) = G.tensor.right S := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ ↪ ℕ, ∀ n, f n = if n % 4 = 0 then n else if n % 4 = 2 then n / 2 else 2 * n :=
    ⟨⟨fun n => if n % 4 = 0 then n else if n % 4 = 2 then n / 2 else 2 * n, fun m n => by grind⟩, fun _ => rfl⟩
  refine ⟨G.rename f, fun S => ?_, fun S => ?_⟩ <;> simp only [G.left_eq, G.right_eq, G.rename_rename_sub] <;>
    refine congrArg (fun f => (G.rename f).sub S) (DFunLike.ext _ _ fun n => ?_) <;>
    simp only [Function.Embedding.trans_apply, IndexRelabelling.even_apply, IndexRelabelling.odd_apply, hf] <;> grind

theorem exists_coefficients {Z : κ → ℝ → G.Sub} {B : ℝ → G.Sub} (pos : 0 < η) (hB : Algebraic P atTop 𝓠 B)
    (hZ : ∀ k, ∃ A : ℝ → G.Sub, Algebraic P atTop 𝓠 A ∧ ∀ᶠ u in atTop, dist (A u) (G.tensor.left (Z k u)) ≤ η) (s : Finset κ) :
    ∃ C : κ → ℝ → G.Sub, (∀ k, Algebraic P atTop 𝓠 (C k)) ∧ ∀ᶠ u in atTop, ∀ y : κ → G.Sub,
      ∑ k ∈ s, val (Z k u) * dist (C k u) (G.tensor.left (y k)) ≤
        64 * dist (B u) (G.tensor.left (dirSum s (Z · u) y)) + 65 * overlap s (Z · u) + 260 * (s.card * η) := by
  choose A hA near using hZ
  obtain ⟨e, left, right⟩ := exists_regroup G
  refine (exists_coefficients_aux hA (hB.map e) pos s).imp fun C h => ⟨h.1, ?_⟩
  filter_upwards [h.2, (eventually_all_finset s).2 fun k _ => near k] with u h near y
  have vals (k) (hk : k ∈ s) : |val (A k u) - val (Z k u)| ≤ η := by simpa using (abs_val_sub_val_le _ _).trans (near k hk)
  have sum {f g : κ → ℝ} (h : ∀ k ∈ s, f k ≤ g k + η) : ∑ k ∈ s, f k ≤ ∑ k ∈ s, g k + s.card * η := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum h
  have a : ∑ k ∈ s, val (Z k u) * dist (C k u) (G.tensor.left (y k)) ≤
      ∑ k ∈ s, val (A k u) * dist (C k u) (G.tensor.left (y k)) + s.card * η := sum fun k hk => by
    linarith [mul_le_mul (abs_sub_le_iff.1 (vals k hk)).2 (dist_le_one (C k u) (G.tensor.left (y k))) dist_nonneg pos.le]
  have b : ∑ k ∈ s, val (A k u) ≤ ∑ k ∈ s, val (Z k u) + s.card * η := sum fun k hk => by linarith [(abs_le.1 (vals k hk)).2]
  have c : relVal (G.tensor.left (s.sup (Z · u))) (s.sup (A · u)) ≤ s.card * η := by
    rw [map_finset_sup, ← nsmul_eq_mul]
    exact (Overlap.relVal_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun k hk => (relVal_le_dist' ..).trans (near k hk))
  have c' := val_sub_val (G.tensor.left (s.sup (Z · u))) (s.sup (A · u))
  rw [Tensor.val_left, G.dim_eq] at c'
  have eq : e.sub (G.tensor.left (dirSum s (Z · u) y)) = dirSum s (fun k => G.tensor.left (Z k u)) y := by
    simp only [dirSum, map_finset_sup, Function.comp_def, InfHomClass.map_inf, left, right]
  have d := relVal_dirSum_le_of_dist near fun k _ => (dist_self (y k)).le
  have d' := relVal_dirSum_le_of_dist (fun k hk => (dist_comm ..).trans_le (near k hk)) fun k _ => (dist_self (y k)).le
  have tri := dist_triangle (e.sub (B u)) (dirSum s (fun k => G.tensor.left (Z k u)) y) (dirSum s (A · u) y)
  rw [← e.dist_sub (B u), eq]
  simp only [dist_eq_relVal_add_relVal _ (dirSum s (A · u) y)] at tri
  simp only [overlap] at h ⊢
  linarith [h y, val_dirSum_le s (A · u) y, val_sub_val (e.sub (B u)) (dirSum s (A · u) y),
    val_mono (inf_le_left : e.sub (B u) ⊓ G.tensor.left (s.sup (A · u)) ≤ _), relVal_nonneg (s.sup (A · u)) (G.tensor.left (s.sup (Z · u)))]

end Galois

end FontaineMazurTheory.Monodromy
