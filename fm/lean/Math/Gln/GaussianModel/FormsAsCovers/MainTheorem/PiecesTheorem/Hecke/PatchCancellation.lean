import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomials

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Filter Finset
open MvPolynomial (X C)
variable {P ι Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {S B D F U V e u : P → ℝ} {c : ℝ} {k : ℕ}

theorem null_weigh {g : P → Λ} (h : Y.IsLabel e g) (w) (d : u ∈ Y.Div) (b : Below u e) (z : X u ∈ Y.null D) (one : 1 ≤ c) (l : ∀ p, 0 < D p → D p ≤ c * e p) :
    X (weigh g w u) ∈ Y.null D := by
  refine null_of_le (D := D ⊓ e) (h.null (h.label_constant_weigh w d b) (fun _ _ => inf_le_right) fun _ => ⟨_, univ_mem, by simpa using Ideal.mul_mem_left _ _ (null_inf z)⟩)
    c fun p q => ?_
  rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (le_mul_of_one_le_left q.le one) (l p q)

theorem cls_sum {I : Finset ι} {u : ι → P → ℝ} (d : ∀ i, u i ∈ Y.Div) : Y.cls D (∑ i ∈ I, u i) = ∑ i ∈ I, Y.cls D (u i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I n h => rw [sum_insert n, sum_insert n, cls_add, h]

variable (S U V B c) in
structure Fits (π : Patch Y k Λ) (w : Weight Λ) (t : Rule P) : Prop where
  adds : t ∈ adds Y S (U - c • V)
  cycle (i j : Fin k) : t - degree (π.form w i j) ∈ zero Y S (B ⊓ (π.piece i j - c • V))
  main : t ∈ zero Y S (U - c • π.e - c • V)

theorem Fits.mono {π : Patch Y k Λ} {w t c'} (h : Fits S B U V c π w t) (p : 0 ≤ V) (l : c ≤ c') : Fits S B U V c' π w t := by
  have := π.isLabel.nonneg
  exact ⟨adds_mono h.1 (.of_le (by gcongr)), fun i j => zero_mono (h.2 i j) (.of_le (by gcongr)), zero_mono h.3 (.of_le (by gcongr))⟩

theorem far_fits {π : Patch Y k Λ} {w K} (h : π.Admits w S K) (u : U ∈ Y.Div) (v : V ∈ Y.Div) (pV : 0 ≤ V) (pos : 0 ≤ c)
    (l : ∀ p, 0 < S p → 0 < π.e p → w (π.label p) ≠ 0 → U p ≤ c * (π.e p + π.main p + V p)) : Fits S B U V c π w (far S π w) :=
  have := π.isLabel.div
  ⟨adds_all (far_piecewise h).1, fun i j => zero_mono (far_cycle h i j) (.of_le (inf_le_right.trans (sub_le_self _ (smul_nonneg pos pV)))),
    far_main h (by divisor) pos fun p s _ q z => by dsimp; linarith [l p s q z]⟩

theorem cancel [Fintype ι] {π : ι → Patch Y k Λ} {w : ι → Weight Λ} {t : ι → Rule P} {r : ι → ℝ} (dS : S ∈ Y.Div) (dB : B ∈ Y.Div) (dU : U ∈ Y.Div)
    (dV : V ∈ Y.Div) (pV : ∀ p, 0 ≤ V p) (one : 1 ≤ c) (fits : ∀ α, Fits S B U V c (π α) (w α) (t α))
    (sum : ∀ β p, 0 < S p → c * V p < (π β).e p → ∑ α with 0 < (π α).e p, r α * w α ((π α).label p) = 0 ∧
      ∀ α, 0 < (π α).e p → w α ((π α).label p) ≠ 0 → (π β).e p ≤ c * (π α).e p)
    (left : ∀ α β i j, X ((π α).a i) - X ((π β).a j) ∈ Y.null (((π α).e - (π α).a i) ⊓ ((π β).e - (π β).a j)))
    (right : ∀ α β i j, X ((π α).b i) - X ((π β).b j) ∈ Y.null (((π α).e - (π α).b i) ⊓ ((π β).e - (π β).b j))) :
    ∑ α, r α • t α ∈ zero Y S (B ⊓ (U - (128 * c ^ 3) • V)) := by
  classical
  obtain _ | ⟨⟨α₀⟩⟩ := isEmpty_or_nonempty ι
  · simp
  have : NeZero k := ⟨by linarith [(π α₀).two_le]⟩
  have de (α) := (π α).isLabel.div; have da (α) := (π α).left.div; have db (α) := (π α).right.div
  have pe (α p) : 0 ≤ (π α).e p := (π α).isLabel.nonneg p
  have up {x : ℝ} (h : 0 ≤ x) : 0 ≤ c * x ∧ c * x ≤ c ^ 2 * x ∧ c ^ 2 * x ≤ c ^ 3 * x :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by nlinarith) h, mul_le_mul_of_nonneg_right (by nlinarith) h⟩
  obtain ⟨D, eD⟩ : ∃ D, D = B ⊓ (U - (128 * c ^ 3) • V) := ⟨_, rfl⟩
  have dD : D ∈ Y.Div := by rw [eD]; divisor
  have hD (p) : D p ≤ B p ∧ D p ≤ U p - 128 * c ^ 3 * V p := le_inf_iff.1 (congrFun eD p).le
  have hU (p) : D p ≤ U p - 2 * c * V p ∧ D p ≤ U p := by obtain ⟨_, _, _⟩ := up (pV p); constructor <;> linarith [(hD p).2]
  rw [← eD]; clear eD
  have add {F} (l : F ≤ D) : ∑ α, r α • t α ∈ adds Y S F := sum_mem fun α _ => Submodule.smul_mem _ _ <| adds_mono (fits α).1 <| .of_le fun p => by
    dsimp; linarith [l p, (hU p).1, (up (pV p)).1]
  have out {F α} (l : F ≤ D) (b : ∀ p, F p ≤ 2 * (U p - 2 * c * (π α).e p)) : r α • t α ∈ zero Y S F :=
    Submodule.smul_mem _ _ <| zero_mono (fits α).3 ⟨2, by simp, fun p _ _ => by dsimp; linarith [b p, l p, (hU p).1]⟩
  refine zero_pi dS dD (add le_rfl) (fun α (x : Bool) => bif x then (8 * c) • (π α).e - U else (2 : ℝ) • (U - (2 * c) • (π α).e))
    (by rintro α (_ | _) <;> dsimp only [cond] <;> divisor) (fun α p _ => (le_total (4 * c * (π α).e p) (U p)).elim
      (fun _ => ⟨false, by dsimp [cond]; linarith [(hU p).2]⟩) fun _ => ⟨true, by dsimp [cond]; linarith [(hU p).2]⟩) fun x G dG lG hG => ?_
  obtain n | ⟨β, hβ⟩ := forall_or_exists_not fun α => x α = false
  · exact sum_mem fun α _ => out lG (by have := hG α; rwa [n α] at this)
  replace hβ (p) : G p ≤ 8 * c * (π β).e p - U p := by have := hG β p; rwa [Bool.eq_true_of_ne_false hβ] at this
  clear hG x
  refine zero_pi dS dG (add lG) (fun α (x : Bool × Fin k × Fin k) => bif x.1 then ((64 * c ^ 2) • (π α).e - U) ⊓
      ((U - (128 * c ^ 2) • (π α).a x.2.1) ⊓ (U - (128 * c ^ 2) • (π α).b x.2.2)) else (2 : ℝ) • (U - (16 * c ^ 2) • (π α).e))
    (by rintro α ⟨_ | _, _⟩ <;> dsimp only [cond] <;> divisor) (fun α p _ => ?_) fun x F dF lF hF => ?_
  · obtain ⟨⟨i, a⟩, j, b⟩ := And.intro ((π α).left.zero p) ((π α).right.zero p)
    have := (lG p).trans (hU p).2
    obtain _ | _ := le_total (32 * c ^ 2 * (π α).e p) (U p)
    exacts [⟨(false, i, j), by dsimp [cond]; linarith⟩, ⟨(true, i, j), by simp [a, b, this]; linarith⟩]
  have l := lF.trans lG
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ α, α ∈ I ↔ (x α).1 = true := (Set.toFinite _).exists_finset
  have inn {α} (m : α ∈ I) (p) : F p ≤ 64 * c ^ 2 * (π α).e p - U p ∧ F p ≤ U p - 128 * c ^ 2 * (π α).a (x α).2.1 p ∧
      F p ≤ U p - 128 * c ^ 2 * (π α).b (x α).2.2 p := by
    have := hF α p; simp only [(hI α).1 m] at this; exact (le_inf_iff.1 this).imp_right le_inf_iff.1
  have off {α} (m : α ∉ I) (p) : F p ≤ 2 * (U p - 16 * c ^ 2 * (π α).e p) := by
    have := hF α p; simp only [Bool.eq_false_of_ne_true (mt (hI α).2 m)] at this; exact this
  have pU {p} (q : 0 < F p) : 0 < U p := q.trans_le ((l p).trans (hU p).2)
  have lt {α p y} (m : α ∈ I) (q : 0 < F p) (b : F p ≤ U p - 128 * c ^ 2 * y) : F p ≤ 128 * c ^ 2 * ((π α).e p - y) := by linarith [(inn m p).1, pU q]
  have lt' {α p y} (m : α ∈ I) (q : 0 < F p) (b) : y < (π α).e p := sub_pos.1 (pos_of_mul_pos_right (q.trans_le (lt m q b)) (by positivity))
  suffices ∑ α ∈ I, r α • (π α).form (w α) (x α).2.1 (x α).2.2 ∈ Y.null (S ⊓ F) by
    rw [← sum_add_sum_compl I]
    refine add_mem ((Submodule.sub_mem_iff_left _ (degree_zero dS dF this)).1 ?_) (sum_mem fun α m => out l fun p => by
      obtain ⟨_, _, _⟩ := up (pe α p); linarith [off (mem_compl.1 m) p])
    simp only [map_sum, map_smul, ← sum_sub_distrib, ← smul_sub]
    refine sum_mem fun α m => Submodule.smul_mem _ _ (zero_mono ((fits α).2 _ _) ⟨128 * c ^ 2, by positivity, fun p _ q => ?_⟩)
    rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
    have b := (l p).trans (hD p).1
    refine le_min (b.trans (le_mul_of_one_le_left (q.le.trans b) (by nlinarith))) ?_
    obtain ⟨_, _, _⟩ := inn m p
    change _ ≤ _ * ((π α).e p - max _ _ - c * V p)
    obtain e | e := max_choice ((π α).a (x α).2.1 p) ((π α).b (x α).2.2 p) <;> rw [e] <;> linarith [l p, (hD p).2]
  obtain rfl | ⟨γ, mγ⟩ := I.eq_empty_or_nonempty
  · simp
  have total {p} (s : 0 < S p) (q : 0 < F p) : ∑ α ∈ I, r α * w α ((π α).label p) = 0 := by
    obtain ⟨z, le⟩ := sum β p s (lt_of_mul_lt_mul_left (a := 8 * c) (by obtain ⟨_, _, _⟩ := up (pV p); linarith [hβ p, lF p, l p, (hD p).2]) (by positivity))
    refine (sum_subset (fun α m => (mem_filter_univ _).2 (((π α).left.nonneg _ p).trans_lt (lt' m q (inn m p).2.1))) fun α e m => ?_).trans z
    by_contra z
    linarith [mul_le_mul_of_nonneg_left (le α (mem_filter.1 e).2 (right_ne_zero_of_mul z)) (zero_le_one.trans one), hβ p, lF p, off m p, pU q]
  have side (a : ι → P → ℝ) (d : ∀ α, a α ∈ Y.Div) (pa : ∀ α p, 0 ≤ a α p) (la : ∀ α p, a α p ≤ (π α).e p) (b : ∀ α ∈ I, ∀ p, F p ≤ U p - 128 * c ^ 2 * a α p)
      (z : ∀ α, X (a α) - X (a γ) ∈ Y.null (((π α).e - a α) ⊓ ((π γ).e - a γ))) :
      (∀ α ∈ I, Y.cls (S ⊓ F) (a α) = Y.cls _ (a γ)) ∧ ∑ α ∈ I, algebraMap ℝ _ (r α) * Y.cls (S ⊓ F) (weigh (π α).label (w α) (a α)) = 0 := by
    have same (α) (m : α ∈ I) : Y.cls (S ⊓ F) (a α) = Y.cls _ (a γ) := toChow_eq.2 <| null_of_le (z α) (128 * c ^ 2) fun p q => by
      replace q := (lt_inf_iff.1 q).2
      rw [Pi.inf_apply (_ - _), mul_min_of_nonneg _ _ (by positivity)]
      exact inf_le_right.trans (le_min (lt m q (b α m p)) (lt mγ q (b γ mγ p)))
    have eq {α p} (m : α ∈ I) (q : 0 < (S ⊓ F) p) : (a γ ⊓ (π α).e) p = a γ p := inf_eq_left.2 (lt' m (lt_inf_iff.1 q).2 (b γ mγ p)).le
    have dx (α) := inf_div (d γ) (de α)
    have wx (α) := (π α).isLabel.weigh_div (w α) (dx α) (.of_le (le_inf (pa γ) (pe α)) inf_le_right)
    refine ⟨same, (sum_congr rfl fun α m => ?_).trans <| (cls_sum fun α => Y.Div.smul_mem (r α) (wx α)).symm.trans <|
      (cls_congr (v := 0) (fun p q => ?_)).trans cls_zero⟩
    · rw [cls_smul _ (wx α)]; congr 1
      rw [← sub_eq_zero, ← cls_sub ((π α).isLabel.weigh_div _ (d α) (.of_le (pa α) (la α))) (wx α), cls_eq_zero]
      convert null_weigh (c := 128 * c ^ 2) (D := S ⊓ F) (π α).isLabel (w α) (sub_mem (d α) (dx α)) ⟨1, zero_le_one, fun p => ?_⟩ ?_ (by nlinarith) fun p q => ?_ using 2
      · ext; simp [weigh, mul_sub]
      · rw [one_mul]; exact abs_sub_le_of_nonneg_of_le (pa α p) (la α p) (le_inf (pa γ p) (pe α p)) inf_le_right
      · rw [← cls_eq_zero, cls_sub (d α) (dx α), same α m, cls_congr (fun _ => eq m) (dx α) (d γ), sub_self]
      · exact inf_le_right.trans (by simpa using lt (y := 0) m (lt_inf_iff.1 q).2 (by simpa using (l p).trans (hU p).2))
    · rw [Pi.zero_apply, ← zero_mul (a γ p), ← total (lt_inf_iff.1 q).1 (lt_inf_iff.1 q).2, sum_mul, Finset.sum_apply]
      exact sum_congr rfl fun α m => by rw [mul_assoc, ← eq m q]; rfl
  obtain ⟨ea, za⟩ := side _ (fun α => da α (x α).2.1) (fun α => (π α).left.nonneg _) (fun α => (π α).left.le _) (fun _ m p => (inn m p).2.1) fun α => left α γ _ _
  obtain ⟨eb, zb⟩ := side _ (fun α => db α (x α).2.2) (fun α => (π α).right.nonneg _) (fun α => (π α).right.le _) (fun _ m p => (inn m p).2.2) fun α => right α γ _ _
  generalize Y.cls (S ⊓ F) ((π γ).a (x γ).2.1) = ξ at ea
  generalize Y.cls (S ⊓ F) ((π γ).b (x γ).2.2) = η at eb
  have := congrArg₂ (fun x y => x * geom (k - 1) ξ (-η) - y * (-η) ^ (k - 2)) za zb
  simp only [zero_mul, sub_self, sum_mul, ← sum_sub_distrib] at this
  rw [Space.mem_null, map_sum, ← this]
  refine sum_congr rfl fun α m => ?_
  simp only [MvPolynomial.smul_eq_C_mul, Patch.form, map_mul, map_sub, map_pow, map_neg, map_geom, mk_X, mk_C, ea α m, eb α m]
  ring

end FormsAsCovers.Summit.Hecke
