import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.LowPartRegular

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

theorem descend {x : ℕ → ℝ} {s b : ℕ} {c η : ℝ} (one : 1 ≤ c) (pos : 0 ≤ η) (step : ∀ k, s ≤ k → k ≤ b → ∀ y ≥ η, (∀ l, k < l → l ≤ b → x l ≤ y) → x k ≤ c * y) {k} (u : s ≤ k)
    (v : k ≤ b) : x k ≤ c ^ (b + 1) * η := by
  suffices ∀ n k, s ≤ k → k ≤ b → b < k + n → x k ≤ c ^ n * η from this _ k u v (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih => exact fun k u v _ => (step k u v _ (le_mul_of_one_le_left pos (one_le_pow₀ one)) fun l _ w => ih l (by omega) w (by omega)).trans_eq (by ring)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {𝔸' : Axes 𝒜 r} {M N : GrMod 𝒜 (Spaces R)} {c : G} {η : ℝ}

def weight (r : ℕ) : ℝ := 2 ^ (r + 1) * (r + 2)

theorem weight_pos (r) : 0 < weight r := by unfold weight; positivity

theorem defect_le_add_of_isoError_le (f : M ⟶ N) (l : ∀ k < r + 2, isoError (f.app (c + k • 𝔸.h)) ≤ η) : koszulHomologyLength₃ 𝔸 M c ≤ koszulHomologyLength₃ 𝔸 N c + weight r * η ∧ koszulHomologyLength₃ 𝔸 N c ≤ koszulHomologyLength₃ 𝔸 M c + weight r * η := by
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add', ← abs_sub_le_iff]
  grw [abs_koszulHomologyLength_sub_le_sum_isoError f, sum_le_card_nsmul _ _ η fun k m => l k (mem_range.1 m)]; simp [weight, mul_assoc]

theorem len_image_obj (f : M ⟶ N) (a) : len ((image f).obj a) = rank (f.app a) :=
  (rank_eq_len ((factorThruImage f).app a) ((image.ι f).app a) (GrMod.congr_app (image.fac f) a)).symm

theorem coker_step [Same 𝔸' 𝔸] {X : 𝔸'.Mod R} (φ : M ⟶ coh 0 X) (f : N ⟶ cokernel φ) (neg : ∀ k < r + 2, ∀ j < 0, X.obj.hl (c + k • 𝔸.h) j = 0) (reg : koszulHomologyLength₃ 𝔸 M c ≤ η)
    (l : ∀ k < r + 2, len (M.obj (c + k • 𝔸.h)) ≤ rank (φ.app (c + k • 𝔸.h)) + η) (next : rank (f.app (c + 𝔸.h)) ≤ η) : rank (f.app c) ≤ (r + 1 + weight r + 1) * η := by
  have := coker_earlier neg (image.ι φ) (f ≫ (cokernelImageι φ).inv)
  rw [GrMod.comp_app, GrMod.comp_app, rank_comp_mono, rank_comp_mono] at this
  grw [this, next, (defect_le_add_of_isoError_le (η := η) (factorThruImage φ) fun k m => by rw [isoError_eq, rank_of_epi, len_image_obj]; linarith [l k m]).2, reg]; linarith only

theorem mono_of_zero {X Y Z : 𝔸.Mod R} {j : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri j q) (z : Z.obj.hl c (-1) = 0) : Mono ((cohMap j).app c) :=
  (mono_iff_rank _).2 ((rank_le_src _).antisymm (by simpa [len_eq_zero z] using ker_le t c))

theorem zero_of_mono {X Y Z : 𝔸.Mod R} {j : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri j q) (_ : Mono ((cohMap j).app c)) (x : ∀ k < 0, X.obj.hl c k = 0) (y : ∀ k < 0, Y.obj.hl c k = 0) :
    ∀ k < 0, Z.obj.hl c k = 0 := fun k l => by
  obtain n | rfl := ne_or_eq k (-1)
  · exact zero₃ (FinPart.isExt_iff.1 t.isExt) (x _ (by omega)) (y k l)
  obtain ⟨d, u⟩ := t.inv; obtain ⟨e, v⟩ := u.inv
  rw [cohomologyLength_eq, ENNReal.ofReal_eq_zero, ← len_shift]
  linarith [len_tri u c, len_tri v c, rank_of_mono ((cohMap j).app c), (rank_le_src ((cohMap e).app c)).trans_eq ((len_shift _).trans (len_eq_zero (y _ l)))]

theorem exists_part {X Y Z : 𝔸.Mod R} {j : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri j q) (v : M ⟶ coh 0 Y) : ∃ (M' : _) (i : M' ⟶ M) (u : M' ⟶ coh 0 X), i ≫ v = u ≫ cohMap j ∧
    ∀ c, Z.obj.hl c (-1) = 0 → v.app c ≫ (cohMap q).app c = 0 → IsIso (i.app c) ∧ rank (u.app c) = rank (v.app c) := by
  refine ⟨_, pullback.fst v (cohMap j), pullback.snd .., pullback.condition, fun c z e => ?_⟩
  have p : IsPullback ((pullback.fst v (cohMap j)).app c) ((pullback.snd v (cohMap j)).app c) (v.app c) ((cohMap j).app c) :=
    (IsPullback.of_hasPullback v (cohMap j)).map (GrMod.eval 𝒜 _ c)
  have := mono_of_zero t z; have := p.mono_fst_of_mono
  obtain ⟨u, e⟩ := (exact_tri t c).lift' _ e
  have := epi_of_epi_fac (p.lift_fst (𝟙 _) u ((Category.id_comp _).trans e.symm))
  exact ⟨isIso_of_mono_of_epi _, by rw [← rank_comp_mono _ ((cohMap j).app c), ← p.w, rank_epi_comp]⟩

theorem exists_near (r : ℕ) [NeZero r] {p : ℕ} (one : 1 ≤ p) : ∃ b ≥ p, ∃ q, ∃ C ≥ 1, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸], IsAmple i.A 𝔸.h →
    ∀ {X : i.𝔸.Mod i.c.R} {K} (φ : K ⟶ coh 0 X), Clean i.A (q • 𝔸.h) 0 X.obj → ∃ (O : _) (j : O ⟶ X), Clean i.A (p • 𝔸.h) 0 O.obj ∧ Clean i.A (p • 𝔸.h) 0 (cone j).obj ∧
      (∀ c, p • 𝔸.h - c ∈ i.A.nef → φ.app c ≫ (cohMap (toCone j)).app c = 0) ∧ (cohMap j).app (b • 𝔸.h) ≫ cokernel.π (φ.app _) = 0 ∧
      ∀ η, (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 K (n • 𝔸.h) ≤ η ∧ len (K.obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + η) →
        ∀ n ∈ Icc 1 p, irreg O (n • 𝔸.h) ≤ C * η ∧ len ((coh 0 O).obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + C * η := by
  obtain ⟨p₁, clean₁⟩ := exists_clean r ((r + 2) * p)
  obtain ⟨q, C, C0, low⟩ := exists_low r (p + p₁)
  obtain ⟨a, ha⟩ : ∃ a, a = p + p₁ + q + r + 2 := ⟨_, rfl⟩
  obtain ⟨p₂, clean₂⟩ := exists_clean r ((r + 2) * a)
  obtain ⟨b, hb, hull⟩ := exists_hull r (Nat.le_add_right a p₂)
  have w := weight_pos r
  obtain ⟨D, hD⟩ : ∃ D, (r + 1 + weight r + 1) ^ (b + 1) = D := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ by positivity
  have pp : p ≤ (r + 2) * p := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b, by omega, (r + 2) * b + b + r + 2, max 1 (max D (C * (1 + weight r * (1 + D)))), le_max_left .., fun i 𝔸 _ ample X K φ x => ?_⟩
  have nef := ample.nef
  obtain ⟨O', j', o, mono, first, last⟩ := hull i ample φ (x.mono (by rw [smul_smul]; exact nef_sub nef))
  have neg n (l : n ≤ a + p₂) := zero_of_mono (tri_cone j') (mono n l) (o (nef_sub nef l)) (x (nef_sub nef))
  have inside n (l : n ≤ a) := (mul_smul (r + 2) a 𝔸.h ▸ clean₂ i ample fun n m => neg n (by rw [mem_Icc] at m; omega)).zero_earlier ample (by omega)
    (φ ≫ cohMap (toCone j')) (nef_sub nef le_rfl) first (nef_sub nef l)
  obtain ⟨O, W, j, _, t, zero, small⟩ := low i 𝔸 ample (o.mono (nef_sub nef))
  have neg₁ n (l : n ≤ p + p₁) k (m : k < 0) := zero₁ (FinPart.isExt_iff.1 t.isExt) (o (nef_sub (m := n) nef) k m) (zero n l _ (by omega))
  have c₁ := clean₁ i ample fun n m => neg₁ n (by rw [mem_Icc] at m; omega)
  have c₂ := clean₁ i ample fun n m k l => have m := mem_Icc.1 m
    zero₂ (FinPart.isExt_iff.1 ((ext_comp (rfl : j ≫ j' = _)).iso₁ t.coneIso)) (zero n (by omega) k (by omega)) (neg n (by omega) k l)
  have : Epi ((cohMap j).app (p • 𝔸.h)) := (exact_tri t _).epi_f ((len_eq_zero_iff.1 (len_eq_zero (zero p (by omega) 0 one_pos))).eq_of_tgt ..)
  refine ⟨O, j ≫ j', c₁.mono (nef_sub nef), c₂.mono (nef_sub nef), fun c => (mul_smul (r + 2) p 𝔸.h ▸ c₂).zero_earlier ample one (φ ≫ cohMap (toCone _)) (nef_sub nef le_rfl)
    (zero_of_onto j (inside p (by omega))), by simp [last], fun η reg => ?_⟩
  replace reg n (u : 1 ≤ n) (v : n ≤ b + r + 2) := reg n (mem_Icc.2 ⟨u, by omega⟩)
  have pos := koszulHomologyLength_nonneg₂.trans (reg 1 le_rfl (by omega)).1
  have coker n (u : 1 ≤ n) (v : n ≤ a) : len ((coh 0 O').obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + D * η := by
    have one : 1 ≤ r + 1 + weight r + 1 := le_add_of_nonneg_left (by positivity)
    have k := descend (x := fun n => rank ((cohMap j' ≫ cokernel.π φ).app (n • 𝔸.h))) (b := b) one pos (fun n u v y l ih => by
      obtain rfl | v := v.eq_or_lt
      · rw [GrMod.comp_app, ← cokernel.π_desc (φ.app _) ((cokernel.π φ).app (n • 𝔸.h)) (GrMod.congr_app (cokernel.condition φ) _), reassoc_of% last, zero_comp, RamanujanBound.rank_zero]
        exact mul_nonneg (by positivity) (pos.trans l)
      exact coker_step φ _ (fun k _ => x (by rw [← add_smul]; exact nef_sub nef)) ((reg n u (by omega)).1.trans l)
        (fun k _ => by grw [← add_smul, (reg _ (by omega) (by omega)).2, l]) (succ_nsmul 𝔸.h n ▸ ih _ n.lt_succ_self v)) u (by omega)
    have := mono n (by omega)
    rw [hD, GrMod.comp_app] at k
    linarith only [k, rank_sylvester ((cohMap j').app (n • 𝔸.h)) ((cokernel.π φ).app _), rank_cokernel φ (n • 𝔸.h), rank_of_mono ((cohMap j').app (n • 𝔸.h))]
  obtain ⟨K', ι, ψ, -, part⟩ := exists_part (tri_cone j') φ
  replace part n l := part _ (neg n (by omega) _ (by simp)) (inside n l)
  intro n m
  have l := mem_Icc.1 m
  constructor
  · grw [irreg_eq, side_eq_zero (J := .Iio 0) (neg₁ n (by omega)), small (η + weight r * 0 + weight r * (η + D * η)) (fun n m => ?_) n (mem_Icc.2 (by omega)),
      ← le_max_right, ← le_max_right]
    · linarith only
    rw [mem_Icc] at m
    grw [(defect_le_add_of_isoError_le (η := η + D * η) ψ fun k _ => ?_).2, (defect_le_add_of_isoError_le (η := 0) ι fun k _ => ?_).1, (reg n m.1 (by omega)).1]
    all_goals rw [← add_smul]; obtain ⟨_, e⟩ := part (n + k) (by omega)
    · exact (isoError_of_isIso _).le
    · rw [isoError_eq, e, len_congr (asIso (ι.app ((n + k) • 𝔸.h)))]; linarith only [coker (n + k) (by omega) (by omega), (reg (n + k) (by omega) (by omega)).2]
  have := mono_of_zero t (zero n (by omega) _ (by simp))
  grw [len_le_of_mono ((cohMap j).app (n • 𝔸.h)), coker n l.1 (by omega), ← le_max_right, ← le_max_left]

theorem exists_convex (r K : ℕ) [NeZero r] : ∃ p, ∃ C ≥ 1, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸], IsAmple i.A 𝔸.h → ∀ {X : i.𝔸.Mod i.c.R} {M c η} (φ : M ⟶ coh 0 X),
    Clean i.A (p • 𝔸.h) 0 X.obj → c ∈ i.A.nef → K • 𝔸.h - c ∈ i.A.nef → (∀ n ∈ Icc 1 p, irreg X (n • 𝔸.h) ≤ η ∧ len ((coh 0 X).obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + η) →
    (∀ n ≤ p, koszulHomologyLength₃ 𝔸 M (c + n • 𝔸.h) ≤ η ∧ len (M.obj (c + n • 𝔸.h)) ≤ rank (φ.app (c + n • 𝔸.h)) + η) → irreg X c ≤ C * η ∧ len ((coh 0 X).obj c) ≤ rank (φ.app c) + C * η := by
  obtain ⟨q, mumford⟩ := exists_mumford r
  obtain ⟨n, hn⟩ : ∃ n, n = q + r * (K + 1) + (r + 2) := ⟨_, rfl⟩
  obtain ⟨C, C1, mumford⟩ := mumford (n + K + 1)
  have w := weight_pos r
  have one₁ : 1 ≤ r + 1 + weight r + 1 := le_add_of_nonneg_left (by positivity)
  have one₂ : (1 : ℝ) ≤ 2 ^ (r + 1) + 1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨D, hD⟩ : ∃ D, (r + 1 + weight r + 1) ^ (n + 1 + 1) * (r + weight r * C + 1) = D := ⟨_, rfl⟩
  refine ⟨n + K + r + 4, max 1 (max D ((2 ^ (r + 1) + 1) ^ (q + r + 1 + 1) * max C (1 + weight r * (1 + D)))), le_max_left .., fun i 𝔸 _ ample X M c η φ x u v ray reg => ?_⟩
  have nef := ample.nef
  have pos := koszulHomologyLength_nonneg₂.trans (reg 0 (by omega)).1
  have le {k p} (l : K + k ≤ p) : p • 𝔸.h - (c + k • 𝔸.h) ∈ i.A.nef := by convert add_mem v (nef_sub nef l) using 1; module
  have mid {a} (u : a - q • 𝔸.h ∈ i.A.nef) (v : (n + K + 1) • 𝔸.h - a ∈ i.A.nef) : irreg X a ≤ C * η := by
    rw [irreg_eq, side_eq_zero (J := .Iio 0) (x (nef_trans (nef_sub nef) v)), zero_add]
    exact mumford i ample (fun k m => pos_le_irreg.trans (ray k (Icc_subset_Icc_right (by omega) m)).1) u v
  have top : rank ((cokernel.π φ).app (c + (n + 1) • 𝔸.h)) ≤ (r + weight r * C + 1) * η := by
    have := rank_app_le_mul_add_koszulHomologyLength (𝔸 := (ample.add u).axes) (c := n • 𝔸.h - r • (𝔸.h + c)) (cokernel.π φ)
    rw [IsAmple.axes_h, sub_add_cancel, show n • 𝔸.h - r • (𝔸.h + c) + (r + 1) • (𝔸.h + c) = c + (n + 1) • 𝔸.h by module] at this
    grw [this, rank_cokernel, (ray n (mem_Icc.2 (by omega))).2, defect_coh_le_of_irreg_le (η := C * η) fun k l => mid ?_ ?_, ← weight]
    · linarith only
    · convert add_mem (add_mem (nsmul_mem v r) (nsmul_mem nef (r + 2))) (nsmul_mem (add_mem nef u) k) using 1; rw [IsAmple.axes_h, hn]; module
    · convert add_mem v (nef_sub (m := k) (n := r + 1) (add_mem nef u)) using 1; rw [IsAmple.axes_h]; module
  have coker k (l : k ≤ n + 1) : len ((coh 0 X).obj (c + k • 𝔸.h)) - rank (φ.app (c + k • 𝔸.h)) ≤ D * η := by
    rw [← rank_cokernel, ← hD, mul_assoc]
    refine descend (x := fun k => rank ((cokernel.π φ).app (c + k • 𝔸.h))) one₁ (by positivity) (fun k _ l y big ih => ?_) k.zero_le l
    have small := (le_mul_of_one_le_left pos (le_add_of_nonneg_left (by positivity))).trans big
    obtain rfl | l := l.eq_or_lt
    · exact (top.trans big).trans (le_mul_of_one_le_left (pos.trans small) one₁)
    exact coker_step φ _ (fun _ _ => x (by rw [add_assoc c, ← add_smul]; exact le (by omega))) ((reg k (by omega)).1.trans small)
      (fun _ _ => by grw [add_assoc c, ← add_smul, (reg _ (by omega)).2, small]) (by rw [add_assoc c, ← succ_nsmul]; exact ih _ k.lt_succ_self l)
  refine ⟨?_, by have := coker 0 (by omega); rw [zero_smul, add_zero] at this; grw [← le_max_right, ← le_max_left]; linarith only [this]⟩
  grw [← le_max_right, ← le_max_right D, mul_assoc]
  refine le_of_eq_of_le (by simp) (descend (x := fun k => irreg X (c + k • 𝔸.h)) one₂ (by positivity) (fun k _ l y big ih => ?_) le_rfl (Nat.zero_le _))
  have y0 : 0 ≤ y := le_trans (by positivity) big
  obtain m | m := le_or_gt q k
  · grw [mid (by rw [add_sub_assoc]; exact add_mem u (nef_sub nef)) (le (by omega)), le_max_left C (1 + weight r * (1 + D)), big.le]
    exact le_mul_of_one_le_left y0 one₂
  grw [irreg_le_defect_coh_add (𝔸 := 𝔸) (η := y) (fun _ _ => x (by rw [add_assoc c, ← add_smul]; exact le (by omega))) fun j m => by
    rw [mem_Icc] at m; rw [add_assoc c, ← add_smul]; exact ih _ (by omega) (by omega),
    (defect_le_add_of_isoError_le (η := η + D * η) φ fun j _ => by
      rw [add_assoc c, ← add_smul, isoError_eq]; linarith only [coker (k + j) (by omega), (reg (k + j) (by omega)).2]).2, (reg k (by omega)).1]
  linarith only [(mul_le_mul_of_nonneg_right (le_max_right C (1 + weight r * (1 + D))) pos).trans big]

end FormsAsCovers.Summit.Robustness.Ranks
