import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss.Upper
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset RankTwoForms RankTwoForms.ValuedField

variable {F K : Lin} [Tensor F] [Tensor K] {T : Set Site} {g : ℕ → Equiv.Perm Site} {N A Y : F.Sub Unit} {n j : ℕ} {q θ : ℝ}

variable (g N Y) in
def words : ℕ → ℕ → F.Sub Unit
  | _, 0 => ⊥
  | 0, _ + 1 => ⊤
  | n + 1, j + 1 => perm (g n) Y ⊓ words n (j + 1) ⊔ perm (g n) N ⊓ words n j

abbrev all (g : ℕ → Equiv.Perm Site) (N : F.Sub Unit) (n : ℕ) := (range n).inf fun i => perm (g i) N

abbrev any (g : ℕ → Equiv.Perm Site) (A : F.Sub Unit) (n : ℕ) := (range n).sup fun i => perm (g i) A

theorem all_succ : all g N (n + 1) = perm (g n) N ⊓ all g N n := by rw [all, range_add_one, inf_insert]

theorem any_succ : any g A (n + 1) = perm (g n) A ⊔ any g A n := by rw [any, range_add_one, sup_insert]

theorem words_mem (P : Class F) (h : ∀ i < n, P (perm (g i) N) ∧ P (perm (g i) Y)) : P (words g N Y n j) := by
  fun_induction words g N Y n j with
  | case1 => exact P.bot
  | case2 => exact P.top
  | case3 n j a b =>
    have k (i) (l : i < n) := h i (by omega)
    exact P.sup (P.inf (h n (by simp)).2 (a k)) (P.inf (h n (by simp)).1 (b k))

theorem words_le (l : Y ≤ N) : words g N Y n j ≤ all g N n := by
  fun_induction words g N Y n j with
  | case1 => exact bot_le
  | case2 => exact le_rfl
  | case3 n j a b => rw [all_succ]; exact sup_le (inf_le_inf ((perm _).mono l) a) (inf_le_inf_left _ b)

theorem map_words (e : SitedFieldEmbedding F K) : e (words g N Y n j) = words g (e N) (e Y) n j := by
  fun_induction words g N Y n j <;> simp [words, *]

theorem excess_inf_sup_eq_mul_words {N' A' : F.Sub Unit} (n : On T N) (a : On T A) (n' : On Tᶜ N') (a' : On Tᶜ A') : exc (N ⊓ N') (A ⊔ A') = exc N A * exc N' A' := by
  simpa using congrArg Sys.rank (sys_mul n a n' a').symm

theorem len_lat_twist [ValuedField F] (t : 0 < θ) (l : Y ≤ N) : len (lat Y) (twist θ (lat N ⊔ sub A)) = θ * excMod θ Y (N ⊓ A) := by
  have h (Z : F.Mod Unit) : len (lat Y) Z = len (lat Y) (Z ⊓ sub N) := (len_inf_of_le (lat_le_sub_iff.2 l)).symm
  rw [mul_excMod, h, h (sub _ ⊔ _), (twist _).map_sup, twist_sub, twist_lat, sup_inf_assoc_of_le _ inf_le_left, sub.map_inf, sup_inf_assoc_of_le _ inf_le_left]
  congr 1; ac_rfl

variable (c : Copies ∅ T g)
include c

theorem off (o : On T N) {i} (l : i < n) : On (g n '' T)ᶜ (perm (g i) N) := On.mono (On.image o _) (c.pairwise l.ne).subset_compl_right

theorem off_all (o : On T N) : On (g n '' T)ᶜ (all g N n) := Class.finsetInf _ fun _ m => off c o (mem_range.1 m)

theorem off_any (o : On T A) : On (g n '' T)ᶜ (any g A n) := Class.finsetSup _ fun _ m => off c o (mem_range.1 m)

theorem off_words (o : On T N) (y : On T Y) (n j) : On (g n '' T)ᶜ (words g N Y n j) := words_mem _ fun _ l => ⟨off c o l, off c y l⟩

theorem sys_all (o : On T N) (a : On T A) : sys (all g N n) (any g A n) = sys N A ^ n := by
  induction n with
  | zero => rfl
  | succ n h => rw [all_succ, any_succ, ← sys_mul (On.image o _) (On.image a _) (off_all c o) (off_any c a), h, sys_perm, pow_succ']

theorem excess_all_any_eq_pow (o : On T N) (a : On T A) : exc (all g N n) (any g A n) = exc N A ^ n := by simpa using congrArg Sys.rank (sys_all c o a (n := n))

theorem point_all (x : Galois.Point F K) (o : On T N) : x (all g N n) = all g (x N) n := by
  induction n with
  | zero => simp [all]
  | succ n h => have := off_all c o (n := n); have := On.image o (g n); rw [all_succ, all_succ, x.map_inf_of_indep (by sites), h, x.map_perm]

theorem point_any (x : Galois.Point F K) (o : On T A) : x (any g A n) = any g (x A) n := by
  induction n with
  | zero => simp [any]
  | succ n h => have := off_any c o (n := n); have := On.image o (g n); rw [any_succ, any_succ, x.map_sup_of_indep (by sites), h, x.map_perm]

theorem point_kernel (x : Galois.Point F K) (o : On T N) (a : On T A) : x (all g N n ⊓ any g A n) = all g (x N) n ⊓ any g (x (N ⊓ A)) n := by
  have b : On T (N ⊓ A) := Class.inf _ o a
  have h₁ := excess_all_any_eq_pow c o a (n := n)
  have h₂ := excess_all_any_eq_pow c o b (n := n)
  have h₃ := excess_all_any_eq_pow c (x.on o) (x.on b) (n := n)
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_left_idem, inf_eq_right.2 (x.mono (inf_le_left (b := A))), x.rk_eq] at h₁ h₂ h₃
  have e : all g N n ⊓ any g (N ⊓ A) n = all g N n ⊓ any g A n :=
    eq_of_le_of_rk_le (inf_le_inf_left _ (sup_mono_fun fun _ _ => (perm _).mono inf_le_right)) (by linarith)
  rw [← point_all c x o, ← point_any c x b] at h₃ ⊢
  rw [← e]
  exact eq_of_le_of_rk_le (le_inf (x.mono inf_le_left) (x.mono inf_le_right)) (by rw [x.rk_eq] at h₃ ⊢; linarith)

theorem chernoff_le_excess_words (o : On T N) (a : On T A) (y : On T Y) (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : (1 - q) * exc N A ≤ exc Y A) :
    exc N A ^ n * (1 - (1 + q) ^ n / 2 ^ j) ≤ exc (words g N Y n j) (any g A n) := by
  have r := exc_nonneg N A
  fun_induction words g N Y n j with
  | case1 n => exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using one_le_pow₀ (by linarith))).trans (exc_nonneg ..)
  | case2 j => simp [any]
  | case3 n j h₁ h₀ =>
    have w := off_words c o y n
    have exc_sup_left (a b c : F.Sub Unit) : exc (a ⊔ b) c = exc a (b ⊔ c) + exc b c := by simp [exc, sup_assoc]
    rw [any_succ, exc_sup_left, excess_inf_sup_eq_mul_words (On.image o _) (On.image a _) (w j) (off_any c a)]
    grw [← excess_mono₃ le_rfl (show perm (g n) N ⊓ words g N Y n j ⊔ (perm (g n) A ⊔ any g A n) ≤ perm (g n) A ⊔ (words g N Y n j ⊔ any g A n) by order)]
    rw [excess_inf_sup_eq_mul_words (On.image y _) (On.image a _) (w _) (Class.sup _ (w j) (off_any c a))]
    have s := (excess_mono₃ le_sup_left le_rfl).trans_eq (exc_sup_left (words g N Y n (j + 1)) (words g N Y n j) (any g A n))
    have p := mul_nonneg (sub_nonneg.2 q1) r
    simp only [Emb.excess_hom_eq, Nat.succ_eq_add_one]
    linear_combination mul_le_mul_of_nonneg_left (h₁.trans s) p + mul_le_mul_of_nonneg_left h₀ (mul_nonneg q0 r) +
      mul_le_mul_of_nonneg_right h (exc_nonneg (words g N Y n (j + 1)) (words g N Y n j ⊔ any g A n))

variable [ValuedField K] {e : SitedFieldEmbedding F K} (flat : ∀ X Y : F.Sub Unit, red (e (X ⊔ Y)) = red (e X) ⊔ red (e Y)) (o : On T N) (y : On T Y) (t : 0 < θ)
include flat o y t

theorem twist_words_le : twist (j * θ) (lat (e (words g N Y n j))) ≤ ∏ i ∈ range n, move (g i) (lat (e Y) ⊔ twist θ (lat (e N))) := by
  fun_induction words g N Y n j with
  | case1 n => simp
  | case2 j => simp only [e.map_top, lat_top, twist_ball, range_zero, prod_empty, one_eq_ball]; gcongr; positivity
  | case3 n j h₁ h₀ =>
    have := e.on (off_words c o y n j)
    have := e.on (off_words c o y n (j + 1))
    have := On.image (e.on o) (g n)
    have := On.image (e.on y) (g n)
    have : Lies (g n '' T)ᶜ (∏ i ∈ range n, move (g i) (lat (e Y) ⊔ twist θ (lat (e N)))) := Lies.finsetProd fun i m => by
      have := off c (e.on o) (mem_range.1 m); have := off c (e.on y) (mem_range.1 m); simp; sites
    rw [prod_range_succ_comm, e.map_sup, lat_sup (by rw [← e.map_sup, flat]), (twist _).map_sup]
    generalize ∏ i ∈ range n, move (g i) (lat (e Y) ⊔ twist θ (lat (e N))) = P at *
    rw [e.map_inf, e.map_inf, e.map_perm, e.map_perm, ← lat_mul_lat, ← lat_mul_lat,
      show move (g n) (lat (e Y) ⊔ twist θ (lat (e N))) = lat (perm (g n) (e Y)) ⊔ twist θ (lat (perm (g n) (e N))) by simp]
    refine sup_le (.trans ?_ (mul_le_mul_of_apart le_sup_left h₁)) (.trans ?_ (mul_le_mul_of_apart le_sup_right h₀)) <;> simp [add_mul]

theorem excMod_words_le {A : K.Sub Unit} {τ : ℝ} (a : On T A) (l : Y ≤ N) (i : A ≤ e N) (r : 0 < exc (e N) A)
    (h : excMod θ (e Y) A ≤ q * exc (e N) A) (p : 0 < τ) (room : τ + j * θ ≤ n * ((1 - q) * θ)) :
    τ * excMod τ (e (words g N Y n j)) (all g (e N) n ⊓ any g A n) ≤ exc (e N) A ^ n * √(n * (θ ^ 2 / 4)) := by
  have := e.on o; have := e.on y
  have u : lat (e Y) ⊔ twist θ (lat (e N)) ≤ lat (e N) := sup_le (lat_mono (e.mono l)) (by simpa using twist_le_twist t.le (le_refl (lat (e N))))
  have C := concentrated_power (A := A) (H := θ) c (range n) (le_sup_of_le_left u) (by order)
  have mean : (1 - q) * θ ≤ expMean (lat (e N) ⊔ sub A) (lat (e Y) ⊔ twist θ (lat (e N)) ⊔ sub A) := by
    have k := len_eq_of_le_left (le_sup_of_le_left (b := sub A) (lat_mono (e.mono l))) (twist θ (lat (e N) ⊔ sub A))
    rw [len_lat_twist t (e.mono l), inf_eq_right.2 i, len_twist_eq_fibreRank _ t.le, lat_sup_sub, (twist _).map_sup, twist_sub, ← sup_assoc] at k
    rw [expMean, vol_of_ge (sup_le_sup_right u _), lat_sup_sub, le_div_iff₀ r]
    nlinarith
  have k := C.len_twist_le
  have w := C.comm
  rw [show ∏ i ∈ range n, move (g i) (lat (e N)) = lat (all g (e N) n) by simp only [move_lat]; exact finsetProd_lat] at k w
  rw [lat_sup_sub, excess_all_any_eq_pow c (e.on o) a, card_range] at k
  have l := (map_words e).trans_le (words_le (g := g) (n := n) (j := j) (e.mono l))
  have : lat (e (words g N Y n j)) ≲ lat (all g (e N) n) ⊔ sub (any g A n) := .of_le (le_sup_of_le_left (lat_mono l))
  rw [← len_lat_twist p l, ← len_twist (j * θ) (lat _) (twist τ _) (by within), twist_twist]
  exact (len_mono (le_sup_of_le_left (twist_words_le c flat o y t)) (twist_le_twist (by grw [← mean]; linarith) le_rfl)).trans k

end SteinbergRankThree.Gauss.Upper
