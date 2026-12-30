import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Maps
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GeneralSubmodules
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ m : Type} [Finite ι] [Finite κ] [Finite m] {S U : Set Site} {θ r ε : ℝ} {M M' N N' : K.Mod ι}
  {A B : K.Sub ι} {Q : K.Sub Unit}

theorem mem_right_sup {x} (h : x ∈ N) : x ∈ M ⊔ N := (le_sup_right : N ≤ M ⊔ N) h
theorem excess_sup_self₆ : exc (A ⊔ B) B = exc A B := by simp [exc]
theorem mean_const (w : Weight P) [w.IsMean] (c : ℝ) : (w fun _ => c) = c := by simp

def dep (θ : ℝ) (M N : K.Mod ι) : ℝ := len (M ⊓ ball 0) (ball θ ⊔ N)

theorem dep_eq (h : M ≤ ball 0) (N) : dep θ M N = len M (ball θ ⊔ N) := by rw [dep, inf_eq_left.2 h]
theorem dep_nonneg (θ) (M N : K.Mod ι) : 0 ≤ dep θ M N := len_nonneg ..
@[gcongr] theorem dep_mono (h : M ≤ M') (k : N' ≤ N) : dep θ M N ≤ dep θ M' N' := by unfold dep; gcongr
theorem dep_of_le (h : M ⊓ ball 0 ≤ ball θ ⊔ N) : dep θ M N = 0 := len_of_le h
@[simp] theorem dep_top : dep θ ⊤ N = dep θ (ball 0) N := by simp [dep]
@[simp] theorem dep_inf_ball : dep θ (M ⊓ ball 0) N = dep θ M N := by simp [dep]
@[simp] theorem dep_sup_ball : dep θ M (ball θ ⊔ N) = dep θ M N := by simp [dep]

theorem dep_ball_sup (p : 0 ≤ θ) : dep θ (ball θ ⊔ M) N = dep θ M N := by
  rw [dep, sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm, len_sup_of_le le_sup_left, dep]

theorem dep_move (g) (M N : K.Mod ι) : dep θ (move g M) (move g N) = dep θ M N := by
  rw [dep, dep, ← len_move g (M ⊓ _)]; simp

theorem dep_le_card (p : 0 ≤ θ) (M N : K.Mod ι) : dep θ M N ≤ θ * Nat.card ι :=
  len_le_mul_card p (le_sup_of_le_left (by simp))

@[fun_prop] theorem bdd_dep (θ) (M N : P → K.Mod ι) : Bdd fun y => dep θ (M y) (N y) :=
  .of_le (g := fun _ => len (ball 0 : K.Mod ι) (ball θ)) (fun _ => dep_nonneg ..) fun _ => len_mono inf_le_right le_sup_left

theorem dep_split (l : M' ≤ M) (i : M' ≤ ball 0) (N) : dep θ M N = dep θ M (M' ⊔ N) + dep θ M' N := by
  rw [dep_eq i, dep, dep, len_eq_of_le_left (le_inf l i) _, sup_left_comm]

theorem dep_le_of_le (h : M ≤ M' ⊔ (ball θ ⊔ N)) (i : M' ≤ ball 0) : dep θ M N ≤ dep θ M' N := by
  rw [dep_eq i, ← len_sup M']; exact len_mono_left (inf_le_of_left_le h) _

theorem dep_right (M N : K.Mod ι) : dep θ (M.right κ) (N.right κ) = Nat.card κ * dep θ M N := by
  rw [dep, dep, ← len_right _ _, right_sup, right_inf, ball_right, ball_right]

theorem dep_inf (M N N' : K.Mod ι) : dep θ M ((ball θ ⊔ N) ⊓ (ball θ ⊔ N')) = dep θ M N + dep θ (M ⊓ (ball θ ⊔ N)) N' := by
  rw [dep, sup_eq_right.2 (by simp), len_inf_eq _ _ _, inf_right_comm]; rfl

theorem dep_triangle (p : 0 ≤ θ) (M M' N : K.Mod ι) : dep θ M N ≤ dep θ M M' + dep θ M' N := by
  have l : ball θ ≤ (ball θ ⊔ M') ⊓ ball 0 := le_inf le_sup_left (ball_le_ball p)
  rw [← dep_ball_sup (M := M') p]
  refine (len_triangle _ ((ball θ ⊔ M') ⊓ ball 0) _).trans ?_
  rw [len_inf_of_le inf_le_right]; rfl

theorem dep_sub_le (p : 0 ≤ θ) (M : K.Mod ι) (A B) : dep θ M (sub A) ≤ dep θ M (sub B) + θ * exc B A := len_sub_le _ _ _ _ p (by simp)

theorem dep_ball (p : 0 ≤ θ) (A : K.Sub ι) : dep θ (ball 0) (sub A) = θ * exc ⊤ A := by
  have := len_split (sub A) (ball_le_ball p)
  rw [inf_comm, ← lat, len_lat_ball _ p, len_ball_ball p] at this
  rw [dep_eq le_rfl, excess_of_ge₂ le_top, rk_top]; linarith

theorem dep_le (p : 0 ≤ θ) (M : K.Mod ι) (A) : dep θ M (sub A) ≤ θ * exc ⊤ A := by grw [le_top (a := M), dep_top, dep_ball p]

theorem dep_core (p : 0 ≤ θ) (h : sub A ≤ N) (k : sub A ≤ N') (M) : dep θ M N' + dep θ (ball 0) N ≤ dep θ M N + θ * exc ⊤ A := by
  grw [← k, ← dep_ball p, dep_eq le_rfl, dep_eq le_rfl, dep, dep]
  linarith [len_le_add_lost (inf_le_right : M ⊓ ball 0 ≤ _) (sup_le_sup_left h (ball θ))]

theorem dep_act {f : K.Map ι κ} (h : f.act (ball 0) ≤ ball 0) (i : M ≤ ball 0) (N) : dep θ (f.act M) N = dep θ M (f.submodulePreimage (ball θ ⊔ N)) := by
  have j := (act_mono f i).trans h
  rw [dep_eq i, dep_eq j, len_image _ _ _, sup_eq_right.2 (act_le_iff.1 (le_sup_of_le_left (act_ball_le h θ)))]

def gap (θ : ℝ) (M N : K.Mod ι) : ℝ := dep θ M N + dep θ N M

@[fun_prop] theorem bdd_gap (θ) (M N : P → K.Mod ι) : Bdd fun y => gap θ (M y) (N y) := by unfold gap; fun_prop

theorem gap_triangle (p : 0 ≤ θ) (M M' N : K.Mod ι) : gap θ M N ≤ gap θ M M' + gap θ M' N := by
  unfold gap; linarith [dep_triangle p M M' N, dep_triangle p N M' M]

theorem gap_ball (p : 0 ≤ θ) : gap θ (ball θ ⊔ M) N = gap θ M N ∧ gap θ M (ball θ ⊔ N) = gap θ M N := by simp [gap, dep_ball_sup p]

theorem gap_comap (f : Mat κ ι) (a : ball θ ≤ M) (b : ball θ ≤ N) : gap θ (M.comap f) (N.comap f) ≤ gap θ M N := by
  have k (M) {N} (b : ball θ ≤ N) : dep θ (Lin.Sub.comap f M) (Lin.Sub.comap f N) ≤ dep (K := K) θ M N := by
    have := dep_act (θ := θ) (f := .ofMat f) (by simp) (inf_le_right (a := M.comap f)) N
    rw [dep_inf_ball, show (Lin.Map.ofMat f).submodulePreimage (ball θ ⊔ N) = N.comap f by simp [Lin.Map.submodulePreimage, b]] at this
    exact this ▸ dep_mono (by simpa using map_le_iff.2 (inf_le_left (a := M.comap f))) le_rfl
  exact add_le_add (k _ b) (k _ a)

theorem gap_sub (p : 0 < θ) : gap θ (sub A) (sub B) = θ * distMod θ A B := by simp only [gap, distMod, excMod, dep, lat, sup_comm]; field_simp

theorem gap_le_dist (p : 0 ≤ θ) : gap θ (sub A) (sub B) ≤ θ * dist A B := by
  have k (C D : K.Sub ι) : dep θ (sub C) (sub D) ≤ θ * exc C D := by grw [dep_sub_le p _ D C, dep_of_le (inf_le_left.trans le_sup_right), zero_add]
  rw [dist_eq_excess_add_excess, gap]; linarith [k A B, k B A]

theorem dep_inf_pow (o : On U Q) (a : Lies Uᶜ M := by sites) (b : Lies Uᶜ N := by sites) : dep θ (M ⊓ (sub Q).pow ι) N = rk Q * dep θ M N := by
  rw [dep, inf_right_comm, SteinbergRankThree.len_inf_pow (S := Uᶜ) (by sites) (by sites) (by within) (by sites), dep]

theorem dep_sup_pow (p : 0 ≤ θ) (o : On U Q) (a : Lies Uᶜ M := by sites) (b : Lies Uᶜ N := by sites) :
    dep θ M (N ⊔ (sub Q).pow ι) = exc ⊤ Q * dep θ M N := by
  have := len_split ((sub Q).pow ι) (le_sup_right : ball θ ⊔ N ≤ M ⊓ ball 0 ⊔ _)
  rw [SteinbergRankThree.len_inf_pow (S := Uᶜ) (by sites) (by sites) (by within) (by sites), len_sup, len_sup_of_le le_sup_left] at this
  rw [dep, dep, ← sup_assoc, excess_of_ge₂ le_top, rk_top]; simp only [Nat.card_unique, Nat.cast_one]; linarith

theorem dep_sup_pow_le (p : 0 ≤ θ) (o : On U Q) (M) (a : Lies Uᶜ N := by sites) (b : Lies Uᶜ N' := by sites) :
    dep θ M (N ⊔ (sub Q).pow ι) ≤ dep θ M (N' ⊔ (sub Q).pow ι) + exc ⊤ Q * dep θ N' N := by
  have x := dep_sup_pow (M := ⊤) (N := (ball θ ⊔ N') ⊓ (ball θ ⊔ N)) p o
  rw [dep_inf, top_inf_eq, dep_ball_sup p, mul_add, ← dep_sup_pow (N := N') p o] at x
  rw [← sub_eq_iff_eq_add'.2 x]; simp only [dep]
  exact (len_mono_right _ (by grw [inf_le_right, sup_assoc, sup_left_idem])).trans
    (len_le_add_lost (by simp) (by grw [inf_le_left, sup_assoc, sup_left_idem]))

theorem dep_pad_le (p : 0 ≤ θ) (o : On U Q) (M) (a : On Uᶜ A := by sites) (b : On Uᶜ B := by sites) :
    dep θ M (sub (A ⊔ Q.pow ι)) ≤ dep θ M (sub (B ⊔ Q.pow ι)) + exc ⊤ Q * dep θ (sub B) (sub A) := by
  simpa using dep_sup_pow_le (N := sub A) (N' := sub B) p o M

theorem dep_pad (p : 0 ≤ θ) (o : On U Q) (a : Lies Uᶜ M := by sites) (b : On Uᶜ A := by sites) :
    dep θ M (sub (A ⊔ Q.pow ι)) = exc ⊤ Q * dep θ M (sub A) := by simpa using dep_sup_pow (N := sub A) p o a

theorem excess_pad (i : Indep A Q := by sites) : exc ⊤ (A ⊔ Q.pow ι) = exc ⊤ Q * exc ⊤ A := by
  simp only [excess_of_ge₂ le_top, rk_sup_pow i, rk_top, Nat.card_unique, Nat.cast_one]; ring

theorem dep_pow (p : 0 ≤ θ) {I : K.Mod Unit} (a : Lies U I) (b : On Uᶜ A := by sites) : dep θ (ball 0) (I.pow ι ⊔ sub A) = exc ⊤ A * dep θ (ball 0) I := by
  have l : ball θ ⊔ I ≤ ball 0 ⊔ (ball θ ⊔ I) := le_sup_right
  have e (J : K.Mod Unit) (j : Lies U J) : J.pow ι ⊓ sub A = J • lat A := by rw [smul_lat, inf_comm]
  have s (J J' : K.Mod Unit) : (J ⊔ J').pow ι = J.pow ι ⊔ J'.pow ι := pow_sup ..
  have := len_split (sub A) (show (ball θ ⊔ I).pow ι ≤ (ball 0 ⊔ (ball θ ⊔ I)).pow ι from pow_mono l)
  rw [← len_inf_of_le (W := sub A) inf_le_right, e _ (by sites), e _ (by sites), len_smul_left _ _ _, len_pow _ _, len_sup, fibreRank_lat, s (ball 0),
    len_sup_of_le le_sup_left, s, ball_pow, ball_pow, sup_assoc] at this
  rw [dep_eq le_rfl, dep_eq le_rfl, excess_of_ge₂ le_top, rk_top]; linarith

theorem exists_general (w : Weight P) [w.IsMean] (Z : P → K.Sub ι) [w.IsMeanExchangeable Z] (p : 0 < θ) (e : 0 < ε) (s : S.Countable) (u : U.Countable) (d : Disjoint U S)
    (o : ∀ y, On S (Z y)) (l : Lies S M) (i : M ≤ ball 0) (h : ∀ y, exc ⊤ (Z y) ≤ r) :
    ∃ W ≤ M, Lies Uᶜ W ∧ frk W ≤ r ∧ (w fun y => dep θ M (W ⊔ sub (Z y))) ≤ ε := by
  obtain ⟨y⟩ := w.nonempty
  obtain ⟨W, a, b, c⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := w) (Z := Z) (R := ⊤) (U := M) (ε := ε / θ) Z s o (by simpa using i.within)
    ((exc_nonneg ..).trans (h y)) (by simp [h]; positivity)
  obtain ⟨T, t, k⟩ := exists_lies W
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint s t u d
  refine ⟨move g W, Lies.fixed l fix ▸ (move g).mono a, Lies.compl (Lies.image k g) d, ?_, ?_⟩
  · rw [fibreRank_move, eq_len, len_twist_self _ zero_le_one]; linarith
  · grw [le_div_iff₀' p, ← Weight.const_mul] at c
    refine le_trans (w.mono fun y => ?_) c
    rw [← Lies.fixed l fix, ← On.fixed (o y) fix, ← move_sub, ← Hom.map_sup, dep_move, move_sub, Lies.fixed l fix, On.fixed (o y) fix, dep_eq i]
    refine le_trans (len_mono_right _ (sup_le le_sup_right (le_sup_of_le_left ?_))) (len_sup_twist_le _ _ p.le)
    simpa using (twist θ).mono i

variable (ι) in
def wide (f : K.Map Unit m) : K.Map ι (ι × m) := (f.right ι).comp (.ofMat (.pull Prod.fst))

variable {f : K.Map Unit m}

omit [ValuedField K] in
theorem on_wide (o : On U f.graph) : On U (wide ι f).graph := (Class.HasMap.right (P := On U) o).comp (.ofMat _)

omit [ValuedField K] [Tensor K] in
theorem wide_apply (f : K.Map Unit m) (x p) : wide ι f x p = f (fun _ => x p.1) p.2 := by simp [wide]

omit [ValuedField K] [Tensor K] in
theorem wide_app (f : K.Map Unit m) (a : Mat ι κ) (x j) : (fun k => wide κ f (a.app x) (k, j)) = a.app fun i => wide ι f x (i, j) := by
  simp only [wide_apply]
  exact funext fun k => (a.app_natural (.mk' (fun v => f (fun _ => v) j) fun u v => congrFun (map_add f (fun _ => u) fun _ => v) j) x k).symm

theorem act_wide (o : On U f.graph) (l : Lies Uᶜ M := by sites) : (wide ι f).act M = M ⊡ f.act (ball 0) := by
  ext z
  rw [mem_product_comm, ← act_product f (ball 0) M l]
  simp only [mem_act, ball_product, twist_zero, mem_right]
  exact ⟨fun ⟨x, h, e⟩ => ⟨fun p => x p.2, fun _ => h, by simp [← e, wide]⟩,
    fun ⟨x, h, e⟩ => ⟨_, h (), funext fun p => by simpa [wide] using congrFun e p.swap⟩⟩

theorem wide_ball : (wide ι f).act (ball 0) = (f.act (ball 0)).right ι := by simpa using act_wide (ι := ι) (M := ball 0) (on_univ f.graph)

end SteinbergForms.Canonical.PairedFactors
