import Gln.GaussianModel.SteinbergForms.Canonical.Descent.BalancedLattice
import Gln.GaussianModel.SteinbergForms.Canonical.Jets

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths HodgeMetricFramesVote
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {U : Set Site} {θ : ℝ}

theorem mean_const {P : Type} (w : Weight P) [w.IsMean] (c : ℝ) : (w fun _ => c) = c := by simp

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {E : Filling.Divisor n}

variable (Y) in
def Valued (f : Y.Pt → K.Map ι κ) (φ : K.Map ι κ) : Prop :=
  (∀ᶠ y in Y.gauss.mean.ae, (f y).act (ball 0) ≤ ball 0) ∧ ∃ g : Matrix κ ι (Y.ringOff Y.sites), (∀ y, Bop.toMap (g.map (FilledFibreForms.Rep.point y).φ) = f y) ∧
    Bop.toMap (g.map (FilledFibreForms.Rep.jets Y.gauss 0).φ) = φ

namespace Valued
variable {f f' : Y.Pt → K.Map ι κ} {g : Y.Pt → K.Map κ μ} {φ φ' : K.Map ι κ} {ψ : K.Map κ μ}

theorem const (i : φ.act (ball 0) ≤ ball 0) (o : On Y.sitesᶜ φ.graph := by sites) : Valued Y (fun _ => φ) φ := by
  classical
  obtain ⟨a, rfl⟩ := FilledFibreForms.exists_toMap i.within
  have e k j : (Lin.Map.ofMat (.pull fun _ : Unit => k)).comp ((Bop.toMap a).comp (.ofMat (.of fun x i => if i = j then x () else 0))) = Bop.val (a k j) := by
    ext x u; simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Bop.toMap_apply]
    rw [Fintype.sum_eq_single j fun i h => by simp [h, ← Pi.zero_def]]; simp
  have on k j : (a k j).On Y.sitesᶜ := by rw [Bop.On, ← e]; exact Class.HasMap.comp (Class.HasMap.ofMat _) (Class.HasMap.comp o (Class.HasMap.ofMat _))
  have r (ρ : FilledFibreForms.Rep Y.toFrames) : (Matrix.of fun k j => Y.constOff _ (on k j)).map ρ.φ = a := by ext1; simp [ρ.const]
  exact ⟨.of_forall fun _ => i, _, fun _ => congrArg _ (r _), congrArg _ (r _)⟩

theorem ofMat (f : Mat ι κ) : Valued Y (fun _ => .ofMat f) (.ofMat f) := const (by simpa using map_le_iff.2 (ball_le_comap ..)) (Class.HasMap.ofMat _)

theorem comp : Valued Y g ψ → Valued Y f φ → Valued Y (fun y => (g y).comp (f y)) (ψ.comp φ) := fun ⟨i, a, b, c⟩ ⟨j, a', b', c'⟩ =>
  ⟨(i.and j).mono fun _ h => by grw [act_comp, h.2, h.1], a * a', by simp only [Matrix.map_mul, Bop.toMap_mul, b, b', c, c', implies_true, and_self]⟩

theorem add : Valued Y f φ → Valued Y f' φ' → Valued Y (fun y => f y + f' y) (φ + φ') := fun ⟨i, a, b, c⟩ ⟨j, a', b', c'⟩ =>
  ⟨(i.and j).mono fun _ h => (act_add_le ..).trans (sup_le h.1 h.2), a + a', by
    simp only [Matrix.map_add _ (_root_.map_add _), Bop.toMap_add, b, b', c, c', implies_true, and_self]⟩

theorem pair {g : Y.Pt → K.Map ι μ} {ψ} (h : Valued Y f φ) (k : Valued Y g ψ) : Valued Y (fun y => (f y).pair (g y)) (φ.pair ψ) := by
  have e (φ : K.Map ι κ) (ψ : K.Map ι μ) : (Lin.Map.ofMat .inl).comp φ + (Lin.Map.ofMat .inr).comp ψ = φ.pair ψ := by ext x (i | i) <;> simp
  simpa only [e] using ((ofMat .inl).comp h).add ((ofMat .inr).comp k)

theorem toMap (a : Matrix κ ι (Y.Pt → Bop K)) (h : ∀ k j, ∃ D, Y.Integral D (a k j) ∧ Y.gauss.height D = 0 ∧ Off Y.sites (a k j)) :
    Valued Y (fun y => Bop.toMap (a.map (· y))) (Bop.toMap (a.map Y.gauss.value)) := by
  choose D i z o using h
  refine ⟨(eventually_all.2 fun k => eventually_all.2 fun j => (Fibre.integral_iff.2 (i k j)).vanishes.ae).mono fun y l => ?_,
    .of fun k j => ⟨a k j, ⟨_, (i k j).1⟩, o k j⟩, fun _ => rfl, rfl⟩
  exact Bop.act_toMap_le fun k j => Bop.norm_le_iff.2 (show (a k j y).lattice ≤ _ by simpa [z] using l k j)

end Valued

variable (Y) in
def Sees (θ : ℝ) (I : Y.Pt → K.Mod ι) (J : K.Mod ι) : Prop := ∃ (κ : Type) (_ : Fintype κ) (f : Y.Pt → K.Map ι κ) (φ A X : _), Valued Y f φ ∧ Reads Y A X ∧
  (fun y => (f y).submodulePreimage (ball θ ⊔ sub (A y))) = I ∧ φ.submodulePreimage (ball θ ⊔ sub X) = J

theorem _root_.SteinbergForms.Cover.Lengths.Reads.sees {A} {X : K.Sub ι} (h : Reads Y A X) (θ) : Sees Y θ (fun y => ball θ ⊔ sub (A y)) (ball θ ⊔ sub X) :=
  ⟨_, _, _, _, _, _, .ofMat 1, h, by simp, by simp⟩

namespace Sees
variable {I I' : Y.Pt → K.Mod ι} {J J' : K.Mod ι}

protected theorem ball : Sees Y θ (fun _ => ball θ) (ball θ : K.Mod ι) := by simpa using (Reads.bot (Y := Y) (ι := ι)).sees θ

theorem sees_preact {f : Y.Pt → K.Map κ ι} {φ} (h : Sees Y θ I J) (v : Valued Y f φ) : Sees Y θ (fun y => (f y).submodulePreimage (I y)) (φ.submodulePreimage J) := by
  obtain ⟨_, _, _, _, _, _, g, a, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, g.comp v, a, by simp [preact_comp], by simp [preact_comp]⟩

theorem inf : Sees Y θ I J → Sees Y θ I' J' → Sees Y θ (fun y => I y ⊓ I' y) (J ⊓ J') := by
  rintro ⟨κ, _, _, _, _, _, f, a, rfl, rfl⟩ ⟨μ, _, _, _, _, _, g, b, rfl, rfl⟩
  have e (f : K.Map ι κ) (g : K.Map ι μ) (A B) : (f.pair g).submodulePreimage (ball θ ⊔ sub (A.prod B)) = f.submodulePreimage (ball θ ⊔ sub A) ⊓ g.submodulePreimage (ball θ ⊔ sub B) := by
    rw [Lax.map_prod, ← ball_prod, ← Lin.Sub.prod_sup]; ext; simp only [mem_preact, mem_inf, mem_prod]; simp
  exact ⟨_, _, _, _, _, _, f.pair g, a.prod b, funext fun _ => e .., e ..⟩

variable (h : Sees Y θ I J) (k : Sees Y θ I' J') (p : 0 < θ)
include h p

omit p in
theorem ae : ∀ᶠ y in Y.gauss.mean.ae, ball θ ≤ I y := by
  obtain ⟨_, _, _, _, _, _, f, -, rfl, -⟩ := h
  exact f.1.mono fun _ i => act_le_iff.1 (le_sup_of_le_left (act_ball_le i θ))

theorem len_eq (E) : ball θ ≤ J ∧ len ((lat (Y.gauss.jets E)).right ι) (J.left _) = rk (Y.frame E) * Y.gauss.mean fun y => len (ball 0) (I y ⊔ ball θ) := by
  have l := h.ae
  obtain ⟨κ, _, f, φ, A, X, ⟨i, g, e₁, e₂⟩, a, rfl, rfl⟩ := h
  replace e₁ y : ev (g.map (↑)) y = f y := (toMap_eq ..).symm.trans (e₁ y)
  replace e₂ : gaussValueMap Y (g.map (↑)) = φ := (toMap_eq ..).symm.trans e₂
  obtain ⟨j, e⟩ := len_jets a (f := g.map (↑)) (fun k i => (g k i).2) (by simpa only [e₁]) E p
  simp only [e₁, e₂] at j e
  refine ⟨act_le_iff.1 (le_sup_of_le_left (act_ball_le j θ)), ?_⟩
  have b : (φ.left _).act ((lat (Y.gauss.jets E)).right ι) ≤ ball 0 := by grw [lat_le_ball, ball_right, ← ball_left, act_left, j, ball_left]
  rw [← preact_left, left_sup, ball_left, ← Lax.map_left, ← len_image _ _ _ (b.trans_within (by within)), e]
  refine congrArg _ (Y.gauss.mean.congr_ae ((i.and l).mono fun y ⟨i, l⟩ => ?_) (bdd_len θ) (bdd_len θ))
  rw [inf_eq_left.2 i, sup_eq_left.2 l, len_image _ _ _ (i.trans_within (by within))]

include k

theorem len_le {S} (l : S ≤ (lat (Y.gauss.jets E)).right ι) :
    len S (J.left _) ≤ len S (J'.left _) + rk (Y.frame E) * Y.gauss.mean fun y => len (ball 0 ⊓ I' y) (I y ⊔ ball θ) := by
  obtain ⟨b, e⟩ := (h.inf k).len_eq p E
  have w : (lat (Y.gauss.jets E)).right ι ≲ (J ⊓ J').left _ := within_left (by grw [lat_le_ball, ball_right]) b
  have a := len_le_add_lost l (left_mono inf_le_right) w
  rw [e, (k.len_eq p E).2, ← mul_sub, ← Weight.map_sub (f := fun y => len (ball 0) (I y ⊓ I' y ⊔ ball θ))] at a
  refine ((len_mono_right S (left_mono inf_le_left) (l.trans_within w)).trans a).trans_eq ?_
  congr 2; refine Y.gauss.mean.congr_ae ((h.ae.and k.ae).mono fun y ⟨i, j⟩ => ?_) ((bdd_len θ).sub (bdd_len θ)) (bdd_len θ)
  rw [sup_eq_left.2 i, sup_eq_left.2 j, sup_eq_left.2 (le_inf i j), len_eq_of_le_right (ball 0) inf_le_right (.trans_le (by simp) (le_inf i j)), len_inf_of_le inf_le_right]
  ring

theorem len_product_le {M : K.Mod ι} {X} (l : X ≤ lat (Y.gauss.jets E)) (i : M ≤ ball 0) (x : Lies Y.sites X := by sites) (o : Lies Y.sitesᶜ M := by sites) :
    len (M ⊡ X) (J.left _) ≤ len (M ⊡ X) (J'.left _) + rk (Y.frame E) * Y.gauss.mean fun y => len (M ⊓ I' y) (I y ⊔ ball θ) := by
  obtain ⟨f, -, of, -, -, -, rfl⟩ := exists_basis ι i.within (rk_le_card _) Y.countable o
  have v := Valued.const i of
  have b : f.act (ball 0) ⊡ X ≤ ball 0 := product_le_ball i (l.trans (lat_le_ball _))
  have e {J : K.Mod ι} (j : ball θ ≤ J) : len (f.act (ball 0) ⊡ X) (J.left _) = len (X.right ι) ((f.submodulePreimage J).left _) := by
    have a := act_product f (ball 0) X x
    rw [ball_product, twist_zero] at a
    rw [← preact_left, ← len_image _ _ _ (a ▸ within_left b j), a]
  rw [e (h.len_eq p E).1, e (k.len_eq p E).1]
  refine ((h.sees_preact v).len_le (k.sees_preact v) p (right_mono l)).trans_eq ?_
  congr 2; refine Y.gauss.mean.congr_ae (((h.sees_preact v).ae.and h.ae).mono fun y ⟨a, b⟩ => ?_) (bdd_len θ) (bdd_len θ fun _ => inf_le_of_left_le i)
  rw [sup_eq_left.2 a, sup_eq_left.2 b, ← act_inf_preact]
  exact (len_image _ _ _ (((act_mono _ inf_le_left).trans i).trans_within (.trans_le (by simp) b))).symm

end Sees

theorem le_len_basis {A B A' B'} {W : K.Sub Unit} {M : K.Mod ι} {X} (a : Reads Y A (A' : K.Sub Unit)) (b : Reads Y B B') (p : 0 < θ) (l : X ≤ lat (Y.gauss.jets E))
    (i : M ≤ ball 0) (d : Disjoint Y.sites U) (oW : On U W) (oA : ∀ y, On U (A y)) (r : ∀ y, exc ⊤ (A y) = rk W) (oB : ∀ y, On Uᶜ (B y)) (oB' : On Uᶜ B')
    (x : Lies Y.sites X := by sites) (o : Lies (Y.sites ∪ U)ᶜ M := by sites) :
    rk W * len (M ⊡ X) ((ball θ ⊔ sub B').left _) ≤ len ((lat W • M) ⊡ X) ((ball θ ⊔ sub (B' ⊔ A'.pow ι)).left _) +
      rk (Y.frame E) * (Fintype.card ι * Y.gauss.mean fun y => len (ball 0) (lat W ⊔ (ball θ ⊔ sub (A y)))) := by
  have j : M ⊡ X ≤ ball 0 := product_le_ball i (l.trans (lat_le_ball _))
  have s : lat W • M ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans i
  rw [← len_lat_smul W _ _ oW (w := j.trans_within (by rw [left_sup, ball_left]; within)), ← lat_smul_product W M X oW]
  refine ((b.sees θ).len_product_le ((b.sup a.pow).sees θ) p l s).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _))
  have : Bdd fun y => len (ball 0) (lat W ⊔ (ball θ ⊔ sub (A y))) := bdd_len θ
  refine (Y.gauss.mean.mono (g := fun y => Fintype.card ι * len (ball 0) (lat W ⊔ (ball θ ⊔ sub (A y)))) (fun y => ?_) (bdd_len θ fun _ => inf_le_of_left_le s)).trans_eq (by simp)
  have t : (lat W).pow ι ≤ ball 0 := by simpa using pow_mono (κ := ι) (lat_le_ball W)
  have e₁ := len_lat_smul W (ball 0) (ball θ ⊔ sub (B y)) oW
  have e₂ := len_sup_pow (U := Uᶜ) (ball 0) (ball θ ⊔ sub (B y)) (A y) (by sites)
  have e₃ := len_eq_of_le_left t (ball θ ⊔ sub (B y) ⊔ sub ((A y).pow ι))
  have e₄ := len_eq_of_le_right ((lat W).pow ι) (le_sup_left : ball θ ⊔ sub (B y) ≤ _ ⊔ sub ((A y).pow ι))
  have e₅ := len_mono_right ((ball 0 : K.Mod Unit).pow ι) (show (lat W ⊔ (ball θ ⊔ sub (A y))).pow ι ≤ (lat W).pow ι ⊔ (ball θ ⊔ sub (B y) ⊔ sub ((A y).pow ι)) by
    simp only [pow_sup, ball_pow, Lax.map_pow]; order) (by simp only [pow_sup, ball_pow]; within)
  rw [len_pow (w := (torsion le_rfl (le_sup_of_le_right le_sup_left) : ball 0 ≲ lat W ⊔ (ball θ ⊔ sub (A y)))), ball_pow, Nat.card_eq_fintype_card] at e₅
  rw [smul_ball_eq, twist_zero] at e₁; rw [r] at e₂
  refine (len_mono (inf_le_inf (smul_le_pow i) (by rw [Hom.map_sup, ← sup_assoc])) le_sup_left (inf_le_left.trans_within (by within))).trans (by linarith)

end SteinbergForms.Canonical
