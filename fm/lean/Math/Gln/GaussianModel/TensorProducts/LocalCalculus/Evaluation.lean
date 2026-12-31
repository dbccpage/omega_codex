import Gln.GaussianModel.TensorProducts.LocalCalculus.Uniform
import Gln.GaussianModel.TensorProducts.LocalCalculus.NegligibleClasses

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {X Y : ι → Loc P} {A B V V' W W' ϑ : ι → P → ℝ}
  {e y : ι → Cls P} {G S : ι → Set P}

theorem Supp.err (h : Supp R B y) (z : NegligibleOn R G B) : Err R G B y := by
  induction h with
  | negl h => exact .negl h
  | @cl _ R _ _ a u =>
    obtain ⟨Q, δ, b, d, l⟩ := id u
    exact .idle a u (Theory.Below.idle (𝒯 := (⟨G, 0, 0⟩ : Theory R P)) ⟨Q, δ, b, d, fun i p _ => l i p⟩ z)
  | add _ _ a b => exact (a z).add (b z)
  | mul _ b a => exact (a z).mul b
  | sum_finset b _ a => exact .sum_finset b (a (z.comp _))

theorem Err.mul_supp (h : Err R G A e) (k : Supp R B y) : Err R G B fun i => e i * y i :=
  (h.inter k).mono ⟨1, 0, .const _, .zero, fun i p => by simp [abs_of_nonneg (le_min (abs_nonneg (A i p)) (abs_nonneg (B i p)))]⟩

namespace Theory

theorem Solid.induction {M : ∀ {κ : Type}, (κ → ℝ) → (κ → Loc P) → Prop} (h : 𝒯.Solid X) (one : ∀ {κ} {R : κ → ℝ}, M R fun _ => 1)
    (smul : ∀ {κ} {R : κ → ℝ} {Z} {c : κ → ℂ}, M R Z → Bounded R c → M R fun i => c i • Z i)
    (dv : ∀ {κ} {R : κ → ℝ} {Z u}, M R Z → (∀ i, Step (Z i)) → Normed R u → M R fun i => Z i * GaussianTensorProducts.dv (u i))
    (cut : ∀ {κ} {R : κ → ℝ} {Z u}, M R Z → Normed R u → M R fun i => GaussianTensorProducts.cut (u i) * Z i)
    (add : ∀ {κ} {R : κ → ℝ} {Z Z'}, M R Z → M R Z' → M R fun i => Z i + Z' i)
    (sum : ∀ {κ} {R : κ → ℝ} {A : κ → Type} {s : ∀ i, Finset (A i)} {Z : ∀ i, A i → Loc P}, Bounded R (fun i => (#(s i) : ℝ)) →
      M (fun x : Σ i, s i => R x.1) (fun x => Z x.1 x.2) → M R fun i => ∑ a ∈ s i, Z i a) : M R X := by
  suffices ∀ Z : ι → Loc P, (∀ i, Step (Z i)) → (∀ {κ} (e : κ → ι), M (fun k => R (e k)) fun k => Z (e k)) →
      ∀ {κ} (e : κ → ι), M (fun k => R (e k)) fun k => Z (e k) * X (e k) by simpa using this (fun _ => 1) (fun _ => .one) (fun _ => one) id
  induction h with
  | const b => intro Z _ m _ e; simpa only [Algebra.smul_def, mul_comm] using smul (m e) (b.comp e)
  | dv a => exact fun Z s m _ e => dv (m e) (fun _ => s _) (a.normed.comp e)
  | cut a => intro Z _ m _ e; simpa only [mul_comm] using cut (m e) (a.normed.comp e)
  | add _ _ a b => intro Z s m _ e; simpa only [mul_add] using add (a Z s m e) (b Z s m e)
  | mul x _ a b => intro Z s m _ e; simpa only [mul_assoc] using b _ (fun i => (s i).mul (x.step i)) (a Z s m) e
  | @sum_finset _ _ _ _ t X b _ a =>
    intro Z s m _ e
    simp only [mul_sum]
    exact sum (s := fun k => t (e k)) (b.comp e) (a (fun x => Z x.1) (fun _ => s _) (fun e => m fun k => (e k).1) fun x : Σ k, t (e k) => ⟨e x.1, x.2⟩)

theorem Solid.supp_sub (h : 𝒯.Solid X) (a : Normed R V) (b : Normed R V') (l : ∀ i p, |V i p - V' i p| ≤ B i p) :
    Supp R B fun i => eval (V i) (X i) - eval (V' i) (X i) := by
  refine h.induction (M := fun R X => ∀ V V' B : _ → P → ℝ, Normed R V → Normed R V' → (∀ i p, |V i p - V' i p| ≤ B i p) →
    Supp R B fun i => eval (V i) (X i) - eval (V' i) (X i)) ?_ ?_ ?_ ?_ ?_ ?_ V V' B a b l
  · refine fun V V' B a b l => (Supp.cl ((a.max (.const .zero)).sub (b.max (.const .zero))) (.of_le fun i p => ?_)).congr fun i => ?_
    exacts [(abs_max_sub_max_le_abs ..).trans (l i p), by simp only [eval_one', cl_sub]]
  · exact fun m c V V' B a b l => ((m V V' B a b l).smul c).congr fun i => by simp only [map_smul, smul_sub]
  · exact fun m s u V V' B a b l => ((m V V' B a b l).mul (.cl u)).congr fun i => by simp only [eval_mul_divisor (s i), sub_mul]
  · refine fun m u V V' B a b l => (m _ _ B (a.min u) (b.min u) fun i p => ?_).congr fun i => by simp only [eval_cut_mul]
    exact (abs_min_sub_min_le_max ..).trans (by simpa using l i p)
  · exact fun m k V V' B a b l => ((m V V' B a b l).add (k V V' B a b l)).congr fun i => by simp only [map_add]; ring
  intro _ _ _ _ _ c m V V' B a b l
  simp only [map_sum, ← sum_sub_distrib]
  exact .sum_finset c (m _ _ _ (a.comp Sigma.fst) (b.comp Sigma.fst) fun x => l x.1)

theorem Solid.supp (h : 𝒯.Solid X) (a : Normed R V) (l : ∀ i p, |V i p| ≤ B i p) : Supp R B fun i => eval (V i) (X i) := by
  simpa using h.supp_sub a (.const .zero) (B := B) (by simpa)

protected theorem Solid.integ (h : 𝒯.Solid X) (a : Normed R V) : 𝒮.full.Solid fun i => integ (GaussianTensorProducts.cut (V i) * X i) := by
  refine h.induction (M := fun R X => ∀ (𝒮 : Theory R P) V, Normed R V → 𝒮.full.Solid fun i => integ (GaussianTensorProducts.cut (V i) * X i)) ?_ ?_ ?_ ?_ ?_ ?_ 𝒮 V a
  · exact fun 𝒮 V a => (Solid.dv ((a.max (.const .zero)).actual 𝒮)).congr fun i => by rw [mul_one, integ_cut]
  · exact fun m c 𝒮 V a => ((m 𝒮 V a).smul c).congr fun i => by rw [mul_smul_comm, map_smul]
  · exact fun m s u 𝒮 V a => ((m 𝒮 V a).mul (.dv (u.actual 𝒮))).congr fun i => by rw [← mul_assoc, integral_mul_divisor _ _ ((Step.cut _).mul (s i))]
  · exact fun m u 𝒮 V a => (m 𝒮 _ (a.min u)).congr fun i => by rw [cut_min, mul_assoc]
  · exact fun m k 𝒮 V a => ((m 𝒮 V a).add (k 𝒮 V a)).congr fun i => by rw [mul_add, map_add]
  intro _ _ _ s _ c m 𝒮 V a
  simp only [mul_sum, map_sum]
  exact .sum_finset c (m (𝒮.terms s) _ (a.comp Sigma.fst))

namespace Formula
variable {φ : ι → P → ℝ → ℝ → ℝ}

theorem normed_at (h : 𝒯.Formula φ) (a : Normed R V) (b : Normed R V') : Normed R fun i p => φ i p (V i p) (V' i p) := by
  induction h with
  | left => exact a
  | right => exact b
  | min_left u => exact a.min u.normed
  | min_right u => exact b.min u.normed
  | add _ _ x y => exact (x a b).add (y a b)
  | const_mul _ c x => exact (x a b).const_mul c
  | sum_finset c _ x => exact .sum_finset c (x (a.comp Sigma.fst) (b.comp Sigma.fst))

theorem exists_slope (h : 𝒯.Formula φ) :
    ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i p {s s' t t' d}, |s - t| ≤ d → |s' - t'| ≤ d → |φ i p s s' - φ i p t t'| ≤ Q i * d := by
  induction h with
  | left => exact ⟨1, .const _, by simp +contextual⟩
  | right => exact ⟨1, .const _, by simp⟩
  | min_left => exact ⟨1, .const _, fun _ _ _ _ _ _ _ _ _ => (abs_min_sub_min_le_max ..).trans (by simpa)⟩
  | min_right => exact ⟨1, .const _, fun _ _ _ _ _ _ _ _ _ => (abs_min_sub_min_le_max ..).trans (by simpa)⟩
  | add _ _ x y =>
    obtain ⟨⟨Q, a, x⟩, Q', b, y⟩ := And.intro x y
    exact ⟨_, a.add b, fun i p _ _ _ _ _ l m => by rw [add_sub_add_comm, add_mul]; exact (abs_add_le ..).trans (add_le_add (x i p l m) (y i p l m))⟩
  | const_mul _ c x =>
    obtain ⟨Q, a, x⟩ := x
    exact ⟨_, c.abs.mul a, fun i p _ _ _ _ _ l m => by rw [← mul_sub, abs_mul, mul_assoc]; gcongr; exact x i p l m⟩
  | @sum_finset _ _ _ _ t _ c _ x =>
    obtain ⟨Q, a, x⟩ := x
    obtain ⟨M, b, -, le⟩ := a.exists_uniform Sigma.fst
    refine ⟨_, c.mul b, fun i p _ _ _ _ d l m => ?_⟩
    rw [← sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun a e => (x ⟨i, a, e⟩ p l m).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le ⟨i, a, e⟩)) ((abs_nonneg _).trans l)))

end Formula

theorem Kills.err (h : 𝒯.Kills A e) (a : Normed R V) (l : 𝒯.Below V A) (u : Under R V B) : Err R 𝒯.good B fun i => cl (V i) * e i := by
  obtain ⟨rfl, rfl⟩ | ⟨Y, f, rfl⟩ := h
  exacts [(Err.idle a u (l.idle .zero)).congr (by simp), .flat a u (f.mono l)]

theorem Kills.prod_sub [Fintype J] [Nonempty J] {a a' : J → ι → P → ℝ} (h : 𝒯.Kills A e) (b : ∀ j, Normed R (a j)) (b' : ∀ j, Normed R (a' j))
    (l : ∀ j i p, |a j i p - a' j i p| ≤ B i p) (w : 𝒯.Below W A) (s : ∀ i, ∀ p ∈ 𝒯.good i, ∃ j, |a j i p| ≤ W i p)
    (s' : ∀ i, ∀ p ∈ 𝒯.good i, ∃ j, |a' j i p| ≤ W i p) : Err R 𝒯.good B fun i => (∏ j, cl (a j i) - ∏ j, cl (a' j i)) * e i := by
  let V (a : J → ι → P → ℝ) (i p) := univ.inf' univ_nonempty fun j => |a j i p|
  let c (a : J → ι → P → ℝ) (j i p) := clip (V a i p) (a j i p)
  have norm {a} (b : ∀ j, Normed R (a j)) (j) : Normed R (c a j) :=
    have : Normed R (V a) := (inf'_induction univ_nonempty (fun j i p => |a j i p|) (p := Normed R) (fun _ x _ y => x.min y) fun j _ => (b j).abs).congr (by simp [V])
    this.neg.max ((b j).min this)
  have small {a} (s : ∀ i, ∀ p ∈ 𝒯.good i, ∃ j, |a j i p| ≤ W i p) (j) : 𝒯.Below (c a j) A := w.of_le fun i p g =>
    (abs_clip_le (by simp [V])).trans (by simpa [V] using s i p g)
  have zero {a} (b : ∀ j, Normed R (a j)) (i) : ∏ j, (cl (a j i) - cl (c a j i)) = 0 := by
    simp only [← cl_sub]
    refine prod_cl_eq_zero (fun j _ => ((b j).sub (norm b j)).divisor i) fun p => ?_
    obtain ⟨j, m, e⟩ := exists_mem_eq_inf' univ_nonempty fun j => |a j i p|
    exact ⟨j, m, by simp only [c, V, e, clamp_eq_self_of_abs_le le_rfl, sub_self]⟩
  have near (j i p) : |c a j i p - c a' j i p| ≤ B i p := by
    have key {a a'} (l : ∀ j, |a j i p - a' j i p| ≤ B i p) : V a i p - B i p ≤ V a' i p := le_inf' _ _ fun j m => by
      linarith [l j, abs_sub_abs_le_abs_sub (a j i p) (a' j i p), show V a i p ≤ _ from inf'_le _ m]
    refine (abs_clamp_sub_clamp_le ..).trans (max_le (abs_sub_le_iff.2 ⟨sub_le_comm.1 (key (l · i p)), sub_le_comm.1 (key fun j => ?_)⟩) (l j i p))
    exact (abs_sub_comm ..).trans_le (l j i p)
  let Z (a : J → ι → P → ℝ) (t : Finset J) (i) := ∏ j ∈ t, (cl (a j i) - cl (c a j i))
  let D (a : J → ι → P → ℝ) (t : Finset J) (i) := (∏ j ∈ t, cl (a j i) - Z a t i) * e i
  suffices ∀ t, (∀ y, Supp R B y → Err R 𝒯.good B fun i => D a' t i * y i) ∧ (Supp R B fun i => Z a t i - Z a' t i) ∧
      Err R 𝒯.good B fun i => D a t i - D a' t i from (this univ).2.2.congr fun i => by simp only [D, Z, zero b, zero b']; ring
  intro t
  induction t using cons_induction with
  | empty => simp [D, Z, Err.zero, Supp.zero]
  | cons j t _ ih =>
    obtain ⟨x, y, z⟩ := ih
    have bdd {a} (b : ∀ j, Normed R (a j)) : Bdd R (Z a t) := Bdd.prod (y := fun j i => cl (a j i) - cl (c a j i)) fun j _ => (Bdd.cl (b j)).sub (.cl (norm b j))
    have da : Supp R B _ := .cl ((b j).sub (b' j)) (.of_le (l j))
    have dc := (norm b j).sub (norm b' j)
    have k := h.err (norm b' j) (small s' j) .refl
    refine ⟨fun v m => (((x v m).mul (.cl (b' j))).add ((k.mul_supp m).mul (bdd b'))).congr fun i => ?_,
      ((y.mul ((Bdd.cl (b j)).sub (.cl (norm b j)))).add ((da.sub (.cl dc (.of_le (near j)))).mul (bdd b'))).congr fun i => ?_,
      ((((z.mul (.cl (b j))).add (x _ da)).add ((h.err dc ((small s j).sub (small s' j)) (.of_le (near j))).mul (bdd b))).add (k.mul_supp y)).congr fun i => ?_⟩
    all_goals simp only [D, Z, prod_cons, cl_sub]; ring

variable (𝒯) in
structure Height (ϑ V : ι → P → ℝ) : Prop where
  normed : Normed R V
  nonneg (i) : 0 ≤ V i
  le (i) : ∀ p ∈ 𝒯.good i, V i p ≤ ϑ i p

protected theorem Height.comp (h : 𝒯.Height ϑ V) (e : κ → ι) : (𝒯.comp e).Height (fun k => ϑ (e k)) fun k => V (e k) :=
  ⟨h.1.comp e, fun _ => h.2 _, fun _ => h.3 _⟩

theorem Height.of_le (h : 𝒯.Height ϑ V) (a : Normed R W) (l : ∀ i p, 0 ≤ W i p ∧ W i p ≤ V i p) : 𝒯.Height ϑ W :=
  ⟨a, fun i p => (l i p).1, fun i p g => (l i p).2.trans (h.3 i p g)⟩

theorem Cert.err_sub {F} (h : 𝒯.Cert S ϑ F) (no : ∀ i p, p ∉ S i) (v : 𝒯.Height ϑ V) (v' : 𝒯.Height ϑ V') (w : 𝒯.Height ϑ W) (w' : 𝒯.Height ϑ W')
    (l : ∀ i p, |V i p - W i p| ≤ B i p) (l' : ∀ i p, |V' i p - W' i p| ≤ B i p) : Err R 𝒯.good B fun i => F i (V i) (V' i) - F i (W i) (W' i) := by
  induction h with
  | @term ι R Q δ 𝒯 S ϑ A e k m φ u f a z kill b d h =>
    choose M c slope using fun j => (f j).exists_slope
    let x (V V' : ι → P → ℝ) := Sum.elim (fun j i p => φ j i p (V i p) (V' i p)) u
    have norm {V V'} (v : Normed R V) (v' : Normed R V') : ∀ j, Normed R (x V V' j) := Sum.forall.2 ⟨fun j => (f j).normed_at v v', fun j => (a j).normed⟩
    have small {V V'} (v : 𝒯.Height ϑ V) (v' : 𝒯.Height ϑ V') (i p) (g : p ∈ 𝒯.good i) : ∃ j, |x V V' j i p| ≤ Q i * |A i p| + δ i * majorant p :=
      Sum.exists.2 ((h i p g (no i p) _ ⟨v.2 i p, v.3 i p g⟩ _ ⟨v'.2 i p, v'.3 i p g⟩).imp_right (.imp fun j => (abs_of_nonneg (z j i p)).trans_le))
    have pos (i p) := (abs_nonneg _).trans (l i p)
    refine ((kill.prod_sub (B := fun i p => (∑ j, |M j i|) * B i p) (norm v.1 v'.1) (norm w.1 w'.1) ?_ ⟨_, _, b.abs, d.abs, fun i p _ => ?_⟩ (small v v')
      (small w w')).mono (.of_le_mul (.sum (s := univ) fun j _ => (c j).abs) fun i p => (abs_of_nonneg (mul_nonneg (by positivity) (pos i p))).le)).congr fun i => ?_
    · rintro (j | j) i p
      · exact (slope j i p (l i p) (l' i p)).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          (single_le_sum (f := fun j => |M j i|) (by simp) (mem_univ j))) (pos i p))
      simpa [x] using mul_nonneg (by positivity) (pos i p)
    · exact (abs_add_le ..).trans (by simp [abs_of_pos (majorant_pos p)])
    simp only [Fintype.prod_sum_type, x, Sum.elim_inl, Sum.elim_inr, sub_mul]
  | smul _ c x => exact ((x no v v' w w' l l').smul c).congr fun _ => smul_sub ..
  | mul _ u x => exact ((x no v v' w w' l l').mul (.cl u.normed)).congr fun _ => sub_mul ..
  | add _ _ x y => exact ((x no v v' w w' l l').add (y no v v' w w' l l')).congr fun _ => by ring
  | sum_finset c _ x =>
    simp only [← sum_sub_distrib]
    exact .sum_finset c (x (fun _ => no _) (v.comp _) (v'.comp _) (w.comp _) (w'.comp _) (fun _ => l _) fun _ => l' _)
  | congr _ e x => exact (x no v v' w w' l l').congr fun i => by rw [e i _ _ (v.2 i) (v'.2 i), e i _ _ (w.2 i) (w'.2 i)]

theorem Solid.err (h : 𝒯.Solid X) (b : 𝒯.Slim ϑ) (e : 𝒯.Null fun i => GaussianTensorProducts.cut (ϑ i) * X i) (v : 𝒯.Height ϑ V) (l : ∀ i p, V i p ≤ B i p) :
    Err R 𝒯.good B fun i => eval (V i) (X i) := by
  have z := v.of_le (.const .zero) fun i p => ⟨le_rfl, v.2 i p⟩
  have l (i p) : |V i p - 0| ≤ B i p := by simpa [abs_of_nonneg (v.2 i p)] using l i p
  simpa using (h.cert b e.off).err_sub (S := fun _ => ∅) (by simp) v v z z l l

theorem Solid.err_symm (h : 𝒯.Solid X) (t : 𝒯.IsTest ϑ X) (v : 𝒯.Height ϑ V) (v' : 𝒯.Height ϑ V') (l : ∀ i p, min (V i p) (V' i p) ≤ B i p) :
    Err R 𝒯.good B fun i => cl (V' i) * eval (V i) (X i) - cl (V i) * eval (V' i) (X i) := by
  have z (i p) : 0 ≤ min (V i p) (V' i p) := le_min (v.2 i p) (v'.2 i p)
  have w := v.of_le (v.1.sub (v.1.min v'.1)) fun i p => ⟨by simp, sub_le_self _ (z i p)⟩
  have w' := v'.of_le (v'.1.sub (v.1.min v'.1)) fun i p => ⟨by simp, sub_le_self _ (z i p)⟩
  have apart {W W'} (a : Normed R W) (b : Normed R W') (z : ∀ i p, W i p = 0 ∨ W' i p = 0) : Err R 𝒯.good B fun i => cl (W i) * eval (W' i) (X i) :=
    .negl ((Supp.cl a .refl).apart (h.supp b fun _ _ => le_rfl) (NegligibleSize.zero.congr fun i p => by rcases z i p with e | e <;> simp [e]))
  have := (h.certificate_symm t).err_sub (B := B) (by simp) v v' w w' (by simpa [abs_of_nonneg (z _ _)] using l) (by simpa [abs_of_nonneg (z _ _)] using l)
  exact (this.add ((apart w'.1 w.1 (by grind)).sub (apart w.1 w'.1 (by grind)))).congr fun _ => sub_add_cancel ..

end Theory
end GaussianTensorProducts
