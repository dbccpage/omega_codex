import Gln.GaussianModel.TensorProducts.LocalCalculus.Bilinear

noncomputable section
namespace GaussianTensorProducts.Values
open Grand.Limit Finset Theory

section
variable {P : Type} {U : P → ℝ} {w : P → ℂ} {X Y : Loc P} {p : P}

def aug : Loc P →ₐ[ℂ] Loc P := (((Algebra.ofId ℂ (Poly P)).comp (Poly.lift 0)).compLeft NNReal).compLeft P

theorem aug_apply (s) : aug X p s = algebraMap ℂ _ (Poly.lift 0 (X p s)) := rfl
@[simp] theorem augmentation_divisor : aug (dv U) = 0 := by ext; simp [aug_apply]
@[simp] theorem aug_cut : aug (cut U) = cut U := by ext; simp [aug_apply, cut]
@[simp] theorem aug_label : aug (lab w) = lab w := by ext; simp [aug_apply]

def area (p : P) : Loc P →ₗ[ℂ] ℂ := mass ∘ₗ (Poly.lift 0).toLinearMap.compLeft NNReal ∘ₗ .proj (φ := fun _ => NNReal → Poly P) p

theorem area_apply : area p X = mass fun s => Poly.lift 0 (X p s) := rfl
theorem area_cut : area p (cut U) = max (U p) 0 := by simpa [area_apply, cut, mass] using exists_mass.choose_spec (fun _ => 1) (U p) (by simp)

theorem area_mul (h : ∀ s, Y p s = lab w p s) : area p (X * Y) = w p * area p X := by
  rw [← smul_eq_mul (w p), ← map_smul]; simp [area_apply, h, mul_comm, -map_smul, Algebra.smul_def]

end

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P]

inductive Stair : ∀ {ι : Type}, (ι → ℝ) → (ι → Set P) → (ι → P → ℝ) → (ι → Loc P) → Prop
  | cut {ι} {R : ι → ℝ} {G} {W U : ι → P → ℝ} {c : ι → ℂ} :
    (all R G).Slim U → (∀ i, ∀ p ∈ G i, U i p ≤ W i p) → Bounded R c → Stair R G W fun i => c i • GaussianTensorProducts.cut (U i)
  | add {ι} {R : ι → ℝ} {G W X Y} : Stair R G W X → Stair R G W Y → Stair R G W fun i => X i + Y i
  | sum {ι} {R : ι → ℝ} {G : ι → Set P} {W : ι → P → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Loc P} : Bounded R (fun i => (#(s i) : ℝ)) →
    Stair (fun x : Σ i, s i => R x.1) (fun x => G x.1) (fun x => W x.1) (fun x => X x.1 x.2) → Stair R G W fun i => ∑ a ∈ s i, X i a

variable {ι κ : Type} {R a : ι → ℝ} {𝒯 : Theory R P} {U V W B ϑ w : ι → P → ℝ} {L X Y Z : ι → Loc P} {G : ι → Set P} {c : ι → ℂ} {y : ι → Cls P}

namespace Stair

theorem comp (h : Stair R G W L) (e : κ → ι) : Stair (fun k => R (e k)) (fun k => G (e k)) (fun k => W (e k)) fun k => L (e k) := by
  induction h generalizing κ with
  | cut u l b => exact .cut (u.comp e) (fun _ => l _) (b.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | @sum _ _ _ _ _ s X b _ a => exact .sum (s := fun k => s (e k)) (X := fun k => X (e k)) (b.comp e) (a fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

theorem tame (h : Stair R G W L) : (all R G).Tame L := by
  induction h with
  | cut u _ b => exact (Theory.Tame.cut u).smul b
  | add _ _ a b => exact a.add b
  | sum b _ a => exact .sum_finset b a

theorem smul (h : Stair R G W L) (k : Bounded R c) : Stair R G W fun i => c i • L i := by
  induction h with simp only [smul_smul, smul_add, smul_sum]
  | cut u l b => exact .cut u l (k.mul b)
  | add _ _ a b => exact (a k).add (b k)
  | sum b _ a => exact .sum b (a (k.comp Sigma.fst))

theorem mul_cut (h : Stair R G W L) (k : (all R G).Slim U) : Stair R G W fun i => L i * GaussianTensorProducts.cut (U i) := by
  induction h with simp only [smul_mul_assoc, ← cut_min, add_mul, sum_mul]
  | cut u l b => exact .cut (u.min k) (fun i p g => min_le_of_left_le (l i p g)) b
  | add _ _ a b => exact (a k).add (b k)
  | sum b _ a => exact .sum b (a (k.comp Sigma.fst))

theorem exists_le (h : Stair R G W L) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ G i, ∀ U, ‖area p (GaussianTensorProducts.cut U * L i)‖ ≤ Q i * majorant p := by
  induction h with
  | cut u _ b =>
    obtain ⟨Q, δ, q, d, l⟩ := u.good.size
    refine ⟨_, b.norm.mul (q.add d.bounded), fun i p g U => ?_⟩
    rw [mul_smul_comm, ← cut_min, map_smul, area_cut, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    gcongr; have := l i p g; have := majorant_pos p; grind
  | add _ _ x y =>
    obtain ⟨⟨Q, a, x⟩, Q', b, y⟩ := And.intro x y
    exact ⟨_, a.add b, fun i p g U => by rw [mul_add, map_add, add_mul]; exact norm_add_le_of_le (x i p g U) (y i p g U)⟩
  | sum c _ x =>
    obtain ⟨Q, a, x⟩ := x
    obtain ⟨M, b, -, le⟩ := a.exists_uniform Sigma.fst
    refine ⟨_, c.mul b, fun i p g U => ?_⟩
    rw [mul_sum, map_sum, mul_assoc, ← nsmul_eq_mul, ← sum_const]
    exact norm_sum_le_of_le _ fun a e => (x ⟨i, a, e⟩ p g U).trans (mul_le_mul_of_nonneg_right (le_of_abs_le (le ⟨i, a, e⟩)) (majorant_pos p).le)

theorem evals (h : Stair R G W L) (y : (all R G).Solid Y) (t : (all R G).IsTest V Y) (v : Normed R V) (z : ∀ i p, 0 ≤ V i p) (e : (all R G).Near W V) :
    ∃ Z, (all R G).Solid Z ∧ ((all R G).Null fun i => (L i + Loc.conj (L i)) * Y i - Z i) ∧ (all R G).Below (fun i p => 2 * (area p (L i)).re) V ∧
      Evals R G V Y (fun i p => 2 * (area p (L i)).re) fun i => eval (V i) (Z i) := by
  induction h with
  | @cut _ R G W U c u l b =>
    obtain ⟨U', a, near, pos⟩ := u.good.exists_nonneg u.nonneg
    have r : Bounded R fun i => 2 * (c i).re := (Bounded.const 2).mul (b.mono fun _ => Complex.abs_re_le_norm _)
    have eq (i p) (g : p ∈ G i) : 2 * (c i).re * U i p = 2 * (area p (c i • GaussianTensorProducts.cut (U i))).re := by simp [area_cut, u.nonneg i p g, mul_assoc]
    have k := (y.evals_self t (v.min a.normed) (fun i p => le_min (z i p) (pos i p)) (.of_zero (by simp))).near
      ((e.min near).symm.trans (.of_eq fun i p g => min_eq_right (l i p g)))
    refine ⟨_, ((solid_cut a.normed).mul y).smul r.ofReal, (((Null.layer u (slim a.good pos) near).mul y.tame).smul r.ofReal).congr fun i => ?_,
      (((Below.refl.near e).of_le fun i p g => (abs_of_nonneg (u.nonneg i p g)).trans_le (l i p g)).const_mul r).congr eq,
      ((k.mono (.of_le fun i p => by have := z i p; have := pos i p; grind)).const_mul r).congr (fun _ => rfl) eq fun i => by rw [map_smul, eval_cut_mul]⟩
    rw [Loc.conj_smul, Loc.conj_cut, ← add_smul, Complex.add_conj, sub_mul, smul_sub, smul_mul_assoc]
  | add _ _ a b =>
    obtain ⟨⟨Z, s, x, l, k⟩, Z', s', x', l', k'⟩ := And.intro (a y t v z e) (b y t v z e)
    refine ⟨_, s.add s', (x.add x').congr fun _ => by rw [map_add]; ring, ?_⟩
    simp only [map_add, Complex.add_re, mul_add]
    exact ⟨l.add l', .add_right t l l' k k'⟩
  | sum b _ a =>
    obtain ⟨Z, s, x, l, k⟩ := a (y.comp Sigma.fst) (t.comp Sigma.fst) (v.comp Sigma.fst) (fun _ => z _) (e.comp Sigma.fst)
    obtain ⟨Z, rfl⟩ := exists_terms Z
    refine ⟨_, .sum_finset b s, ?_⟩
    simp only [map_sum, Complex.re_sum, mul_sum, ← sum_add_distrib, sum_mul, ← sum_sub_distrib]
    exact ⟨.sum_finset b x, .sum_finset b l, .sum_right t b l k⟩

end Stair

variable (R G W) in
def Flight (X : ι → Loc P) : Prop := ∃ L, Stair R G W L ∧ ((all R G).Null fun i => X i - L i) ∧
  ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ G i, ∀ U, ‖area p (cut U * (X i - L i))‖ ≤ δ i * majorant p

theorem Flight.faint (h : Flight R W G Z) {w} (f : (all R G).Faint w) (x : (all R G).Null X) (e : ∀ i, ∀ p ∈ G i, ∀ s, X i p s = lab (w i) p s) :
    Flight R W G fun i => Z i * X i := by
  obtain ⟨⟨L, s, z, δ, d, l⟩, ε, small, f⟩ := And.intro h f
  obtain ⟨Q, q, m⟩ := s.exists_le
  refine ⟨_, s.smul (.const 0), (x.mul_left (z.tame.add s.tame)).congr (by simp), _, small.mul_bounded (d.bounded.add q), fun i p g U => ?_⟩
  rw [zero_smul, sub_zero, ← mul_assoc, area_mul (e i p g), mul_assoc, add_mul]
  exact norm_mul_le_of_le (f i p g) (by simpa [mul_sub] using norm_add_le_of_le (l i p g U) (m i p g U))

theorem Flight.mul (t : 𝒯.Tame X) (h : Flight R W 𝒯.good Z) : Flight R W 𝒯.good fun i => Z i * aug (X i) := by
  induction t with
  | const b =>
    obtain ⟨L, s, z, δ, d, l⟩ := h
    simp only [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    refine ⟨_, s.smul b, (z.smul b).congr fun _ => smul_sub .., _, b.norm.mul_negligible d, fun i p g U => ?_⟩
    rw [← smul_sub, mul_smul_comm, map_smul, norm_smul, mul_assoc]; gcongr; exact l i p g U
  | dv => simpa using h.faint (w := 0) ⟨0, .zero, by simp⟩ .zero (by simp)
  | cut u =>
    obtain ⟨L, s, z, δ, d, l⟩ := h
    simp only [aug_cut]
    refine ⟨_, s.mul_cut u.full, (z.mul (.cut u.full)).congr fun _ => sub_mul .., δ, d, fun i p g U => ?_⟩
    rw [← sub_mul, mul_comm (_ - _), ← mul_assoc, ← cut_min]; exact l i p g _
  | faint f => simpa using h.faint f (.faint f) (by simp)
  | @dead _ _ 𝒯 X s d =>
    have z (i p) (g : p ∈ 𝒯.good i) (s) : aug (X i) p s = 0 := by
      have key (η) : Poly.lift (B := ℂ) 0 (Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ (Subtype.val : 𝒯.good i → P)) η) = Poly.lift 0 η := by
        induction η using Poly.induction <;> simp [*]
      rw [aug_apply, ← key, ← Loc.pull_apply Subtype.val ⟨p, g⟩, d i]; simp
    have step {X : Loc P} (h : Step X) : Step (aug X) := by
      induction h with
      | lab w => simpa using Step.lab w
      | cut U => simpa using Step.cut U
      | poly η => exact .lab fun _ => Poly.lift 0 η
      | add _ _ a b => simpa using a.add b
      | mul _ _ a b => simpa using a.mul b
    exact h.faint (w := 0) ⟨0, .zero, by simp⟩ (.of_zero (fun i => step (s i)) z) (by simpa using z)
  | add _ _ a b =>
    obtain ⟨⟨L, s, z, δ, d, l⟩, L', s', z', δ', d', l'⟩ := And.intro (a h) (b h)
    refine ⟨_, s.add s', (z.add z').congr fun _ => by simp only [map_add]; ring, _, d.add d', fun i p g U => ?_⟩
    convert norm_add_le_of_le (l i p g U) (l' i p g U) using 1
    · simp only [map_add, mul_add, add_sub_add_comm]
    exact add_mul ..
  | mul _ _ a b => simpa only [map_mul, mul_assoc] using b (a h)
  | @sum_finset _ _ _ _ t _ b _ a =>
    obtain ⟨L, s, z, δ, d, l⟩ := h
    obtain ⟨L, s, z, δ, d, l⟩ := a (Z := fun x => Z x.1) ⟨_, s.comp Sigma.fst, z.comp Sigma.fst, _, d.comp Sigma.fst, fun x => l x.1⟩
    obtain ⟨L, rfl⟩ := exists_terms L
    obtain ⟨ε, e, -, le⟩ := d.exists_uniform Sigma.fst
    refine ⟨_, .sum b s, ?_, _, b.mul_negligible e, fun i p g U => ?_⟩ <;> simp only [map_sum, mul_sum, ← sum_sub_distrib]
    · exact .sum_finset b z
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    exact norm_sum_le_of_le _ fun a e => (l ⟨i, a, e⟩ p g U).trans (mul_le_mul_of_nonneg_right (le_of_abs_le (le ⟨i, a, e⟩)) (majorant_pos p).le)

theorem exists_label (x : (all R G).IsTest ϑ X) (l : (all R G).Below W ϑ) (k : (all R G).Label W fun i p => w i p) (v : Normed R U) (e : (all R G).Below W U) :
    ∃ y, Evals R G U (fun i => lab (fun p => w i p) * X i) W y ∧ Evals R G U X (fun i p => w i p * W i p) y ∧ (all R G).Below (fun i p => w i p * W i p) ϑ := by
  obtain ⟨V, v, z, e, u⟩ : ∃ V, Normed R V ∧ (∀ i p, 0 ≤ V i p) ∧ (all R G).Near W V ∧ Under R V U := by
    obtain ⟨Q, δ, q, d, le⟩ := e
    obtain ⟨V, v, u, -, m⟩ := exists_normed_truncation k.slim.good (v.const_mul q).abs (fun _ _ => abs_nonneg _) (under_iff.2 (Below.refl.const_mul q).abs)
    refine ⟨_, v.abs, by simp, (m.idle (Below.idle (V := fun _ _ => 0) ⟨Q, _, q, d.abs, fun i p g => ?_⟩ .zero)).of_le fun i p g => ?_, under_le u (by simp)⟩
    · have := mul_le_mul_of_nonneg_right (le_abs_self (δ i)) (majorant_pos p).le
      rw [abs_of_nonneg (le_max_right ..), abs_zero, mul_zero, zero_add]
      exact max_le (by nlinarith [le i p g, le_abs_self (Q i), abs_nonneg (U i p), abs_mul (Q i) (U i p)]) (mul_nonneg (abs_nonneg _) (majorant_pos p).le)
    have := k.slim.nonneg i p g; grind
  obtain ⟨Y, t⟩ := exists_agreesAtSmallHeights x (slim (good v) z) (l.near e.symm)
  obtain ⟨L, s, r, δ, d, le⟩ := Flight.mul (Z := fun i => cut (W i)) k.tame
    ⟨_, .cut k.slim (fun _ _ _ => le_rfl) (.const 1), Null.zero.congr (by simp), 0, .zero, by simp⟩
  simp only [map_mul, aug_cut, aug_label, ← mul_assoc, cut_mul_self] at r le
  obtain ⟨Z, y, eq, m, h⟩ := (s.mul_cut k.slim).evals t.1 t.2 v z e
  have near : (all R G).Near (fun i p => 2⁻¹ * (2 * (area p (L i * cut (W i))).re)) fun i p => w i p * W i p :=
    Below.idle (V := fun _ _ => 0) ⟨0, δ, .const 0, d, fun i p g => by
      have := (Complex.abs_re_le_norm _).trans (le i p g (W i))
      rw [mul_sub, ← mul_assoc, cut_mul_self, map_sub, area_mul fun _ => rfl, area_cut] at this
      simpa [k.slim.nonneg i p g, abs_sub_comm, mul_comm (L i)] using this⟩ .zero
  have top := Below.refl.near e
  have g := t.3.mono top
  have y := y.smul (.const (2⁻¹ : ℂ))
  have same : (all R G).Null fun i => cut (W i) * (lab (fun p => w i p) * Y i - (2⁻¹ : ℂ) • Z i) :=
    (((((r.add r.conj).mul t.1.tame).add eq).mul_left (.cut k.slim)).smul (.const (2⁻¹ : ℂ))).congr fun i => by
      simp only [map_sub, map_mul, Loc.conj_cut, Loc.conj_label, Complex.conj_ofReal]
      ext p s; by_cases h : s < W i p <;> simp [cut, h, add_mul, sub_mul]; module
  refine ⟨_, .mono ((Part.evals ⟨k.slim.good, v, .refl, .of_idle (fun i => (Step.lab _).mul (x.step i)) e⟩
    ⟨y, test_near ((k.isTest.mul (test_near t.2 t.1.tame k.slim e)).congr_null same y.step) y.tame t.2.slim e.symm, ?_⟩ top
    fun i p _ => (abs_of_nonneg (z i p)).le)) u, ?_, ((m.const_mul (.const 2⁻¹)).near near.symm).trans (l.near e.symm)⟩
  · exact (((g.mul k.isTest .refl).add ⟨fun i => ((Step.lab _).mul (t.1.step i)).sub (y.step i), _, k.slim, .refl, same⟩).mono (Below.refl.near e.symm)).congr fun _ => by ring
  exact ((((h.const_mul (.const 2⁻¹)).near (𝒯 := all R G) near).void
    (((t.3.smul (.const (-1))).congr (Y := fun i => Y i - X i) (by simp)).mono ((m.const_mul (.const 2⁻¹)).near near.symm))).mono u).congr (fun _ => rfl) (by simp)
    fun i => by simp [ev_nonneg (z i)]

theorem _root_.GaussianTensorProducts.Evals.label_iff (x : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) (k : 𝒯.Label U fun i p => w i p) (g : 𝒯.Good W) (b : Bounded R a)
    (m : ∀ i, ∀ p ∈ 𝒯.good i, |W i p| ≤ a i * U i p) (v : Normed R V) (e : 𝒯.Below W V) (u : Under R V B) :
    Evals R 𝒯.good B (fun i => lab (fun p => w i p) * X i) W y ↔ Evals R 𝒯.good B X (fun i p => w i p * W i p) y := by
  replace x : (all R 𝒯.good).IsTest ϑ X := x.full
  replace k : (all R 𝒯.good).Label U fun i p => w i p := k.full
  have key {W'} (s : (all R 𝒯.good).Slim W') (le : ∀ i p, |W' i p| ≤ |W i p|) :=
    have low : (all R 𝒯.good).Below W' W := below_of_le fun i p _ => le i p
    And.intro (low.trans (below_min l (.of_le_mul b m)))
      (exists_label x (low.trans l) (k.mono s b fun i p g => (le_of_abs_le (le i p)).trans (m i p g)) v (low.trans e))
  obtain ⟨⟨l, _, p, q, r⟩, l', _, p', q', r'⟩ := And.intro (key (add_increment_pos g.full) (by grind)) (key (add_increment_pos g.full.neg) (by grind))
  have s := x.slim.min k.slim
  have p := ((p.sub_right ((k.isTest.mono s k.step (by simp)).mul (x.mono s x.step (by simp))) l l' p').mono u).congr (W' := W) (fun _ => rfl) (by simp) fun _ => rfl
  have q := ((q.sub_right x r r' q').mono u).congr (W' := fun i p => w i p * W i p) (fun _ => rfl) (by simp [← mul_sub]) fun _ => rfl
  exact ⟨fun h => q.err (p.unique h), fun h => p.err (q.unique h)⟩

end GaussianTensorProducts.Values
