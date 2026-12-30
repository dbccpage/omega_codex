import Gln.GaussianModel.TensorProducts.LocalCalculus.LinearChoice

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Theory NNReal Filter

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R : ι → ℝ}

inductive Exact (𝒯 : Theory R P) : (ι → Loc P) → Prop
  | base {f φ} : Scal 𝒯 f → IsBoundedMinCombination 𝒯 φ → (∀ i p, ∀ s ≥ 0, ∫ t in 0..s, f i p t = φ i p s) → Exact 𝒯 fun i => scal (f i)
  | dv {X u} : Exact 𝒯 X → 𝒯.Actual u → Exact 𝒯 fun i => X i * dv (u i)

variable {𝒯 : Theory R P} {X Y : ι → Loc P} {U ϑ m : ι → P → ℝ} {S : ι → Set P}

namespace Exact

theorem step (h : Exact 𝒯 X) (i) : Step (X i) := by
  induction h with
  | base s => exact s.step i
  | dv _ _ a => exact a.mul (.dv _)

theorem comp (h : Exact 𝒯 X) (g : κ → ι) : Exact (𝒯.comp g) fun k => X (g k) := by
  induction h with
  | base s a e => exact .base (s.comp g) (a.comp g) fun _ => e _
  | dv _ u a => exact a.dv (u.comp g)

theorem smul {c : ι → ℂ} (h : Exact 𝒯 X) (b : Bounded R c) : Exact 𝒯 fun i => c i • X i := by
  induction h with
  | @base f _ s a e => simpa only [map_smul] using base (f := fun i => c i • f i) ((Scal.const b).mul s) (a.smul b) fun i p s z => by simp [e i p s z]
  | dv _ g a => simpa only [smul_mul_assoc] using a.dv g

theorem cut (h : Exact 𝒯 X) (a : 𝒯.Actual U) (v : 𝒯.Vertical U) (z : ∀ i p, 0 ≤ U i p) : Exact 𝒯 fun i => GaussianTensorProducts.cut (U i) * X i := by
  induction h with
  | base s r e =>
    simp only [cut_eq, ← map_mul]
    exact base ((Scal.cut ⟨a.good, v, fun i p _ => z i p⟩).mul s) (r.stop a v z) fun i p s o => (integral_ind_mul _ (z i p) o).trans (e i p _ (le_min o (z i p)))
  | dv _ g a => simpa only [mul_assoc] using a.dv g

end Exact

theorem Hull.pull {M} [AddCommGroup M] {B : Pred ι M} {y : ι → M} (st : Stable B) (a : κ → ι) (h : Hull R B (fun i => i) y) :
    Hull (fun k => R (a k)) (fun _ e => B fun k => a (e k)) (fun k => k) fun k => y (a k) := by
  refine stable st a h (fun μ e y => ∀ g : μ → κ, e = (fun k => a (g k)) → Hull (fun k => R (a k)) (fun _ e => B fun k => a (e k)) g y)
    ⟨fun x y g e => closed.add (x g e) (y g e), fun y b x g e => ?_⟩ (fun _ _ _ h _ e => base (e ▸ h)) _ rfl
  subst e; exact closed.sum y b (x _ rfl)

theorem exact_of_solid (h : 𝒯.Solid X) : Hull R (fun _ e => Exact (𝒯.comp e)) (fun i => i) X := by
  suffices ∀ Y, Hull R (fun _ e => Exact (𝒯.comp e)) (fun i => i) Y → Hull R (fun _ e => Exact (𝒯.comp e)) (fun i => i) fun i => X i * Y i from
    (this _ (.base (Exact.base (f := fun _ => 1) (.const (.const 1)) .id (by simp)))).congr (by simp)
  intro Y y
  induction h with
  | @const _ _ _ c b => exact y _ (Hull.closed.comap fun i => .mulLeft (algebraMap ℂ _ (c i))) fun _ e _ h => .base (by simpa [Algebra.smul_def] using Exact.smul h (b.comp e))
  | @dv _ _ _ u g => exact y _ (Hull.closed.comap fun i => .mulLeft (dv (u i))) fun _ e _ h => .base (by simpa [mul_comm] using Exact.dv h (g.comp e))
  | @cut _ _ _ U a v z => exact y _ (Hull.closed.comap fun i => .mulLeft (cut (U i))) fun _ e _ h => .base (Exact.cut h (a.comp e) (v.comp e) fun _ => z _)
  | add _ _ a b => exact (Hull.closed.add (a Y y) (b Y y)).congr fun _ => (add_mul ..).symm
  | mul _ _ a b => exact (a _ (b Y y)).congr fun _ => (mul_assoc ..).symm
  | @sum_finset _ _ _ _ _ X b _ a =>
    exact (Hull.closed.sum (fun i a => X i a * Y i) b (Hull.anchor (a := Sigma.fst) (a (fun x => Y x.1) (Hull.pull (fun _ _ _ _ g h => Exact.comp h g) Sigma.fst y)))).congr fun _ => (sum_mul ..).symm

theorem Exact.eventually {e : κ → ι} {X ϑ} (h : Exact (𝒯.comp e) X) (fib : Fibres R e) (b : (𝒯.comp e).Slim ϑ) (σ) :
    Core (𝒯.comp e) ϑ (fun _ _ => 0) (fun _ => .univ) (fun k x => eval (x σ ·) (X k)) ∧
      ∀ᶠ r in late 𝒯, Core (𝒯.comp e) ϑ (fun _ _ => 0) (fun _ => ∅) fun k x => r.ev (e k) (x σ) (GaussianTensorProducts.cut (ϑ k) * X k) - eval (x σ ·) (X k) := by
  induction h with
  | @base f φ s a eq =>
    have val (k) (W : P → ℝ≥0) : eval (W ·) (scal (f k)) = complexFunctionClass fun p => φ k p (W p) := by
      simpa [eval, eq] using congrArg (Poly.lift complexFunctionClass) (Loc.total_cut (W ·) (fun p => s.integrable k p 0) 1)
    simp only [val]
    refine ⟨.core_of_isBoundedMinCombination a .zero (by simp) σ, (((Scal.cut b).mul s).eventually fib).mono fun r x => ?_⟩
    obtain ⟨δ, d, l⟩ := x.below b
    refine (Core.core_of_isBoundedMinCombination (a := fun k p => δ k * majorant p) (x.isBoundedMinCombination₂.add (a.smul (.const (-1))))
      (.below_of_isNegligibleAtGoodPlaces ⟨_, d.abs, fun k p _ => by simp [abs_of_pos (majorant_pos p)]⟩) (fun k p g _ t o => ?_) σ).congr fun k x => ?_
    · have := l k p g t o
      simp only [Pi.mul_apply, ind, integral_ind_mul _ (b.nonneg k p g) o.1, min_eq_left o.2, eq k p t o.1] at this
      rw [norm_sub_rev] at this; simpa [← sub_eq_add_neg] using this
    rw [cut_eq, ← map_mul, ← mul_one (scal _), ← map_one poly, r.ev_scal, map_one, mul_one, ← map_sub]
    congr with p; simp [← sub_eq_add_neg]; rfl
  | @dv X u h g ih =>
    have val (k W) : eval W (X k * GaussianTensorProducts.dv (u k)) = eval W (X k) * cl (u k) := by
      simpa [eval, mul_assoc, GaussianTensorProducts.dv, divisorCondition] using congrArg (Poly.lift complexFunctionClass) (((Step.cut W).mul (h.step k)).total_mul (gen (u k)))
    simp only [val]
    refine ⟨ih.1.fixed g, ?_⟩
    filter_upwards [ih.2, eventually_gen fib g .refl] with r a c
    refine ((a.fixed g).add (c (a.forget.add ih.1))).congr fun k x => ?_
    rw [← mul_assoc, show GaussianTensorProducts.dv (u k) = poly (gen (u k)) from rfl, r.ev_mul _ _ ((Step.cut _).mul (h.step k))]; ring

theorem Core.closed : Closed R fun _ e => Core (𝒯.comp e) (fun k => ϑ (e k)) (fun k => m (e k)) fun k => S (e k) :=
  ⟨Core.add, fun y b a => Hull.closed.sum y b (Hull.anchor (a := Sigma.fst) a)⟩

theorem core_of_solid (h : 𝒯.Solid X) (b : 𝒯.Slim ϑ) (σ) : Core 𝒯 ϑ (fun _ _ => 0) (fun _ => .univ) fun i x => eval (x σ ·) (X i) :=
  exact_of_solid h _ ((Core.closed (𝒯 := 𝒯) (ϑ := ϑ) (m := fun _ _ => 0) (S := fun _ => .univ)).comap fun _ => .pi fun x => (eval (x σ ·)).toAddMonoidHom)
    fun _ e _ h => (Exact.eventually (𝒯 := 𝒯.comp e) (e := fun k => k) h .id (b.comp e) σ).1

theorem eventually_solid (h : 𝒯.Solid X) (b : 𝒯.Slim ϑ) (σ) :
    ∀ᶠ r in late 𝒯, Core 𝒯 ϑ (fun _ _ => 0) (fun _ => ∅) fun i x => r.ev i (x σ) (cut (ϑ i) * X i) - eval (x σ ·) (X i) :=
  exact_of_solid h _ (Closed.eventually fun r : Section 𝒯 => (Core.closed (𝒯 := 𝒯) (ϑ := ϑ) (m := fun _ _ => 0) (S := fun _ => ∅)).comap fun i =>
    .pi fun x => (r.ev i (x σ) ∘ₗ .mulLeft ℂ (cut (ϑ i)) - eval (x σ ·)).toAddMonoidHom) (fun _ e _ h f => (Exact.eventually h f (b.comp e) σ).2) .id

theorem eventually_off (h : 𝒯.NullOff S X) (b : 𝒯.Slim ϑ) : ∀ᶠ r in late 𝒯, Certified 𝒯 ϑ S fun i x => r.ev i (x true) (X i) := by
  obtain ⟨Y, y, z⟩ := h
  have c := Closed.eventually (F := late 𝒯) fun r => (Certified.closed (𝒯 := 𝒯) (ϑ := ϑ) (S := S)).comap fun i => .pi fun x => (r.ev i (x true)).toAddMonoidHom
  refine ((terms_of_lives y ϑ _ c (fun _ e _ h f => ?_) .id).and (terms_of_null z b _ c (fun _ e _ ⟨_, _, _, k, h, eq⟩ f => ?_) .id)).mono
    fun r h => (Certified.add h.1 h.2).congr fun _ _ => (map_add (r.ev _ _) ..).symm.trans (by rw [add_sub_cancel])
  · exact (Term.eventually f h (b.comp e)).mono fun _ a => (a true).certified .zero
  filter_upwards [h.eventually f (b.comp e), k.eventually f] with r x y
  exact (y ((x true).mono fun _ _ _ => False.elim)).congr fun k _ => by rw [eq]; exact (r.ev_mul _ _ (h.step k) _).symm

def Term₂ (𝒯 : Theory R P) (ϑ : ι → P → ℝ) (F : ι → P → ℝ≥0 → Loc P) : Prop := ∃ m a b e S X Y, Kill 𝒯 m e ∧ 𝒯.Below a m ∧ 𝒯.Below b m ∧
  Term 𝒯 ϑ a S X ∧ Term 𝒯 ϑ b (fun i => (S i)ᶜ) Y ∧ ∀ i, F i = Loc.tensor (X i) (Y i * poly (e i))

def tensorHom : Loc P →+ Loc P →+ P → ℝ≥0 → Loc P :=
  .mk' (fun X => .mk' (Loc.tensor X) fun _ _ => by ext; exact mul_add ..) fun _ _ => by ext; exact add_mul ..

theorem terms_of_null₂ {F} (h : 𝒯.Null₂ F) (b : 𝒯.Slim ϑ) : Hull R (fun _ e => Term₂ (𝒯.comp e) fun k => ϑ (e k)) (fun i => i) F := by
  induction h with
  | left x y =>
    refine (terms_of_null x b).mul (terms_of_tame y ϑ) tensorHom stable_nullTerms stable_terms fun _ _ _ _ ⟨m, e, _, k, x, eq⟩ y =>
      ⟨m, _, _, e, _, _, _, k, .refl, .zero, x, y.mono fun _ _ _ _ => id, fun i => ?_⟩
    ext; simp [tensorHom, Loc.tensor, eq]; ring
  | right x y =>
    exact (terms_of_tame x ϑ).mul (terms_of_null y b) tensorHom stable_terms stable_nullTerms fun _ _ _ _ x ⟨m, e, _, k, y, eq⟩ =>
      ⟨m, _, _, e, _, _, _, k, .zero, .refl, x, y.mono fun _ _ _ => False.elim, fun i => congrArg _ (eq i)⟩
  | apart x y =>
    exact (terms_of_lives x ϑ).mul (terms_of_lives y ϑ) tensorHom stable_terms stable_terms fun _ _ _ _ x y =>
      ⟨_, _, _, _, _, _, _, .inl ⟨.zero, rfl⟩, .zero, .zero, x, y, by simp [tensorHom]⟩
  | add _ _ x y => exact Hull.closed.add (x b) (y b)
  | sum_finset c _ a => exact Hull.closed.sum _ c (Hull.anchor (a := Sigma.fst) (a (b.comp _)))

theorem eventually_symm (h : 𝒯.Null₂ fun i => Loc.tensor (X i) (Y i) - Loc.tensor (Y i) (X i)) (sx : ∀ i, Step (X i)) (sy : ∀ i, Step (Y i)) (b : 𝒯.Slim ϑ) :
    ∀ᶠ r in late 𝒯, Certified 𝒯 ϑ (fun _ => ∅) fun i x => r.ev i (x true) (X i) * r.ev i (x false) (Y i) - r.ev i (x true) (Y i) * r.ev i (x false) (X i) := by
  choose E val using fun (r : Section 𝒯) i (x : Bool → P → ℝ≥0) => r.exists_ev₂ i (x true) (x false)
  refine (terms_of_null₂ h b _ (Closed.eventually (F := late 𝒯) fun r => (Certified.closed (𝒯 := 𝒯) (ϑ := ϑ) (S := fun _ => ∅)).comap fun i => .pi (E r i)) ?_ .id).mono
    fun r h => Certified.congr h fun i x => (map_sub (E r i x) ..).trans (by rw [val _ _ _ _ _ (sx i) (sy i), val _ _ _ _ _ (sy i) (sx i)])
  rintro κ e F ⟨m, _, _, ε, S, X, Y, k, l, l', x, y, eq⟩ f
  filter_upwards [x.eventually f (b.comp e), y.eventually f (b.comp e), k.eventually f] with r u v w
  refine (w ((((u true).below l).mul ((v false).below l')).mono fun _ _ _ h => h.2 h.1)).congr fun k z => Eq.trans ?_ (congrArg (E r _ z) (eq k)).symm
  rw [val _ _ _ _ _ (x.step k) ((y.step k).mul (.poly _)), r.ev_mul _ _ (y.step k), mul_assoc]

theorem solid_certificate (h : 𝒯.Solid X) (b : 𝒯.Slim ϑ) (e : 𝒯.NullOff S fun i => cut (ϑ i) * X i) : 𝒯.Cert S ϑ fun i W _ => eval W (X i) := by
  obtain ⟨r, x, y⟩ := ((eventually_off e b).and (eventually_solid h b true)).exists
  exact Certified.cert ((x.add (((y.smul (.const (-1))).mono fun _ _ _ => False.elim).certified .zero)).congr fun _ _ => by module)

theorem solid_certificate_symm (h : 𝒯.Solid X) (e : 𝒯.IsTest ϑ X) : 𝒯.Cert (fun _ => ∅) ϑ fun i W W' => cl W' * eval W (X i) - cl W * eval W' (X i) := by
  have one : 𝒯.Solid fun _ => 1 := by simpa using Solid.const (𝒯 := 𝒯) (.const 1)
  have val (W : P → ℝ≥0) : eval (W ·) 1 = cl (W ·) := by simpa [eval] using congrArg (Poly.lift complexFunctionClass) (Loc.total_cut_mul_label (W ·) fun _ => 1)
  have key {X Y} (x : 𝒯.Solid X) (y : 𝒯.Solid Y) := ((eventually_solid x e.slim true).and (eventually_solid y e.slim false)).mono fun r h =>
    ((h.1.mul (h.2.forget.add (core_of_solid y e.slim false))).mono fun _ _ _ => And.left).add (((core_of_solid x e.slim true).mul h.2).mono fun _ _ _ => And.right)
  obtain ⟨r, x, y, z⟩ := ((eventually_symm e.hidden e.tame.step (fun _ => .cut _) e.slim).and ((key h one).and (key one h))).exists
  exact Certified.cert ((x.add ((z.sub y).certified .zero)).congr fun _ _ => by simp only [val, mul_one]; ring)

end GaussianTensorProducts.Calculus
