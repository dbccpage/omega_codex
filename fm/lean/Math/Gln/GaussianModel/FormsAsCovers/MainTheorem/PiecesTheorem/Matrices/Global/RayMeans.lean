import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.FamilySpan

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Matrix
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_map_left relLength_mono₂ relLength_sup₂ relLength_sup_self relLength_triangle₂ relLength_map_le₂)
open Fintype (card)

section
variable {K A A' V V' : Type} [OpField K] [AddCommGroup A] [Module Kᵐᵒᵖ A] [Module.Finite Kᵐᵒᵖ A] [AddCommGroup A'] [Module Kᵐᵒᵖ A'] [Module.Finite Kᵐᵒᵖ A'] [AddCommGroup V] [Module Kᵐᵒᵖ V]
  [Module.Finite Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [Module.Finite Kᵐᵒᵖ V'] {g : A →ₗ[Kᵐᵒᵖ] V} {g' : A' →ₗ[Kᵐᵒᵖ] V'} {s : V →ₗ[Kᵐᵒᵖ] V'}

omit [Module.Finite Kᵐᵒᵖ V] in
theorem mass_of_bot : mass (⊥ : Submodule Kᵐᵒᵖ V) = 0 := by simp [mass]

def unseen (g : A →ₗ[Kᵐᵒᵖ] V) (Z : Submodule Kᵐᵒᵖ A) (B : Submodule Kᵐᵒᵖ V) : ℝ := xs ⊤ Z - xs ⊤ B + xs ⊤ (g.range ⊔ B)

theorem le_unseen {Z} {B : Submodule Kᵐᵒᵖ V} (l : Z ≤ Submodule.comap g B) (X) : xs (Submodule.map g X) B ≤ xs X Z ∧ xs X Z ≤ xs (X.map g) B + unseen g Z B := by
  have k := relLength_map_left g ⊤ B
  rw [relLength_map_left]; refine ⟨relLength_mono₂ le_rfl l, (relLength_triangle₂ _ (B.comap g) _).trans (add_le_add le_rfl ?_)⟩
  simp only [unseen, relLength_eq_mass_sup_sub, top_sup_eq, Submodule.map_top, sup_eq_left.2 l] at k ⊢; linarith

theorem square_le {Z₀ Z₁ Z Z' N B B'} (p : Z₀ ≤ Submodule.comap g B) (q : Z' ≤ Submodule.comap g' B') (r : B ≤ B'.comap s) (e : (Submodule.map g Z₁).map s ⊔ B' = .map g' Z ⊔ B') :
    |xs (.map s N) B' - xs Z Z'| ≤ unseen g' Z' B' + unseen g Z₀ B + xs (Z₁.map g) (N ⊔ B) + xs (Z₁.map g) (N ⊔ B) + xs N B + -xs Z₁ Z₀ := by
  have k (X Y : Submodule Kᵐᵒᵖ V) : xs (X.map s) B' ≤ xs X (Y ⊔ B) + xs (Y.map s) B' := by
    rw [relLength_map_left, relLength_map_left, ← relLength_sup_self Y]; exact (relLength_triangle₂ ..).trans (add_le_add (relLength_mono₂ le_rfl (sup_le_sup_left r _)) le_rfl)
  have sum : xs N (Z₁.map g ⊔ B) + xs (Z₁.map g) B = xs (Z₁.map g) (N ⊔ B) + xs N B := by simp only [relLength_eq_mass_sup_sub, sup_left_comm N]; ring
  replace e := (relLength_sup_self ..).symm.trans ((congrArg (xs · B') e).trans (relLength_sup_self ..))
  obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (le_unseen p Z₁) (le_unseen q Z)
  rw [abs_le]; constructor <;> linarith [k N (Z₁.map g), k (Z₁.map g) N, relLength_nonneg (Z₁.map g) (N ⊔ B), relLength_nonneg N (Z₁.map g ⊔ B)]

theorem relLength_sup_range_le_sub {X X'} (l : Submodule.map s X ≤ X') (N) : xs X' (N ⊔ s.range) ≤ xs X' N - xs X (N.comap s) := by
  grw [relLength_mono₂ le_rfl (sup_le_sup_left (LinearMap.map_le_range (p := X)) N), ← relLength_map_left]
  simp only [relLength_eq_mass_sup_sub, sup_comm N, ← sup_assoc, sup_eq_left.2 l]; linarith

omit [Module.Finite Kᵐᵒᵖ V] in
theorem layer_top (N) : xs ⊤ N - xs ⊤ (Submodule.comap s N) ≤ xs ⊤ (N ⊔ s.range) := by
  rw [← relLength_map_left, Submodule.map_top, sub_le_iff_le_add, sup_comm, ← relLength_sup_self s.range]; exact relLength_triangle₂ ..

end

section
variable {θ : ℝ × ℝ} {f g : ℝ × ℝ → ℝ} {a b : ℝ}

def ray (θ : ℝ × ℝ) (p : ℝ) (q : ℕ) : ℝ × ℝ := (p, 1) + q • θ

def Mean (θ : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (a : ℝ) : Prop := ∀ b > a, ∀ᶠ Q : ℕ in atTop, ∀ᶠ p : ℝ in atTop, ∑ q ∈ .range Q, f (ray θ p (Q + q + 1)) ≤ b * (Q * p)

theorem ray_succ (p q) : ray θ p q + θ = ray θ p (q + 1) := by rw [ray, ray, succ_nsmul, add_assoc]

theorem tendsto_fast (q) : Tendsto (fun p => (ray θ p q).1) atTop atTop ∧ Tendsto (fun p => (ray θ p q).1 / p) atTop (𝓝 1) :=
  ⟨tendsto_atTop_add_const_right _ _ tendsto_id, (add_zero (1 : ℝ) ▸ (tendsto_id.const_div_atTop (q • θ).1).const_add 1).congr' <|
    (eventually_gt_atTop 0).mono fun p z => by simp [ray, add_div, z.ne']⟩

theorem eventually_ray (z : 0 < θ.2) {P : ℝ × ℝ → Prop} (h : ∀ᶠ s in atTop, ∀ᶠ p in atTop, P (p, s)) : ∀ᶠ Q in atTop, ∀ q ≥ Q, ∀ᶠ p in atTop, P (ray θ p q) :=
  eventually_forall_ge_atTop.2 (((tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_nsmul_const z)).eventually h).mono fun q => (tendsto_fast q).1.eventually)

theorem eventually_rows {P : ℝ × ℝ → Prop} (h : ∀ᶠ v in atTop, P v) : ∀ᶠ s in atTop, ∀ᶠ p in atTop, P (p, s) :=
  let ⟨v, k⟩ := eventually_atTop.1 h; (eventually_ge_atTop v.2).mono fun _ b => (eventually_ge_atTop v.1).mono fun _ a => k _ ⟨a, b⟩

theorem tendsto_back {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] (u : G) : Tendsto (· - u) atTop atTop := (OrderIso.subRight u).tendsto_atTop

namespace Mean

theorem le (h : Mean θ f a) (l : a ≤ b) : Mean θ f b := (h · <| l.trans_lt ·)

theorem add (h : Mean θ f a) (k : Mean θ g b) : Mean θ (fun v => f v + g v) (a + b) := fun c l =>
  ((h ((c + a - b) / 2) (by linarith)).and (k ((c + b - a) / 2) (by linarith))).mono fun _ k => (k.1.and k.2).mono fun _ k => by rw [Finset.sum_add_distrib]; linarith [k.1, k.2]

variable (z : 0 < θ.2)
include z

theorem mono (h : Mean θ g a) (l : ∀ᶠ v in atTop, f v ≤ g v) : Mean θ f a := fun b lt => ((h b lt).and (eventually_ray z (eventually_rows l))).mono fun Q k =>
  (k.1.and ((Finset.range Q).eventually_all.2 fun q _ => k.2 (Q + q + 1) (by omega))).mono fun _ k => (Finset.sum_le_sum k.2).trans k.1

theorem of_le (h : ∀ᶠ s in atTop, ∀ᶠ p in atTop, f (p, s) ≤ a * p) : Mean θ f a := fun b lt => (eventually_ray z (P := fun v => f v ≤ a * v.1) h).mono fun Q k => by
  have all (q) : ∀ᶠ p : ℝ in atTop, f (ray θ p (Q + q + 1)) ≤ b * p := by
    filter_upwards [k (Q + q + 1) (by omega), ((tendsto_fast (θ := θ) (Q + q + 1)).2.const_mul a).eventually_le_const (u := b) (by simpa), eventually_gt_atTop 0] with p x y z
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at y; exact x.trans y
  exact ((Finset.range Q).eventually_all.2 fun q _ => all q).mono fun _ k => (Finset.sum_le_sum k).trans_eq (by simp [mul_left_comm])

theorem of_back (u : ℝ × ℝ) (h : ∀ᶠ s in atTop, ∀ᶠ p in atTop, f (p, s) ≤ a * p) : Mean θ (fun v => f (v - u)) a := fun b lt =>
  let ⟨_, l, k⟩ := exists_between lt
  of_le z (f := fun v => f (v - u)) (((tendsto_back u.2).eventually h).mono fun s h => (((tendsto_back u.1).eventually h).and
    ((tendsto_id.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop (-a * u.1))).mono fun p k => k.1.trans (by linarith [show _ ≤ _ * p from k.2])) b k

theorem difference (h : ∀ᶠ v in atTop, f v / area v ∈ Set.Icc a b) : Mean θ (fun v => f v - f (v - θ)) ((2 * b - a) * θ.2) := fun c lt => by
  filter_upwards [eventually_ray z (eventually_rows (h.and (eventually_ge_atTop 1))), (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 lt)).eventually_gt_atTop (b - a)] with Q k big
  filter_upwards [k Q le_rfl, k (Q + Q) (by omega), eventually_gt_atTop 0, (((tendsto_fast (θ := θ) (Q + Q)).2.const_mul (b * (1 + 2 * Q * θ.2))).sub
    ((tendsto_fast (θ := θ) Q).2.const_mul (a * (1 + Q * θ.2)))).eventually_le_const (u := c * Q) (by linarith)] with p ⟨⟨x, _⟩, l⟩ ⟨⟨_, y⟩, k⟩ pos small
  rw [le_div_iff₀ (one_pos.trans_le (one_le_area l)), area_of (zero_le_one.trans l)] at x; rw [div_le_iff₀ (one_pos.trans_le (one_le_area k)), area_of (zero_le_one.trans k)] at y
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_le_iff₀ (by positivity)] at small
  refine (Finset.sum_congr rfl fun q _ => by rw [sub_eq_of_eq_add (ray_succ ..).symm]; rfl).trans_le ((Finset.sum_range_sub (fun q => f (ray θ p (Q + q))) Q).trans_le ?_)
  simp only [show ∀ q, (ray θ p q).2 = 1 + q * θ.2 by simp [ray], Nat.cast_add, add_zero] at x y ⊢; linarith

end Mean
end

variable {F α β γ ι κ : Type} [OpField F] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] [Fintype κ] {ε : ℝ}

variable (F) in
structure Reduction where
  ring : Subring F
  Λ : Type
  [field : OpField Λ]
  ρ : ring →+* Λ
  proj {α β : Type} [Fintype α] [Fintype β] (z : Matrix α β F) : ∃ π : Matrix α α ring, π.map ring.subtype * z = z ∧ (∃ w : Matrix β α F, z * w = π.map ring.subtype) ∧ Mx.rk (π.map ρ) = Mx.rk z

attribute [instance] Reduction.field

namespace Reduction
variable (C : Reduction F) {z : Matrix α β F} {y : Matrix α γ F}

def red (z : Matrix α β F) := Mx.img ((C.proj z).choose.map C.ρ)

theorem mass_red : mass (C.red z) = Mx.rk z := (mass_img _).trans (C.proj z).choose_spec.2.2

theorem le_red {x : Matrix α γ C.ring} (w : Matrix β γ F) (e : z * w = x.map C.ring.subtype) : Mx.img (x.map C.ρ) ≤ C.red z := by
  rw [← show (C.proj z).choose * x = x from Matrix.map_injective C.ring.subtype_injective (by simp only [Matrix.map_mul, ← e, ← Matrix.mul_assoc, (C.proj z).choose_spec.1]), Matrix.map_mul, Mx.img_mul]
  exact LinearMap.map_le_range

theorem map_red {G : Matrix ι α C.ring} {y : Matrix ι γ F} (w : Matrix γ β F) (e : y * w = G.map C.ring.subtype * z) : (C.red z).map (Mx.lin (G.map C.ρ)) ≤ C.red y := by
  obtain ⟨t, k⟩ := (C.proj z).choose_spec.2.1
  rw [red, ← Mx.img_mul, ← Matrix.map_mul]; exact C.le_red (w * t) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, k, Matrix.map_mul])

omit [Fintype ι] in
theorem red_le {G : Matrix ι α C.ring} (e : G.map C.ring.subtype * z = 0) : C.red z ≤ Submodule.comap (Mx.lin (G.map C.ρ)) ⊥ := by
  obtain ⟨t, k⟩ := (C.proj z).choose_spec.2.1
  have null : G * (C.proj z).choose = 0 := Matrix.map_injective C.ring.subtype_injective (by simp only [Matrix.map_mul, ← k, ← Matrix.mul_assoc, e]; simp)
  rintro _ ⟨x, rfl⟩; exact (mulVec_mulVec ..).trans (by rw [← Matrix.map_mul, null]; simp)

theorem relLength_red_le {x : Matrix α γ C.ring} (e : Mx.rk (x.map C.ρ) = Mx.rk (x.map C.ring.subtype)) : xs (C.red z) (Mx.img (x.map C.ρ)) ≤ xs (Mx.img z) (Mx.img (x.map C.ring.subtype)) := by
  classical
  rw [relLength_eq_mass_sup_sub, relLength_eq_mass_sup_sub, mass_img, mass_img, e, ← Mx.img_fromCols z, mass_img, ← C.mass_red (z := fromCols z _)]
  refine sub_le_sub_right (mass_mono (sup_le ?_ (C.le_red (x := x) (fromRows 0 1) (by simp [fromCols_mul_fromRows])))) _
  simpa using C.map_red (z := z) (G := 1) (y := fromCols z (x.map C.ring.subtype)) (fromRows 1 0) (by simp [fromCols_mul_fromRows])

theorem square {α' β' δ : Type} [Fintype α'] [Fintype β'] [Fintype δ] [DecidableEq α] {G : Matrix ι α C.ring} {G' : Matrix κ α' C.ring} {S : Matrix κ ι C.ring} {J : Matrix α' α C.ring}
    {J' : Matrix α α' C.ring} {x : Matrix ι δ C.ring}
    {z' : Matrix α' β' F} (comm : G' * J = S * G) (inv : J' * J = 1) (null : G.map C.ring.subtype * z = 0) (null' : G'.map C.ring.subtype * z' = 0)
    (large : card α ≤ Mx.rk (G.map C.ρ) + Mx.rk z + 2 * ε) (large' : card α' ≤ Mx.rk (G'.map C.ρ) + Mx.rk z' + 2 * ε) (e : Mx.rk (x.map C.ρ) = Mx.rk (x.map C.ring.subtype))
    (near : Close ε (Mx.img (x.map C.ring.subtype)) (Mx.img (G.map C.ring.subtype * y))) :
    |Mx.rk ((S * x).map C.ρ) - xs (C.red (J.map C.ring.subtype * fromCols y z)) (C.red z')| ≤ 7 * ε := by
  classical
  have eq : (C.red (fromCols y z)).map (Mx.lin (J.map C.ρ)) = C.red (J.map C.ring.subtype * fromCols y z) := (C.map_red 1 (Matrix.mul_one _)).antisymm <| by
    obtain ⟨t, k⟩ := (C.proj (J.map C.ring.subtype * fromCols y z)).choose_spec.2.1
    have back : fromCols y z * t = (J' * (C.proj (J.map C.ring.subtype * fromCols y z)).choose).map C.ring.subtype := by
      rw [Matrix.map_mul, ← k, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, inv]; simp
    refine le_trans (le_of_eq ?_) (Submodule.map_mono (C.le_red t back))
    rw [← Mx.img_mul, ← Matrix.map_mul]
    exact congrArg (Mx.img <| Matrix.map · C.ρ) (Matrix.map_injective C.ring.subtype_injective (k.symm.trans (by rw [Matrix.mul_assoc, back]; exact Matrix.map_mul.symm)))
  have k := square_le (s := Mx.lin (S.map C.ρ)) (N := Mx.img (x.map C.ρ)) (Z₁ := C.red (fromCols y z)) (Z := C.red (J.map C.ring.subtype * fromCols y z)) (C.red_le null) (C.red_le null') bot_le
    (by simp only [← eq, ← Submodule.map_comp, ← Mx.lin_mul, ← Matrix.map_mul, comm])
  have l := (relLength_mono₂ (C.map_red (z := fromCols y z) (G := G) (y := G.map C.ring.subtype * y) (fromCols 1 0) (by simp only [mul_fromCols, null, Matrix.mul_one, Matrix.mul_zero])) le_rfl).trans
    ((C.relLength_red_le e).trans near.2)
  have t : mass _ ≤ _ + mass _ := relLength_triangle₂ (C.red (fromCols y z)) (C.red z) ⊥
  have m := (abs_le.1 near.abs_le).2
  simp only [← Mx.img_mul (S.map _), ← Matrix.map_mul, unseen, sup_bot_eq, relLength_eq_mass_sup_sub ⊤, top_sup_eq, relLength_eq_mass_sup_sub _ ⊥, mass_of_bot,
    mass_img, mass_red, sub_zero] at k t m
  have top (ι : Type) [Fintype ι] : mass (⊤ : Submodule C.Λᵐᵒᵖ (ι → C.Λ)) = card ι := by simpa [Mx.img] using (mass_img (1 : Matrix ι ι C.Λ)).trans Mx.rk_one
  linarith [rk_cols y null, top α, top α', show mass (Mx.lin (G.map C.ρ)).range = _ from mass_img (G.map C.ρ), show mass (Mx.lin (G'.map C.ρ)).range = _ from mass_img (G'.map C.ρ)]

end FormsAsCovers.Summit.Prime.Yoneda.Reduction
