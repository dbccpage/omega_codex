import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LiftedMinimisers

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e m C k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {K : Rounding F.first}
  {Δ : Deform F} {g t s : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {u τ ω ε M : ℝ} {B : Finset ℚ≥0} {b₀ b₁ : ℚ≥0} {n : Fin m → ℚ≥0} {r : Fin m → Point}

theorem abs_sum_nodes {f w : Fin m → ℝ} {x : ℝ} (c : Fin m → ℝ) (size : ∀ i, w i ∈ Set.Ioc 0 M) (h : ∀ i, |f i / w i - x| ≤ ε) :
    |∑ i, c i * f i - (∑ i, c i * w i) * x| ≤ (∑ i, |c i|) * (M * ε) := by
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [show c i * f i - c i * w i * x = c i * (w i * (f i / w i - x)) by field_simp [(size i).1.ne'], abs_mul, abs_mul, abs_of_pos (size i).1]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (size i).2 (h i) (abs_nonneg _) ((size i).1.le.trans (size i).2)) (abs_nonneg _)

theorem Follows.price {c : Lat.Copy E E'} {N R I I'} (h : Follows (K := K) c g N R) (a : Copies c g I I') :
    price (K.family E') g I' R = price (K.family E) g I N ∧ exc g R I' = exc g N I :=
  let ⟨_, _, b, x, y⟩ := h.first
  ⟨(price_discrepancy_congr (.refl _) y).trans ((a.price b).trans (price_discrepancy_congr (.refl _) x.symm)), (y.exc (.refl _)).trans ((b.exc a.3 (a.2.bot_le (fine ..))).trans (x.symm.exc (.refl _)))⟩

theorem AgreesWithFirmAt.mono {I : (K.on E).Part} (h : AgreesWithFirmAt Δ g u I τ) (l : τ ≤ ε) : AgreesWithFirmAt Δ g u I ε := h.imp fun _ k => ⟨k.1, k.2.mono l⟩

theorem StaysAt.mono {T I : (K.on E).Part} (h : StaysAt Δ g u T I τ) (l : τ ≤ ε) : StaysAt Δ g u T I ε := h.imp fun _ k => ⟨k.1, k.2.mono l⟩

structure Carried (e : ℕ) (g : Point) (B : Finset ℚ≥0) (b₁ : ℚ≥0) (Z : ∀ b, Fin q → (K.on E).Scalar ((b - b₀) • ray)) (π : ∀ n, Shifted (E.M n) 0) (c : Lat.Copy E E')
    (V : (K.on E).Part) (U : (K.on E').Part) (N : (K.on E).Sub) (R : (K.on E').Sub) (ξ : ℝ) : Prop where
  slice : IsSlice e (K.family E) g B b₀ Z b₁ (crown K π) V N ξ
  le : V ≤ crown K π
  nonneg : 0 ≤ ξ
  copies : Copies c (g + b₀ • ray) V U
  follows : Follows c (g + b₀ • ray) (principal N) (principal R ⊔ (K.family E').bot)
  inside : R ≤ part K fun n => c.hom (π n)

variable {Z : ∀ b, Fin q → (K.on E).Scalar ((b - b₀) • ray)} {π : ∀ n, Shifted (E.M n) 0} [fits : ∀ E, Δ.Fits (K.family E)]

namespace Carried

variable {c : Lat.Copy E E'} {V : (K.on E).Part} {U : (K.on E').Part} {N : (K.on E).Sub} {R : (K.on E').Sub} {ξ : ℝ} {b : ℚ≥0} (h : Carried e g B b₁ Z π c V U N R ξ)
include h

theorem sweep (l : b₀ ≤ b) : Copies c (g + b • ray) (sweep (Z b) V ⊔ (K.family E).bot) (swept c (Z b) U) := add_ray g l ▸ h.copies.sweep (Z b) (ray_slow _)

theorem follows_add_smul_ray (l : b₀ ≤ b) : Follows c (g + b • ray) (principal N) (principal R ⊔ (K.family E').bot) := add_ray g l ▸ h.follows.add _

theorem sits (t) : Sits t (principal R) (principal (part K (corner c))) := (sits_corner K c π t).mono (Order.Ideal.principal_le_iff.2 h.inside) le_rfl

theorem sits_crown (l : b₀ ≤ b) : Sits (g + b • ray) (swept c (Z b) U) (crown K fun n => c.hom (π n)) :=
  (h.sweep l).sits_of (copies_crown c π (h.sweep l).1.has) (.of_le (sup_le (((sweep_le (Z b) V).trans (span_le _ V)).trans h.le) le_sup_right))

theorem near (i : b ∈ B) (l : b₀ ≤ b) (size : (b : ℝ) ^ e ≤ M) : exc (g + b • ray) (principal R ⊔ (K.family E').bot) (swept c (Z b) U) ≤ ξ * M ∧
    price (K.family E') (g + b • ray) (swept c (Z b) U) (principal R ⊔ (K.family E').bot) ≤ 2 * (ξ * M) := by
  obtain ⟨x, y⟩ := (h.follows_add_smul_ray l).price (h.sweep l)
  obtain ⟨p, q⟩ := h.slice.price (fine K E) i l
  have := mul_le_mul_of_nonneg_left size h.nonneg
  exact ⟨y.trans_le (((le_add_of_nonneg_right (excess_nonneg₃ ..)).trans p).trans this), x.trans_le (q.trans (by linarith))⟩

theorem agreesWithFirmAt_chain_lift (low : IsLowInEveryCopy K Δ (g + b₀ • ray) u U τ) (m : u ∈ Set.Icc 0 (steep d)) (i : b ∈ B) (l : b₀ ≤ b) (size : (b : ℝ) ^ e ≤ M) :
    AgreesWithFirmAt Δ (g + b • ray) u (principal R ⊔ (K.family E').bot) (q * τ + steep d * (2 * (ξ * M))) :=
  ((h.follows_add_smul_ray l).agreesWithFirmAt_of_follows (h.sweep l) (add_ray g l ▸ low.swept (c := c) (Z b) (ray_slow _)) m).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (((h.follows_add_smul_ray l).price (h.sweep l)).1.ge.trans (h.near i l size).2) (steep_pos d).le))

end Carried

namespace Lift

variable (L : Lift s m C ν E₁ E') {c₁ : Lat.Copy E E₁} (row : ∀ i, r i + i.1 • s = t + m • s) (lin : IsLinear K Δ) (z : s .slow = 0) (has : ∀ i, (K.family E').Has (r i))
  (p : (K.family E').Has (t + m • s)) (node : ∀ i, r i + m • s = g + n i • ray) (mem : ∀ i, n i ∈ B) (le : ∀ i, b₀ ≤ n i) (size : ∀ i, (n i : ℝ) ^ e ∈ Set.Ioc 0 M)
include row lin z has p node mem le size

theorem firmAt_off {V U N R ξ x} (h : Carried e g B b₁ Z π (c₁.trans L.copy) V U N R ξ) (low : IsLowInEveryCopy K Δ (g + b₀ • ray) u U τ) (slope : u ∈ Set.Icc 0 (steep d))
    (y : x .slow = 0) (far : ∀ i, g + b₀ • ray + d • x ≤ g + n i • ray) (σ) :
    AgreesWithFirmAt Δ (t + m • s + x) u (principal (L.sub K σ R) ⊔ (K.family E').bot) (m * ((d + 1 : ℕ) * (q * τ + steep d * (2 * (ξ * M))))) := by
  rw [add_right_comm]
  refine L.firmAt (r := (r · + x)) (fun i => by rw [add_right_comm, row, add_right_comm]) lin z (has · |>.add x) (add_right_comm t _ x ▸ p.add x) σ
    (fun _ => (sits_corner K L.copy _ _).mono (Order.Ideal.principal_le_iff.2 h.inside) le_rfl) fun i => ?_
  obtain ⟨w, gen⟩ := h.slice.early.exists_sweep (far i)
  rw [add_right_comm, node]; exact (h.follows_add_smul_ray (le i)).sweep (h.agreesWithFirmAt_chain_lift low slope (mem i) (le i) (size i).2) slope y gen

variable {V : ℕ → (K.on E).Part} {U : ℕ → (K.on E').Part} {N : ℕ → (K.on E).Sub} {R : ℕ → (K.on E').Sub} {ξ y : ℕ → ℝ} {c : Fin m → ℝ} {γ : ℝ}
  (total : k * ω = steep d - (steep d)⁻¹) (h : ∀ j < k, Carried e g B b₁ Z π (c₁.trans L.copy) (V j) (U j) (N j) (R j) (ξ j))
include total h

omit p in
theorem sum_le (deficit : |slack Δ (K.family E) (g + b₀ • ray) ω k (crown K π) V / b₀ ^ e| ≤ ε)
    (hom : ∀ i, |whole Δ (K.family E) (g + n i • ray) (steep d)⁻¹ (crown K π) / n i ^ e - whole Δ (K.family E) (g + b₀ • ray) (steep d)⁻¹ (crown K π) / b₀ ^ e| ≤ ε)
    (length : ∀ j < k, ∑ σ, exc (t + m • s) (principal (part K fun n => L.hom σ (c₁.hom (π n)))) (principal (L.sub K σ (R j))) ≤
      ∑ i, c i * exc (g + n i • ray) (crown K π) (principal (N j)) + y j) :
    ω * ∑ j ∈ range k, ∑ σ, exc (t + m • s) (crown K fun n => L.hom σ (c₁.hom (π n))) (L.image K σ fun i => swept (c₁.trans L.copy) (Z (n i)) (U j)) ≤
      ω * ∑ j ∈ range k, y j + (2 * m + ∑ i, |c i|) * M * (ω * ∑ j ∈ range k, ξ j) + 2 * (∑ i, |c i|) * M * ε +
        ∑ i, c i * whole Δ (K.family E) (g + n i • ray) (steep d)⁻¹ (crown K π) := by
  have each j (l : j ∈ range k) : ∑ σ, exc (t + m • s) (crown K fun n => L.hom σ (c₁.hom (π n))) (L.image K σ fun i => swept (c₁.trans L.copy) (Z (n i)) (U j)) ≤
      y j + (2 * m + ∑ i, |c i|) * M * ξ j + (∑ i, c i * n i ^ e) * (exc (g + b₀ • ray) (crown K π) (V j) / b₀ ^ e) := by
    replace h := h j (mem_range.1 l)
    have one σ := (excess_triangle₃ (t + m • s) (crown K fun n => L.hom σ (c₁.hom (π n))) _ (L.image K σ fun i => swept (c₁.trans L.copy) (Z (n i)) (U j))).trans (add_le_add
      (excess_sup_sup_le₂ ..) (((L.image_sub σ row lin z has fun _ => (sits_corner K L.copy _ _).mono (Order.Ideal.principal_le_iff.2 h.inside) le_rfl).exc (.refl _)).ge.trans
        ((L.excess_image_le_sum K σ row ..).trans (sum_le_card_nsmul _ _ _ fun i _ => (node i).symm ▸ (h.near (mem i) (le i) (size i).2).1))))
    have a := length j (mem_range.1 l)
    simp only [Fintype.sum_bool, excess_self₂, card_fin, nsmul_eq_mul (α := ℝ)] at a one ⊢
    linarith [one true, one false, le_of_abs_le (abs_sum_nodes c size fun i => h.slice.length _ (mem i))]
  have a := mul_le_mul_of_nonneg_left (sum_le_sum each) (step_pos total).1.le
  have b := neg_le_of_abs_le (abs_sum_nodes (f := fun _ => 0) c size fun i => by rwa [zero_div, zero_sub, abs_neg] :
    |_ - _ * (slack Δ (K.family E) (g + b₀ • ray) ω k (crown K π) V / b₀ ^ e)| ≤ _ * (M * ε))
  have x := neg_le_of_abs_le (abs_sum_nodes c size hom)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div] at a
  rw [whole.eq_1 _ _ (g + b₀ • ray)] at x
  simp only [mul_zero, sum_const_zero, slack, div_eq_mul_inv] at a b x; linarith

theorem staysAt (proj : IsProj π) (mono : Monotone V) (zero : V 0 = (K.family E).bot) (low : ∀ j < k, IsLowInEveryCopy K Δ (g + b₀ • ray) ((steep d)⁻¹ + j * ω) (U j) τ)
    (small : ω * ∑ j ∈ range k, ∑ σ, exc (t + m • s) (crown K fun n => L.hom σ (c₁.hom (π n))) (L.image K σ fun i => swept (c₁.trans L.copy) (Z (n i)) (U j)) +
      2 * ((k + 1) * (m * (q * τ))) ≤ γ + ∑ σ, whole Δ (K.family E') (t + m • s) (steep d)⁻¹ (crown K fun n => L.hom σ (c₁.hom (π n)))) (σ) {j} (l : j < k) :
    StaysAt Δ (t + m • s) ((steep d)⁻¹ + j * ω) (crown K fun n => L.hom σ (c₁.hom (π n))) (principal (L.sub K σ (R j)) ⊔ (K.family E').bot)
      (γ + steep d * (m * (2 * (ξ j * M)))) := by
  have top j l i := (node i).symm ▸ (h j l).sits_crown (le i)
  have best := L.stays row lin z has p (proj.copy c₁) total (U := fun j i => swept (c₁.trans L.copy) (Z (n i)) (U j))
    (fun i => (node i).symm ▸ ((h 0 l.pos).sweep (le i)).sits_of (copies_bot ((h 0 l.pos).sweep (le i)).1.has)
      (.of_le (sup_le (((sweep_le _ _).trans (span_le _ _)).trans zero.le) le_rfl)))
    (fun a b x y i => (node i).symm ▸ ((h a (x.trans_lt y)).sweep (le i)).sits_of ((h b y).sweep (le i))
      (.of_le (sup_le_sup_right (sup_mono_fun fun w _ => (Z (n i) w).endo.gc.monotone_l (mono x)) _)))
    (fun j l i => ⟨top j l i, (node i).symm ▸ add_ray g (le i) ▸ (low j l).swept (c := c₁.trans L.copy) (Z (n i)) (ray_slow _)⟩) small σ l
  replace h := h j l
  choose D D' copies _ agree using fun i => ((node i).symm ▸ h.follows_add_smul_ray (le i) : Follows _ (r i + m • s) _ _).first
  have inside i : Sits (r i + m • s) (D' i) (crown K fun n => L.copy.hom (c₁.hom (π n))) :=
    (agree i).2.mono le_rfl (sup_le_sup_right (Order.Ideal.principal_le_iff.2 h.inside) _)
  have up t := (sits_corner K L.copy (fun n => c₁.hom (π n)) t).sup (.of_le (le_refl (K.family E').bot))
  refine ⟨_, (L.image_sub σ row lin z has fun _ => (sits_corner K L.copy _ _).mono (Order.Ideal.principal_le_iff.2 h.inside) le_rfl).symm.trans (L.agree_image K σ row agree),
    (best.near (L.def_image σ row z p has (copies · |>.2)) ((L.sits_image K σ row inside).trans (L.image_crown row lin z has σ).1) (slope_mem total l.le)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (steep_pos d).le))⟩
  refine (L.price_discrepancy_image_le_sum row lin z has σ fun i => List.forall_mem_cons.2 ⟨⟨le_sup_right, (top j l i).trans (up _)⟩,
    List.forall_mem_singleton.2 ⟨(copies i).2.bot_le (fine ..), (inside i).trans (up _)⟩⟩).trans ((sum_le_card_nsmul _ _ (2 * (ξ j * M)) fun i _ => ?_).trans_eq (by simp))
  rw [← price_discrepancy_congr (.refl _) (agree i), node]; exact (h.near (mem i) (le i) (size i).2).2

end Lift

end FormsAsCovers.Summit.Products.First
