import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Subquotients.Defs

noncomputable section
namespace FormsAsCovers.Rate.Seed
open GaussianFoundations.Laurent QuaternionForms Finset

variable {K V V' : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] {X X' Y Y' Z : Sub K V}

def dim (X Y : Sub K V) : ℝ := (Rk X Y).toReal

theorem dim_nonneg (X Y : Sub K V) : 0 ≤ dim X Y := ENNReal.toReal_nonneg
theorem dim_eq_zero (h : X ≤ Y) : dim X Y = 0 := by simp [dim, Rk.eq_zero h]
theorem dim_map (f : V →ₗ[Kᵐᵒᵖ] V') (X : Sub K V) (Y) : dim (X.map f) Y = dim X (Y.comap f) := congrArg _ (Rk.map_left ..)
@[simp] theorem dim_self_inf : dim X (X ⊓ Y) = dim X Y := by simp [dim]

variable [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V']

theorem ne_top (X Y : Sub K V) : Rk X Y ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top Y) (Rk.mono_left le_top)
theorem ofReal_dim (X Y : Sub K V) : .ofReal (dim X Y) = Rk X Y := ENNReal.ofReal_toReal (ne_top _ _)
@[gcongr] theorem dim_mono (h : X ≤ X') (k : Y' ≤ Y) : dim X Y ≤ dim X' Y' := ENNReal.toReal_mono (ne_top _ _) (Rk.mono h k)
theorem dim_sup (X X' Y : Sub K V) : dim (X ⊔ X') Y = dim X Y + dim X' (X ⊔ Y) := by rw [dim, Rk.sup_left]; exact ENNReal.toReal_add (ne_top _ _) (ne_top _ _)
theorem dim_inf (X Y Y' : Sub K V) : dim X (Y ⊓ Y') = dim X Y + dim (X ⊓ Y) Y' := by rw [dim, Rk.inf_right]; exact ENNReal.toReal_add (ne_top _ _) (ne_top _ _)
theorem dim_sup_le (X X' Y : Sub K V) : dim (X ⊔ X') Y ≤ dim X Y + dim X' Y := by rw [dim_sup]; gcongr; exact le_sup_right
theorem dim_of_le (h : Z ≤ X) (Y) : dim X Y = dim Z Y + dim X (Z ⊔ Y) := by rw [← dim_sup, sup_of_le_right h]
theorem dim_le_add (X Z Y : Sub K V) : dim X Y ≤ dim Z Y + dim X (Z ⊔ Y) := by rw [← dim_sup]; gcongr; exact le_sup_right
theorem dim_map_le {f : V →ₗ[Kᵐᵒᵖ] V'} {Y'} (h : Y ≤ Y'.comap f) (X : Sub K V) : dim (X.map f) Y' ≤ dim X Y := by rw [dim_map]; gcongr
theorem dim_pi {κ : Type} [Fintype κ] (X Y : κ → Sub K V) : dim (.pi .univ X) (.pi .univ Y) = ∑ i, dim (X i) (Y i) := by
  rw [dim, Rk.pi]; exact ENNReal.toReal_sum fun _ _ => ne_top _ _

theorem dim_sup_map {g : Module.End Kᵐᵒᵖ V} {S} (keep : Y ≤ Y.comap g) (l : X ≤ Z) (h : X.map g ≤ S ⊔ Y) : dim (S ⊔ Z.map g) Y + dim X Y ≤ dim S Y + dim Z Y := by
  grw [dim_sup, dim_of_le l, dim_map_le (Y := X ⊔ Y) (Submodule.map_le_iff_le_comap.1 (by grw [Submodule.map_sup, h, Submodule.map_le_iff_le_comap.2 keep, sup_right_idem]))]
  linarith

structure Acts {A : Type} [AddCommMonoid A] (g : A → Module.End Kᵐᵒᵖ V) (N : Sub K V → Sub K V) (Y Y' : Sub K V) : Prop where
  zero : g 0 = .id
  add (a b) (X : Sub K V) : X.map (g (a + b)) = (X.map (g b)).map (g a)
  sup (X Z : Sub K V) : N (X ⊔ Z) = N X ⊔ N Z
  comm (a) (X : Sub K V) : N (X.map (g a)) = (N X).map (g a)
  left (a) : Y ≤ Y.comap (g a)
  right (a) : Y' ≤ Y'.comap (g a)
  into : N Y ≤ Y'

variable {A κ : Type} [AddCommMonoid A] [Fintype κ] {N : Sub K V → Sub K V} {k m ε : ℝ}

theorem Acts.petridis {g : A → Module.End Kᵐᵒᵖ V} (h : Acts g N Y Y') (γ : κ → A) (k0 : 0 < k) (few : Fintype.card κ ≤ k) (m0 : 0 < m) (pos : 0 < ε) (small : ε ≤ 1 / 4)
    (size : dim (N X) Y' ≤ 2 * m) (keep : ∀ i, dim (X.map (g (γ i))) (X ⊔ Y) ≤ ε ^ 3 / k ^ 2 * m) :
    ∃ Z ≤ X, ∃ W, (∀ s : Finset κ, Z.map (g (∑ i ∈ s, γ i)) ≤ W) ∧ dim X (Z ⊔ Y) ≤ 3 * ε * m ∧ dim W (Z ⊔ Y) ≤ 4 * ε ^ 2 * m ∧
      dim (N W) Y' ≤ dim (N X) Y' + 7 * ε * m := by
  classical
  have mono : Monotone N := .of_map_sup h.sup
  let out i (Z : Sub K V) := dim (Z ⊔ Z.map (g (γ i))) Y - dim Z Y
  have out0 i Z : 0 ≤ out i Z := sub_nonneg.2 (dim_mono le_sup_left le_rfl)
  obtain ⟨f, hf⟩ : ∃ f : _ → ℝ, ∀ Z, f Z = ε * (dim (N Z) Y' + k / ε ^ 2 * ∑ i, out i Z) := ⟨_, fun _ => rfl⟩
  have low Z : ε * dim (N Z) Y' ≤ f Z := by rw [hf]; gcongr; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun i _ => out0 i Z))
  have f0 Z : 0 ≤ f Z := (mul_nonneg pos.le (dim_nonneg ..)).trans (low Z)
  have start : f X ≤ ε * (dim (N X) Y' + ε * m) := by
    grw [hf, sum_le_card_nsmul _ _ _ fun i _ => (show out i X = _ by simp [out, dim_sup]).trans_le (keep i), card_univ, nsmul_eq_mul, few]
    exact le_of_eq (by field_simp)
  obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt (show 0 < ε ^ 2 * m by positivity) (Fintype.card (Finset κ) + 1)
  obtain ⟨Z, le, best⟩ : ∃ Z ≤ X, ∀ Z' ≤ X, f Z - dim Z Y ≤ f Z' - dim Z' Y + θ := by
    obtain ⟨_, ⟨Z, l, rfl⟩, lt⟩ := Real.lt_sInf_add_pos ((Set.nonempty_Iic (a := X)).image fun Z => f Z - dim Z Y) θ0
    refine ⟨Z, l, fun Z' l => lt.le.trans (add_le_add (csInf_le ⟨0 - dim X Y, Set.forall_mem_image.2 fun Z l => ?_⟩ ⟨Z', l, rfl⟩) le_rfl)⟩
    exact sub_le_sub (f0 Z) (dim_mono l le_rfl)
  have step S a : f (S ⊔ Z.map (g a)) - dim (S ⊔ Z.map (g a)) Y ≤ f S - dim S Y + θ := by
    have e := dim_inf Z ((S ⊔ Y).comap (g a)) Y
    rw [inf_of_le_right ((h.left a).trans (Submodule.comap_mono le_sup_right)), ← dim_map] at e
    have l := inf_le_left (a := Z) (b := (S ⊔ Y).comap (g a))
    have r := Submodule.map_le_iff_le_comap.2 (inf_le_right (a := Z) (b := (S ⊔ Y).comap (g a)))
    generalize Z ⊓ _ = P at e l r
    have e' := dim_sup S (Z.map (g a)) Y
    have one := dim_sup_map (S := N S) (h.right a) (mono l) (by grw [← h.comm, mono r, h.sup, h.into])
    rw [← h.comm, ← h.sup] at one
    have two := sum_le_sum (s := univ) fun i _ => show out i (S ⊔ Z.map (g a)) + out i P ≤ out i S + out i Z by
      have comm (X : Sub K V) : (X ⊔ X.map (g (γ i))).map (g a) = X.map (g a) ⊔ (X.map (g a)).map (g (γ i)) := by rw [Submodule.map_sup, ← h.add, add_comm, h.add]
      have := dim_sup_map (S := S ⊔ S.map (g (γ i))) (h.left a) (sup_le_sup l (Submodule.map_mono (f := g (γ i)) l))
        (by grw [comm, r, Submodule.map_sup, Submodule.map_le_iff_le_comap.2 (h.left (γ i)), sup_sup_sup_comm, sup_idem])
      rw [comm, sup_sup_sup_comm, ← Submodule.map_sup] at this
      simp only [out]; linarith
    have : f (S ⊔ Z.map (g a)) + f P ≤ f S + f Z := by
      simp only [hf, sum_add_distrib] at two ⊢; linear_combination ε * one + ε * (k / ε ^ 2) * two
    linarith [best P (l.trans le)]
  let W (s : Finset κ) := Z ⊔ s.powerset.sup fun u => Z.map (g (∑ i ∈ u, γ i))
  have many (B : Finset (Finset κ)) : letI W := Z ⊔ B.sup fun u => Z.map (g (∑ i ∈ u, γ i)); f W - dim W Y ≤ f Z - dim Z Y + #B * θ := by
    induction B using Finset.cons_induction with
    | empty => simp
    | cons u B _ ih => grw [sup_cons, sup_comm (Z.map _), ← sup_assoc, step, ih, card_cons]; push_cast; linarith
  have first := best X le_rfl
  have cost s : f (W s) ≤ ε * (dim (N X) Y' + 2 * ε * m) + (dim (W s) Y - dim Z Y) := by
    have := many s.powerset
    grw [card_le_univ] at this
    linarith [dim_mono le (le_refl Y)]
  have grow s : dim (W s) Y - dim Z Y ≤ #s * (4 * ε ^ 2 * m / k) := by
    induction s using Finset.induction with
    | empty => simp [W, h.zero]
    | insert i s n ih =>
      have b := cost s
      grw [ih, card_le_univ, few, size, hf, ← dim_nonneg, ← single_le_sum (fun i _ => out0 i (W s)) (mem_univ i), mul_div_cancel₀ _ k0.ne'] at b
      have b : out i (W s) ≤ 4 * ε ^ 2 * m / k := by field_simp at b ⊢; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ε) m0.le) (sub_nonneg.2 small), mul_nonneg (sq_nonneg ε) m0.le]
      have mem {u} (l : u ⊆ s) : Z.map (g (∑ i ∈ u, γ i)) ≤ W s := le_sup_of_le_right (le_sup (f := fun u => Z.map (g (∑ i ∈ u, γ i))) (mem_powerset.2 l))
      have : W (insert i s) ≤ W s ⊔ (W s).map (g (γ i)) := sup_le (le_sup_of_le_left le_sup_left) <| Finset.sup_le fun u l => by
        by_cases k : i ∈ u
        · grw [← add_sum_erase u γ k, h.add, mem (subset_insert_iff.1 (mem_powerset.1 l))]; simp
        · exact le_sup_of_le_left (mem ((subset_insert_iff_of_notMem k).1 (mem_powerset.1 l)))
      grw [this, card_insert_of_notMem n]; simp only [out] at b; push_cast; linarith
  have last := grow univ
  grw [card_univ, few, mul_div_cancel₀ _ k0.ne'] at last
  refine ⟨Z, le, W univ, fun s => le_sup_of_le_right (le_sup (f := fun u => Z.map (g (∑ i ∈ u, γ i))) (by simp)), ?_,
    by linarith [dim_of_le (show Z ≤ W univ from le_sup_left) Y], le_of_mul_le_mul_left ?_ pos⟩
  · grw [size] at start
    nlinarith [dim_of_le le Y, f0 Z, mul_nonneg (Fintype.card (Finset κ)).cast_nonneg θ0.le, mul_pos pos m0]
  · linarith [low (W univ), cost univ, mul_nonneg (sq_nonneg ε) m0.le]

theorem exists_digits [DecidableEq κ] (γ : κ → A) {t : ℕ} {a : κ → ℕ} (h : ∀ i, a i < 2 ^ t) :
    ∃ s : Finset (κ × Fin t), ∑ p ∈ s, 2 ^ p.2.1 • γ p.1 = ∑ i, a i • γ i := by
  choose b e using fun i => finFunctionFinEquiv.surjective ⟨a i, h i⟩
  refine ⟨univ.filter fun p : κ × Fin t => b p.1 p.2 = 1, ?_⟩
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← show _ = a i from congrArg Fin.val (e i), finFunctionFinEquiv_apply, sum_smul]
  refine sum_congr rfl fun τ _ => ?_
  obtain k | k : b i τ = 0 ∨ b i τ = 1 := by omega
  all_goals simp [k]

end FormsAsCovers.Rate.Seed
