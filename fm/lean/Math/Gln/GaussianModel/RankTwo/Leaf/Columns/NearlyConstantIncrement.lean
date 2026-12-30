import Gln.GaussianModel.RankTwo.Leaf.Columns.OuterExponent

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {L L' M N : K.Mod Unit} {x B D δ H : ℝ} {t : ℚ} {U : Set Lattices.Lat}

theorem len_sup_at (P) (L L' : K.Mod Unit) : tubeLen (Q := Pt) P A (L ⊔ L') L' = tubeLen P A L L' := by
  exact funext fun _ => Weight.congr _ fun _ => len_sup_of_le le_sup_left

theorem exp_sup (P) (L L' : K.Mod Unit) : tubeExp (Q := Pt) P A L' (L ⊔ L') = tubeLen P A L L' := by
  ext; rw [exp_of_le le_sup_right, len_sup_at]

theorem Extremal.constant (e : T.Extremal A M N U x B D H δ) (l : T.Outer t δ) :
    (D * δ * volume.real U - 72 * B ^ 2 * δ ^ 2) * x ≤ T.above U (tubeLen (T.S.point t) A M (N ⊔ twist (D * δ) M)) := by
  obtain ⟨r₁, r₂, r₃⟩ := e.rises l
  obtain ⟨h, w, le, ge, H₀, eq, ⟨m, -⟩, ⟨D₀, -, c, c'⟩, inside, outside⟩ := e
  have v : M ≲ N := ⟨H, ge⟩
  have w' : N ≋ ball 0 := by within
  obtain ⟨S, k, o, lM, lN⟩ : ∃ S : Set Site, S.Countable ∧ (∀ z, On S (A z)) ∧ Lies S M ∧ Lies S N := by
    obtain ⟨S, k, o⟩ := h.exists_on
    obtain ⟨S', k', o'⟩ := exists_lies_family ![M, N]
    exact ⟨_, k.union k', fun z => On.inl (o z), Lies.mono (o' 0) Set.subset_union_right, Lies.mono (o' 1) Set.subset_union_right⟩
  obtain ⟨σ, -, d⟩ := exists_copy Set.countable_empty k k (by simp)
  have o' z : On Sᶜ (perm σ (A z)) := On.compl (On.image (o z) σ) d
  have lM' := Lies.image lM σ; have lN' := Lies.image lN σ
  have wM := lattice_move w σ; have wN := lattice_move w' σ
  have h₂ := h.sup (h.copy σ) o o'
  have left t {L L'} (a : Lies S L) (b : Lies S L') (c : L ≋ L') g : tubeExp (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (L * move σ M) (L' * move σ M) g =
      rankAt A g * tubeExp (T.S.point t) A L L' g := by
    rw [(h.copy σ).exp_mul t o o' (by sites) wM L L' g a b c]; simp [rankAt, exc]
  have right t {Λ L L'} (u : Lies S Λ) (v : Λ ≋ ball 0) (a : Lies S L) (b : Lies S L') (c : L ≲ L') g :
      tubeLen (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (Λ * move σ L) (Λ * move σ L') g = rankAt A g * tubeLen (T.S.point t) A L L' g := by
    simp only [sup_comm (A _), mul_comm Λ]
    rw [h.len_mul (T.generic t) o' (by simpa using o) (by simpa) v _ _ g (by sites [Lies.image a σ]) (by sites [Lies.image b σ]) (c.move σ), len_perm]
  have w₁ : M * move σ M ≋ ball 0 := lattice_mul w wM
  have w₂ : N * move σ M ≋ ball 0 := lattice_mul w' wM
  have w₃ : M * move σ N ≋ ball 0 := lattice_mul w wN
  have w₄ : N * move σ N ≋ ball 0 := lattice_mul w' wN
  obtain ⟨Z, hZ⟩ : ∃ Z, N * move σ M ⊔ M * move σ N = Z := ⟨_, rfl⟩
  have wZ : Z ≋ ball 0 := by rw [← hZ]; within
  have lZ : Z ≤ M * move σ M := hZ ▸ sup_le (mul_le_mul_of_apart le le_rfl) (mul_le_mul_of_apart le_rfl ((move σ).mono le))
  have e₁ t : tubeExp (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (M * move σ M) Z =
    fun g => -tubeLen (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (M * move σ M) Z g := by ext; rw [exp_swap, exp_of_le lZ]
  have e₂ t g := exp_add (P := T.S.point t) (A := fun z => A z ⊔ perm σ (A z)) (N * move σ M) (M * move σ M) Z g
  simp only [left _ lN lM (w'.trans w.symm), exp_of_le le, e₁] at e₂
  have e₃ t := funext fun g => exp_add (P := T.S.point t) (A := fun z => A z ⊔ perm σ (A z)) (N * move σ N) (N * move σ M) Z g
  simp only [← e₂, exp_of_le (mul_le_mul_of_apart (le_refl N) ((move σ).mono le)), right _ lN w' lM lN v] at e₃
  have key := h₂.green_two l.level m wZ w₄ w₁
  have s₀ := mul_nonneg D₀ l.pos.le
  have := h.tame_rank; have := h.tame_len t M N; have := h.tame_len T.ρ M N; have := h.tame_len t M (N ⊔ twist (D * δ) M)
  have := h₂.tame_len t (M * move σ M) Z; have := h₂.tame_len T.ρ (M * move σ M) Z
  have e₄ t g : tubeExp (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (N * move σ M) Z g ∈
      Set.Icc 0 (rankAt A g * (rankAt A g * H - tubeLen (T.S.point t) A M N g)) := by
    rw [← hZ, sup_comm (N * _), exp_sup, mul_comm _ H, ← h.len_twist t w H₀.le, ← exp_of_le (ge.trans le), ← exp_add (twist H M) N M g, exp_of_le le,
      add_sub_cancel_right, exp_of_le ge, ← right t lM w lN (by sites) (by within)]
    exact ⟨(tubeLen_mem _ _ _).1, len_mono_at le_rfl (by rw [move_twist, mul_twist, ← twist_mul]; exact mul_le_mul_of_apart ge le_rfl) g
      (by rw [move_twist, mul_twist]; within)⟩
  have f₁ := (T.above Uᶜ).nonneg (e₄ t · |>.1) (h₂.tame_exp _ _ _).2
  have f₂ := (T.above Uᶜ).mono (e₄ T.ρ · |>.2) (h₂.tame_exp _ _ _).2
  have f₃ := (T.above U).nonneg fun g => (tubeLen_mem (L := M * move σ M) (L' := Z) (T.S.point T.ρ) (fun z => A z ⊔ perm σ (A z)) g).1
  have f₄ := (T.above U).mono fun g => le_of_tendsto_of_tendsto' (tendsto_len (T.S.point t) (fun z => A z ⊔ perm σ (A z)) (M * move σ M) Z g)
    ((h.tendsto (T.generic t) g).mul ((tendsto_len _ A M (N ⊔ twist (D * δ) M) g).add
      ((tendsto_len _ A M N g).sub ((h.tendsto (T.generic t) g).const_mul (D * δ))).abs)) fun q => hZ ▸ len_twice d lM lN (o _) w w' s₀
  simp only [← funext (e₂ _), ← e₃, e₁, l.eq] at f₁ f₂ key
  have := fun U f b => h.above_mul U f b
  simp (disch := fun_prop) only [Weight.map_add, Weight.map_sub, Weight.map_neg, this, Weight.const, T.mass_above m.compl,
    probReal_compl_eq_one_sub m] at f₁ f₂ f₄ key
  have x₀ := h.pos
  have q : 0 ≤ δ ^ 2 * x * x := by positivity
  have : 1 * (δ ^ 2 * x * x) ≤ B ^ 2 * (δ ^ 2 * x * x) := by gcongr; nlinarith
  refine le_of_mul_le_mul_left ?_ x₀
  rw [← mul_le_mul_iff_right₀ x₀] at r₁ r₂ r₃ inside outside
  subst eq; linarith [mul_le_mul_of_nonneg_right l.le q, q]

end RankTwoForms.Leaf.Column.Setting
