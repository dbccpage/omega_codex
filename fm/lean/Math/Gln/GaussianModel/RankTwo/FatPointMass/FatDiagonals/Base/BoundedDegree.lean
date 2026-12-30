import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts
import Gln.GaussianModel.RankTwo.Descent.FatDiagonals
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Subsheaves

namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Varieties Descent Descent.Image

variable {Ω : Lin} [Tensor Ω] {S : GenericSurface Ω} {X Y : Sys Ω} {N A : Ω.Sub Unit} {a ε η δ Λ : ℝ}

def Moves (δ : ℝ) (X Y : Sys Ω) : Prop := ∃ N A B, sys N A = X ∧ sys N B = Y ∧ dist (N ⊓ B) (N ⊓ A) ≤ δ * exc N A

theorem Moves.mul (h : Moves δ X Y) (M) : Moves δ (X * M) (Y * M) := by
  obtain ⟨N, A, B, rfl, rfl, d⟩ := h
  obtain ⟨P, C, T, n, a, -, b, p, c, rfl⟩ := Sys.exists_apart₄ M N A N B
  refine ⟨_, _, _, (sys_mul n a p c).symm, (sys_mul n b p c).symm, ?_⟩
  rw [dist_kernel_inf_sup n b a p c, excess_inf_sup_of_on_compl₂ n a p c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)

theorem Moves.exists_off {T : Set Site} (h : Moves δ (sys N A) Y) (c : T.Countable) (n : On Tᶜ N) (a : On Tᶜ A) :
    ∃ B, On Tᶜ B ∧ sys N B = Y ∧ dist (N ⊓ B) (N ⊓ A) ≤ δ * exc N A := by
  obtain ⟨N', A', B, e, rfl, d⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨f, e, o⟩ := exists_perm_off_family c (X := ![perm g N', perm g A']) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => perm g B
  refine ⟨_, o (), ?_⟩
  rw [← show perm f (perm g N') = perm g N' from e 0, ← show perm f (perm g A') = perm g A' from e 1]
  simpa [← Hom.map_inf] using d

variable [Complete Ω] (S)

theorem exists_moves (e : 0 < η) (d0 : 0 < δ) (d1 : δ ≤ 1 / 2) : ∃ τ ≥ 0, ∀ X : Sys Ω, X.Over S.const ⊤ → (∀ i, (S.height i).tilt X τ ≤ η) →
    ∃ Y, Moves δ X Y ∧ Y.Over S.const ⊤ ∧ ∀ i, ∀ Λ ≥ 0, (S.height i).tilt Y Λ ≤ 6 * η := by
  obtain ⟨τ, t, h⟩ := exists_bundle_near (τ := 3 * η / δ) (by positivity) e
  refine ⟨τ, t, fun X x le => ?_⟩
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  obtain ⟨B, l, ⟨-, b⟩, h⟩ := h Ω S.variety N A 1 one_pos n trivial
  replace le (i) : tiltHt τ ((S.height i).emb (N ⊓ A)) ≤ η * exc N A := by
    rw [← div_le_iff₀ p, PHom.map_inf _ trivial trivial, ← Height.tilt_sys _ trivial trivial]; exact le i
  simp only [mul_one, Fin.sum_univ_two] at h
  replace h : ∑ i, ht ((S.height i).emb B) + 3 * η / δ * dist B (N ⊓ A) ≤ 3 * η * exc N A :=
    Fin.sum_univ_two (fun i => ht ((S.height i).emb B)) ▸ h.trans ((add_le_add_left (add_le_add (le 0) (le 1)) _).trans_eq (by ring))
  have z (i) (_ : i ∈ Finset.univ) : 0 ≤ ht ((S.height i).emb B) := ht_nonneg (b i)
  have d : dist B (N ⊓ A) ≤ δ * exc N A :=
    le_of_mul_le_mul_left (((le_add_of_nonneg_left (Finset.sum_nonneg z)).trans h).trans_eq (by field)) (by positivity)
  have r : exc N A ≤ 2 * exc N B := by
    have := excess_triangle₄ N B (N ⊓ A)
    rw [Hulls.excess_self_inf₃] at this
    nlinarith [excess_le_dist₂ B (N ⊓ A)]
  have q : 0 < exc N B := by linarith
  refine ⟨sys N B, ⟨N, A, B, rfl, rfl, by rwa [inf_of_le_right l]⟩, Sys.over_sys.2 ⟨n, trivial, q⟩, fun i Λ l0 => ?_⟩
  rw [Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial, inf_of_le_right l, div_le_iff₀ q]
  refine (tiltHt_le_ht (A := (S.height i).emb B) l0 (b i)).trans ((Finset.single_le_sum z (Finset.mem_univ i)).trans ?_)
  nlinarith [show 0 ≤ 3 * η / δ * dist B (N ⊓ A) by positivity]

theorem exists_base (a : ℝ) (e : 0 < ε) : ∃ η > 0, ∀ δ > 0, ∃ τ ≥ 0, ∀ {Z : Sys Ω} {B v t κ N A} {T₀ T₁ : Set Site}, Z.Over S.const ⊤ →
    (∀ i, (S.height i).tilt Z τ ≤ η) → |v - a| ≤ η → Height.IsBox S.height B (fun _ => v) η η → (∀ i, ∀ Λ ≥ 0, (S.height i).tilt (∏ i, B i) Λ ≤ v + η) → 0 < κ →
    (∀ X ∈ t, X.Over S.const ⊤ → ∀ Λ ≥ 0, |(Z * ((∏ i, B i) * X)).hull S.const (Λ * κ) / κ - S.hull X (fun _ => a) Λ| ≤ ε / 2 * (1 + Λ)) →
    T₀.Countable → T₁.Countable → Disjoint T₀ T₁ → On T₁ N → On T₁ A → sys N A = Z * ∏ i, B i →
      ∃ O : Base S T₀ t a ε, T₁ ⊆ O.T ∧ O.N = N ∧ O.κ = κ ∧ dist (N ⊓ O.A) (N ⊓ A) ≤ δ * exc N A := by
  obtain ⟨s, s0, s1⟩ := exists_between (lt_min one_pos (div_pos e four_pos))
  rw [lt_min_iff] at s1
  have sq : s * s ≤ s := by nlinarith
  refine ⟨s * s / 6, by positivity, fun δ₀ d => ?_⟩
  obtain ⟨δ, d0, d⟩ := exists_between (lt_min d (lt_min one_half_pos (half_pos e)))
  simp only [lt_min_iff] at d
  refine (exists_moves S (η := s * s / 6) (by positivity) d0 d.2.1.le).imp fun τ h => ⟨h.1, fun {Z B v t κ N A T₀ T₁} z low near b tilt k hull c₀ c₁ off n on eq => ?_⟩
  obtain ⟨Y, m, y, small⟩ := h.2 Z z low
  have f : (∏ i, B i).Over S.const ⊤ := .prod fun i _ => b.over i
  obtain ⟨kn, -, p⟩ := Sys.over_sys.1 (eq ▸ z.mul f)
  obtain ⟨A', o, eq', move⟩ := (eq ▸ m.mul (∏ i, B i)).exists_off c₀ (On.compl n off) (On.compl on off)
  obtain ⟨T, c, -, o'⟩ := Sys.exists_sites N A'
  have even (i j) : (S.height j).Even (![Y, 1] i) 0 s s := by
    fin_cases i
    exacts [(Height.block_of_tilt y s0 ((small j s s0.le).trans_eq (by ring)) le_rfl).even sq le_rfl le_rfl, Height.even_one _ s0.le s0.le]
  have b' : Height.IsBox S.height B (fun _ => a) s s := ⟨b.over, fun i => (((b.same i).block (b.over i)).shift a).even
    (by nlinarith [abs_nonneg (v - a)]) (by linarith) (by linarith), fun n => (b.other n).mono (by linarith) (by linarith)⟩
  have box := (isBox_mul (B := ![Y, 1]) (a := 0) ⟨Fin.forall_fin_two.2 ⟨y, .one⟩, fun _ => even .., fun _ => even ..⟩ b' s1.1.le).mono
    (t' := ε) (η' := ε) (by linarith) (by linarith)
  simp only [Pi.zero_apply, zero_add] at box
  refine ⟨⟨T₁ ∪ T ∩ T₀ᶜ, c₁.union (c.mono Set.inter_subset_left), by grind, N, A', On.inl n, On.inr (On.inter o' o), κ, k,
    ⟨_, box, by simp [eq', mul_assoc]⟩, fun i Λ l => ?_, fun X m x Λ l => ?_⟩, Set.subset_union_left, rfl, rfl, move.trans (by gcongr; exact d.1.le)⟩
  · exact eq' ▸ (tilt_mul_le y f (small i) (tilt i) l).trans (by linarith [le_of_abs_le near])
  · have h := hull X m x Λ l
    rw [← mul_assoc, ← eq] at h
    have : |(sys N A' * X).hull S.const (Λ * κ) / κ - (sys N A * X).hull S.const (Λ * κ) / κ| ≤ δ * Λ := by
      rw [← sub_div, abs_div, abs_of_pos k, div_le_iff₀ k, ← mul_le_mul_iff_right₀ p]
      grw [Stable.abs_hull_sub_le kn x (by positivity), dist_comm, move]
      exact le_of_eq (by ring)
    exact (abs_sub_le ..).trans ((add_le_add this h).trans (by nlinarith))

end RankTwoForms.Diagonals
