import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Tables

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Finset Equiv
open scoped BigOperators
variable {K : Lin} [Tensor K] {α I : Type*} [Fintype α] [DecidableEq I] {Q : Partition K α} {T : ℕ}

def completed (S : Finset I) (π : Perm I) : Perm (I ⊕ I) := Function.Involutive.toPerm
  (Sum.elim (fun i => if i ∈ S then .inr (π i) else .inl i) fun j => if π.symm j ∈ S then .inl (π.symm j) else .inr j)
  (by rintro (i | j) <;> dsimp <;> split_ifs <;> simp [*])

theorem completed_inl {S : Finset I} {π i} : completed S π (.inl i) = if i ∈ S then .inr (π i) else .inl i := rfl
theorem completed_inr {S : Finset I} {π : Perm I} {j} : completed S π (.inr j) = if π.symm j ∈ S then .inl (π.symm j) else .inr j := rfl

theorem Stack.lowers_completed (s : Stack Q T) {S : Finset I} {π : α → Perm I} (h : ∀ i ∈ S, ∀ A, s.Lowers ((π · i) ⁻¹' A)) (x z) :
    s.Lowers {a | completed S (π a) x = z} := by
  classical
  have one t : 1 ∈ into (s.F (t + 1)) (s.F t) := le_iff_elements_le.1 (s.anti t)
  have const (p : Prop) : s.Lowers {_a | p} := fun t => by
    by_cases h : p
    · convert one t; exact op_ext Q fun a v m => by simp [proj_apply Q m, h]
    · convert (into _ _).zero_mem; exact op_ext Q fun a v m => by simp [proj_apply Q m, h]
  have l i z : s.Lowers {a | completed S (π a) (.inl i) = z} := by
    simp only [completed_inl]; split_ifs with m; exacts [h i m {j | .inr j = z}, const _]
  obtain i | j := x; · exact l i z
  obtain i | k := z; · convert l i (.inr j) using 3; rw [← eq_symm_apply]; exact eq_comm
  obtain rfl | n := eq_or_ne j k
  swap; · convert const False; rw [completed_inr]; split_ifs <;> simp [n]
  intro t; convert sub_mem (one t) (sum_mem fun i m => h i m {j} t)
  exact op_ext Q fun a v m => by by_cases n : (π a).symm j ∈ S <;> simp only [Op.sub_apply, Op.sum_apply, proj_apply Q m, completed_inr] <;>
    simp [← eq_symm_apply, n]

theorem Stack.hard (s : Stack Q T) {A b L e R : ℕ} {η : ℝ} (π : α → Perm (Fin R)) (y : Fin R → Fin b × Fin b → Bool)
    (B : (Fin R → Fin (2 ^ e)) → K.Sub Unit) (hb : 2 ≤ b) (hL : b ≤ L) (hm : L ^ (A * b) ≤ 2 ^ e) (R0 : 0 < R) (T0 : 0 < T) (η0 : 0 < η)
    (low : ∀ i j, s.Lowers {a | π a i = j}) (splits : ∀ k, SplitsBy Q (fun a => k ∘ (π a).symm) (B k))
    (wide : ∀ {Ω : Lin} [Tensor Ω] (e : Emb K Ω) Z, dist Z (e s.U) ≤ η → 2 / T / L ≤ 𝔼 i, ∑ p, width ((Q.image e).map fun a => y (π a i) p) Z)
    (still : A * Real.log L * (2 * 𝔼 k, dist s.U (B k) + (4 * √(2 * R * (1 / L)) + 2) / T) ≤ η) : Nonempty (HardSubspace K A) := by
  obtain ⟨S, c, ⟨q, p⟩, f, o⟩ := Site.exists_large <|
    ((Filter.eventually_all.2 fun a => eventually_on (Q a)).and (Filter.eventually_all.2 fun t => eventually_on (s.P t))).and <|
      (eventually_countable_forall.2 fun t => eventually_on (s.F t)).and (Filter.eventually_all.2 fun k => eventually_on (B k))
  have u : On S s.U := Partition.In.mix p (f ·)
  refine ⟨b, L, _, R, η, 2 / T, hb, hL, hm, ⟨e, rfl⟩, R0, η0, by positivity, y, Q.map π, s.U, S, c, Partition.In.map q π, u, fun i => ?_,
    fun φ Z l => ?_, fun φ μ _ t Ψ card h => le_trans ?_ still⟩
  · simpa only [map_eq_span, span_map] using! s.spread (f := (π · i)) (low i) q u
  · simpa only [width, map_eq_span, span_image, span_map] using! wide φ.toEmb Z l
  let j := Fintype.equivFinOfCardEq card
  gcongr
  have := (s.image φ).dist_table_le (π := π) (B := fun k => φ (B (j ∘ k))) (Ψ := Ψ) t (Partition.In.emb q φ) (Partition.In.emb p φ)
    (fun t => φ.on (f t)) (fun _ => φ.on (o _))
    (fun k => SplitsBy.coarse (fun A => proj_into_image Q φ.toEmb (splits (j ∘ k) A)) fun _ _ e => j.injective.comp_left e)
    (fun i j t => proj_into_image Q φ.toEmb (low i j t))
    fun a x m => h (π a) x (φ.mono ((le_span Q (by simp)).trans (map_eq_span Q π (π a)).ge) m)
  simp only [s.image_U, Emb.dist_eq] at this
  rwa [← Fintype.expect_bijective (j ∘ ·) j.bijective.comp_left _ (fun k => dist s.U (B k)) fun _ => rfl]

end Maass.HardSubspace₂.Permutations
