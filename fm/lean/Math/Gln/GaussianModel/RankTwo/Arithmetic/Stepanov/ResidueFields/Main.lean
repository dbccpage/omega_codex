import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.ExactForm
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.ImageField
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Thresholds

namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Stepanov Filter Finset

variable {Λ : Legs} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals]
  {P : SubField L} {ℓ : ℝ} {t : ℕ → ℝ} {𝒱 : Ultrafilter (ℕ × PrimePlace L)}

theorem Stacks.averaged (stack : Λ.Stacks Q P) (le : Θ.field ≤ P) (H : Λ.Random Θ ℓ t 𝒱) (R : Λ.Reduction Q 𝒱) {Y} (y : Λ.rational Q P Y) :
    Algebraicity₂.Averaged (Λ.toFar Q P) R.far (R.red Y) := by
  obtain ⟨S₀, count, o⟩ := Site.exists_large (eventually_on Y)
  refine ⟨S₀, count, fun N sub tests δ pos => ?_⟩
  replace o := On.mono o sub
  choose G g good using fun τ : Finset ℕ × ℕ × (Λ.far L).lin.Sub Unit =>
    H.exists_good R (Y := Algebraicity₂.atLeast N Y τ.1 τ.2.1) (Z := (Λ.far L).incl τ.2.2) (sub_lt_self _ pos)
  obtain ⟨a, p, share⟩ := H.exists_share_mem (Q := Q) ((biInter_finset_mem tests).2 fun τ _ => g τ)
  refine ⟨a, p, fun m 𝒵 => ?_⟩
  let α := (range m).powerset × Fin (m + 2)
  let k (A j) : α := (⟨A ∩ range m, by simp⟩, ⟨min j (m + 1), by omega⟩)
  choose X _ sited x using fun a : α => exists_ultralimit_on (on_threshold o a.1 a.2)
  have lim {A} (l : A ⊆ range m) (j) : ulim Λ.𝒰 (X (k A j)) = Algebraicity₂.atLeast N Y A j := by
    have := card_le_card l
    simp only [x, k, inter_eq_left.2 l, threshold_eq, card_range] at this ⊢
    obtain c | c := le_total j (m + 1)
    exacts [by rw [min_eq_left c], by rw [atLeast_eq_bot (by omega), atLeast_eq_bot (by omega)]]
  choose B far b using fun Z : 𝒵 => far_iff.1 ((Λ.far L).incl_mem Z.1)
  obtain ⟨S, count, z⟩ := Site.exists_large (𝒵.eventually_all.2 fun Z _ => eventually_on Z)
  obtain ⟨V, v⟩ := stack.exact le (g := fun π : PermFixingGe m => N.move π) ((N.countable_sites .univ).union count)
    (fun _ => (N.sites_mono (Set.subset_univ _)).trans Set.subset_union_left) sited (fun a => x a ▸ threshold_mem y _ _) far
    fun π s n => N.move_fix_compl (A := .univ) (by simp) s fun m => n (.inl m)
  choose W e using fun a => (Λ.base Q P).exists_incl (v a).1
  obtain rfl := funext e
  obtain ⟨u, th, pair⟩ := exists_thresholds (m := m) o (Λ.toFar Q P) (V := fun A j => W (k A j)) (Set.subset_union_left (t := S))
    (fun A l j => On.mono ((SitedFieldEmbedding.on_iff _).1 (v _).2.1) (by gcongr; simp [k])) (fun A l j => by simpa [lim l] using (v (k A j)).2.2.1)
    fun A l A' l' j j' π h => by
      have := (v (k A j)).2.2.2.1 π (k A' j') (by rwa [lim l, lim l'])
      rwa [← SitedFieldEmbedding.map_perm, Emb.le_iff] at this
  refine ⟨u, by simpa using th, fun A l Z mem w θ n h => (share (range (#A + 1)) (fun i => X (k A i)) (fun _ => B ⟨Z, mem⟩) w θ n fun 𝒲 R' g => ?_).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (n i))⟩
  · simp only [lim l, b, point_threshold o, ← R'.far_eq]
    refine h ⟨R'.Ω, R'.far⟩ (R'.red Y) (R'.red.on o) (by simp) fun τ m => ?_
    simpa only [point_threshold o, Reduction.far_eq] using good τ 𝒲 R' (mem_of_superset g (Set.biInter_subset_of_mem m))
  · grw [← pair A l i Z (On.mono (z Z mem) Set.subset_union_right), (v _).2.2.2.2, b, ← (Λ.far L).incl.rk_eq (_ ⊓ Z), Hom.map_inf]
    rw [show (Λ.far L).incl (Λ.toFar Q P _) = (Λ.base Q P).incl (W (k A i)) from SubField.incl_inclusion ..]

theorem residues (stack : ∀ (Λ : Legs) P, Θ.field ≤ P → Λ.Stacks Q P) : Residues Q where
  out Λ P ℓ 𝒱 t le heavy placed := by
    obtain ⟨R⟩ := Random.nonempty_reduction Q ⟨heavy, placed⟩
    have e : (R.red.toPPoint (Λ.rational Q P)).Extends ((PartialFieldEmb.ofLin R.far).restrict constants_le_far) := ⟨constants_le_rational le, fun m => by
      obtain ⟨Z, rfl⟩ := (Λ.far L).exists_incl (constants_le_far m)
      exact ((R.far_eq _).trans (congrArg (R.red ·) ((Λ.far L).incl_toLin (by simp)))).symm⟩
    have r := rich_of_constants_ultrapower_le (le_refl ((constants L).upow Λ.𝒰))
    exact ⟨R, e.values r fun _ _ X _ => ultrapower_constants_condition X, .rfl, e.rich_valueField _ _, (stack Λ P le).averaged le ⟨heavy, placed⟩ R⟩

end RankTwoForms.Arithmetic.Legs
