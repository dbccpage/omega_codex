import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Square.FarImages.ReducedExcess

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {L K : Lin} [World L] [Tensor K] {N : SubField L}

theorem IsPart.exists_bundles (h : IsPart N) {S : Set Site} (c : S.Countable) : ∃ (O : Type) (_ : Countable O) (o : O → Type) (_ : ∀ a, Finite (o a))
    (X : ∀ a, L.Sub (o a)), (∀ a, Bdl (X a) ∧ finitary (X a) ∧ On Sᶜ (X a)) ∧ N ≤ .gen X := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := h
  choose g o using fun i => exists_on_compl c (A i)
  choose T t f using fun i => finitary_perm (g i) (f i)
  choose X b k d using fun a : I × ℕ => Square.Far.exists_bdl_on_dist_lt (On.inter (f a.1) (o a.1)) (Nat.one_div_pos_of_nat (n := a.2))
  refine ⟨_, inferInstance, _, inferInstance, X, fun a => ⟨b a, ⟨_, (t _).inter_of_left _, k a⟩, On.mono (k a) Set.inter_subset_right⟩, SubField.gen_le.2 fun i => ?_⟩
  exact perm_inv_perm (g i) (A i) ▸ SubField.perm_mem _ _ ((SubField.closed _).of_dist fun ε e =>
    have ⟨n, l⟩ := exists_nat_one_div_lt e; ⟨_, SubField.gen_self X (i, n), (d (i, n)).trans l⟩)

theorem eq_point_of_gen {O ι : Type} [Finite ι] {o : O → Type} [∀ a, Finite (o a)] {X : ∀ a, L.Sub (o a)} (σ : PartialFieldEmb N K) (w : Galois.Point L K)
    (h : ∀ a, N (X a) ∧ σ (X a) = w (X a)) {Y : L.Sub ι} (y : SubField.gen X Y) : σ Y = w Y := by
  have k {ι : Type} [Finite ι] {Y : L.Sub ι} (y : N Y) (l : σ Y ≤ w Y ∨ w Y ≤ σ Y) : σ Y = w Y :=
    l.elim (eq_of_le_of_rk_le · (by simp [y])) fun l => (eq_of_le_of_rk_le l (by simp [y])).symm
  let F : SubField L := ⟨N.sep (fun Y => σ Y = w Y) (by simp)
    (fun A B a b x y => k (N.inf a b) (.inr (by rw [σ.map_inf a b, x, y]; exact w.inf_le A B)))
    (fun f A a x => k (N.map a) (.inl (by rw [σ.map_map f a, x]; exact w.map_le A f))) fun f A a x => k (N.comap a) (.inr (by rw [σ.map_comap f a, x]; exact w.comap_le A f)),
    fun ι _ => (N.closed ι).isClosed_eq σ.continuousOn w.continuous.continuousOn,
    fun g A a => ⟨N.perm_mem g a.1, show σ _ = w _ by rw [σ.map_perm g a.1, w.map_perm, a.2]⟩⟩
  exact And.right ((SubField.gen_le (F := F)).2 h y)

end RankTwoForms
