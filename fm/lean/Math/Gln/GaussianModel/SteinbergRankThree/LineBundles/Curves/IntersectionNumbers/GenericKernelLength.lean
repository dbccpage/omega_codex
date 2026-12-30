import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology Submodule LinearMap Finset
universe u
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {f g : X → ℝ}

structure Semi (f : X → ℝ) : Prop where
  bdd : BddBelow (Set.range f)
  line (x y) : ∀ ε > 0, ∀ᶠ t : ℤ in cofinite, f (x + t • y) ≤ f x + ε

theorem Semi.comp (h : Semi f) (φ : Y →+ X) : Semi fun y => f (φ y) :=
  ⟨h.bdd.mono (Set.range_comp_subset_range ..), fun x y => by simpa using h.line (φ x) (φ y)⟩

theorem Semi.add_const (h : Semi f) (c : ℝ) : Semi fun x => f x + c :=
  ⟨h.bdd.range_add (by simp), fun x y ε p => (h.line x y ε p).mono fun _ _ => by linarith⟩

variable (X) in
def generic : Filter X := ⨅ s : {s : Set X // s.Nonempty ∧ ∀ x ∈ s, ∀ y, ∀ᶠ t : ℤ in cofinite, x + t • y ∈ s}, 𝓟 s

instance : (generic X).NeBot := by
  refine iInf_neBot_of_directed (fun ⟨s, ⟨x, m⟩, h⟩ ⟨t, ⟨y, n⟩, k⟩ => ⟨⟨s ∩ t, ?_, fun x m y => (h x m.1 y).and (k x m.2 y)⟩, by simp⟩)
    fun s => principal_neBot_iff.2 s.2.1
  obtain ⟨r, a, b⟩ := ((h x m (y - x)).and ((sub_right_injective (b := 1)).tendsto_cofinite.eventually (k y n (x - y)))).exists
  exact ⟨_, a, by convert b using 1; module⟩

theorem Semi.tendsto (h : Semi f) : Tendsto f (generic X) (𝓝 (⨅ x, f x)) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun x => l.trans_le (ciInf_le h.bdd x), fun b l =>
    mem_iInf_of_mem ⟨{x | f x < b}, exists_lt_of_ciInf_lt l, fun x (m : _ < _) y =>
      (h.line x y _ (half_pos (sub_pos.2 m))).mono fun t _ => show f (x + t • y) < b by linarith⟩ (mem_principal_self _)⟩

variable {R V V' : Type u} [Ring R] [Length R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [Short R V] [IsAddTorsionFree V]

theorem sum_length_ker_le (f g : V →ₗ[R] V') {n : ℕ} {t : Fin n → ℤ} (i : Function.Injective t) :
    ∑ k, rlen (ker (f + t k • g)) ≤ rlen (⊤ : Submodule R V) + n * rlen (ker f) := by
  obtain _ | n := n; · simp
  let y (j : ℕ) : (∀ k, ker (f + t k • g)) →ₗ[R] V := ∑ k, t k ^ j • ((ker (f + t k • g)).subtype ∘ₗ proj k)
  have e (j x) : y j x = ∑ k, t k ^ j • (x k).1 := by simp [y]
  let Z (j : ℕ) := ⨅ r ∈ Icc j n, ker (y r)
  have z (j x) : x ∈ Z j ↔ ∀ r, j ≤ r → r ≤ n → y r x = 0 := by simp [Z]
  have s (j) (l : j ≤ n) : rlen (Z j) + rlen ((Z (j + 1)).map (y j)) = rlen (Z (j + 1)) := by
    rw [← length_inf_ker_add_map (y j) (Z (j + 1))]; congr 2; ext; simp only [Submodule.mem_inf, z, LinearMap.mem_ker]
    exact ⟨fun h => ⟨fun r _ => h r (by omega), h j le_rfl l⟩, fun h r o => o.eq_or_lt.elim (fun e _ => e ▸ h.2) (h.1 r)⟩
  have b (j) (l : j ≤ n) : rlen (Z j) ≤ j * rlen (ker f) := by
    induction j with
    | zero =>
      suffices Z 0 = ⊥ by simp [this]
      refine eq_bot_iff.2 fun x m => funext fun k => Subtype.ext ?_
      have : ∑ r : Fin (n + 1), (Matrix.vandermonde t).adjugate r k • y r x = 0 := sum_eq_zero fun r _ => by rw [(z 0 x).1 m r (by simp) r.is_le, smul_zero]
      have d (l) := congrFun₂ (Matrix.mul_adjugate (Matrix.vandermonde t)) l k
      simp only [Matrix.mul_apply, Matrix.vandermonde_apply] at d
      simp only [e, smul_sum, smul_smul, mul_comm (Matrix.adjugate ..)] at this
      rw [sum_comm] at this
      exact zsmul_right_injective (Matrix.det_vandermonde_ne_zero_iff.2 i) (by simpa [← sum_smul, d, Matrix.one_apply, -zsmul_eq_mul] using this)
    | succ j h =>
      grw [← s j (by omega), h (by omega), Nat.cast_succ, add_one_mul]; gcongr
      rintro _ ⟨x, m, rfl⟩
      have : f (y j x) + g (y (j + 1) x) = 0 := by
        simp only [e, map_sum, ← sum_add_distrib]
        exact sum_eq_zero fun k _ => by simpa [pow_succ, mul_smul, -LinearMap.map_coe_ker] using congrArg (t k ^ j • ·) (mem_ker.1 (x k).2)
      simpa [(z _ x).1 m _ le_rfl l] using this
  have := s n le_rfl
  rw [show Z (n + 1) = ⊤ by simp [Z], realLength_pi] at this
  simp only [show ∀ A : Submodule R V, rlen (⊤ : Submodule R A) = rlen A by simp [rlen]] at this
  grw [← this, b n le_rfl, realLength_mono (A := Submodule.map ..) le_top]; push_cast; linarith [realLength_nonneg (ker f)]

theorem semi_ker : Semi fun f : V →ₗ[R] V' => rlen (ker f) := by
  refine ⟨⟨0, by simp [mem_lowerBounds]⟩, fun f g ε p => by_contra fun n => ?_⟩
  obtain ⟨k, l⟩ := exists_lt_nsmul p (rlen (⊤ : Submodule R V))
  let t := Set.Infinite.natEmbedding _ n
  have := sum_length_ker_le f g (t := fun i : Fin k => t i) (Subtype.val_injective.comp (t.injective.comp Fin.val_injective))
  replace := (card_nsmul_le_sum univ (fun i : Fin k => rlen (ker (f + (t i).1 • g))) (rlen (ker f) + ε) fun i _ => le_of_not_ge (t i.1).2).trans this
  simp at this l; linarith

theorem semi_range [Short R V'] {ι : Type} [Finite ι] {W : ι → Type u} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] [∀ i, Short R (W i)]
    [IsAddTorsionFree V'] [∀ i, IsAddTorsionFree (W i)] (A : Submodule R V') : Semi fun f : ∀ i, W i →ₗ[R] V' => -rlen (A ⊔ ⨆ i, LinearMap.range (f i)) := by
  classical
  have := Fintype.ofFinite ι
  have : IsAddTorsionFree A := A.injective_subtype.isAddTorsionFree A.subtype.toAddMonoidHom
  refine ⟨⟨-rlen (⊤ : Submodule R V'), by simp [mem_lowerBounds, realLength_mono]⟩, fun f g ε p => ?_⟩
  let φ := LinearMap.lsum R W ℕ (M := V')
  have e (f) : -rlen (A ⊔ ⨆ i, LinearMap.range (f i)) = rlen (ker (A.subtype.coprod (φ f))) - rlen (⊤ : Submodule R (A × ∀ i, W i)) := by
    rw [← length_ker_add_range (A.subtype.coprod (φ f)), range_coprod, range_subtype, range_eq_map (φ f), ← iSup_range_single, Submodule.map_iSup]
    simp only [← LinearMap.range_comp, sub_add_cancel_left]; congr! 6; ext; exact (lsum_piSingle ..).symm
  refine (semi_ker.line (A.subtype.coprod (φ f)) (.coprod 0 (φ g)) ε p).mono fun t h => ?_
  rw [e, e, show A.subtype.coprod (φ (f + t • g)) = A.subtype.coprod (φ f) + t • .coprod 0 (φ g) by
    rw [map_add, map_zsmul]; exact LinearMap.ext fun _ => by simp [add_assoc]]
  linarith

end SteinbergRankThree.Bundles.Curves.Forms
