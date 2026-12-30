import Gln.GaussianModel.Varieties.Fibre.Value.SubmoduleProduct

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound Function Finset
open Jets (rlen)
open Fintype (card)

variable {A k : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Field k] {φ : A →+* k} [RingHomSurjective φ] {p : A}

theorem pow_iSup_le {B ι : Type} [CommRing B] (s : Finset ι) (I : ι → Ideal B) (n : ι → ℕ) : s.sup I ^ (∑ i ∈ s, n i + 1) ≤ s.sup fun i => I i ^ n i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [sup_cons, sup_cons, sum_cons, add_assoc]; exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup_left ih _)

section
variable {P V ι : Type} [AddCommGroup P] [Module A P] [AddCommGroup V] [Module k V] [Fintype ι] {E W : Submodule A P} {x : ℝ}

variable (W x) in
structure Summand : Prop where
  finite : Module.Finite A W := by infer_instance
  free : Free A W := by infer_instance
  le : finrank A W ≤ x
  split : ∃ π : End A P, LinearMap.IsProj W π

theorem Summand.mono {y} (h : Summand W x) (l : x ≤ y) : Summand W y := { h with le := h.le.trans l }

def piEquiv {A P : Type} [Ring A] [AddCommGroup P] [Module A P] (W : ι → Submodule A P) : Submodule.pi .univ W ≃ₗ[A] ∀ i, W i :=
  ⟨⟨⟨fun c i => ⟨c.1 i, c.2 i trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c => ⟨(c ·), fun i _ => (c i).2⟩, fun _ => rfl, fun _ => rfl⟩

theorem Summand.pi {W : ι → Submodule A P} {x : ι → ℝ} (h : ∀ i, Summand (W i) (x i)) : Summand (.pi .univ W) (∑ i, x i) := by
  have := (h · |>.finite); have := (h · |>.free)
  choose π e using (h · |>.split)
  exact ⟨.equiv (piEquiv W).symm, .of_equiv (piEquiv W).symm, by rw [(piEquiv W).finrank_eq, finrank_pi_fintype, Nat.cast_sum]; exact sum_le_sum fun i _ => (h i).le,
    .piMap π, fun _ i _ => (e i).1 _, fun _ m => funext fun i => (e i).2 _ (m i trivial)⟩

theorem Summand.smith (h : Summand W x) (l : E ≤ W) : ∃ (n : ℕ) (v : Fin n → P) (l : Fin n → Dual A P) (a : Fin n → A), n ≤ x ∧ (∀ i, v i ∈ W) ∧
    (∀ i j, l i (v j) = if i = j then 1 else 0) ∧ E = .span A (.range fun i => a i • v i) := by
  obtain ⟨_, _, le, π, e⟩ := h
  obtain ⟨n, B, b, f, a, eq⟩ := (E.comap W.subtype).smithNormalForm (finBasis A W)
  refine ⟨n, fun i => B (f i), fun i => B.coord (f i) ∘ₗ e.codRestrict, a, le_trans (by simpa using Fintype.card_le_of_embedding f) le, by simp,
    by simp [Finsupp.single_apply, eq_comm], ?_⟩
  simpa [Submodule.map_span, ← Set.range_comp, comp_def, eq, l, Submodule.map_comap_subtype, -Basis.span_eq] using congr((($b.span_eq.symm).map (Submodule.subtype _)).map W.subtype)

theorem Summand.map (h : Summand W x) (l : E ≤ W) (r : P →ₛₗ[φ] V) : FiniteDimensional k (E.map r) ∧ finrank k (E.map r) ≤ x := by
  obtain ⟨n, v, _, a, le, -, -, rfl⟩ := h.smith l
  rw [Submodule.map_span, ← Set.range_comp]
  exact ⟨.span_of_finite _ (Set.finite_range _), le_trans (mod_cast (finrank_range_le_card _).trans (Fintype.card_fin n).le) le⟩

end

variable {I Λ Q : Type} [Ring Λ] [BigLength Λ] [AddCommGroup Q] [Module Λ Q] {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)]
  {P V : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {E W : ∀ i, Submodule A (P i)}

variable (w W) in
def Bounded : Prop := ∃ C : ℝ, ∀ i, Summand (W i) (C * card (w i))

theorem Bounded.coords (h : Bounded w W) : ∃ n, Nonempty (Coords (Fin n) w W) := by
  obtain ⟨C, h⟩ := h
  have := (h · |>.finite); have := (h · |>.free)
  choose π e using (h · |>.split)
  exact ⟨_, exists_coords (fun i k => (finBasis A (W i) k).1) (fun i k => (finBasis A (W i)).coord k ∘ₗ (e i).codRestrict) (by simp)
    (fun i x m => by simpa [(e i).codRestrict_apply_cod ⟨x, m⟩, -Basis.sum_repr] using congr(($((finBasis A (W i)).sum_repr ⟨x, m⟩)).1))
    (C := C) fun i => by simpa using (h i).le⟩

namespace Action
variable (θ : Action A Λ Q w) {d : I → ℕ} {x : ℝ}

variable {θ} in
theorem mem_of_apply {s t : Fun A Q w P} (h : ∀ l, s l = t l) (m : t ∈ θ.span E) : s ∈ θ.span E := funext h ▸ m

variable (d x) in
abbrev Ratio : Prop := Tendsto (fun i => (d i / card (w i) : ℝ)) θ.filter (𝓝 x)

variable (pos : ∀ i, 0 < card (w i))
include pos

theorem exists_ratio {C : ℝ} (h : ∀ i, d i ≤ C * card (w i)) : ∃ x, θ.Ratio d x :=
  ((isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (θ.filter.map fun i => (d i / card (w i) : ℝ)) (univ_mem' (f := θ.filter.1) fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), (div_le_iff₀ (mod_cast pos i)).2 (h i)⟩)).imp fun _ => And.right

variable (one : moduleLength Λ Q = 1) (B : Bounded w W)
include one B

theorem finLen_and_rlen_span_eq (lim : θ.Ratio (finrank A <| W ·) x) : FinLen Λ (θ.span W) ∧ rlen Λ (θ.span W) = x := by
  obtain ⟨C, h⟩ := B
  have := (h · |>.finite); have := (h · |>.free)
  choose π e using (h · |>.split)
  obtain ⟨fin, le⟩ := θ.realLength_le (E := W) one pos lim (fun i k => (finBasis A (W i) k).1) (fun i x m =>
    Set.range_comp .. ▸ Submodule.apply_mem_span_image_of_mem_span (W i).subtype ((finBasis A (W i)).mem_span ⟨x, m⟩)) (by simp)
  exact ⟨fin, le.antisymm (θ.le_rlen_span_of_dual one pos lim (fun i k => (finBasis A (W i) k).1) (fun i k => (finBasis A (W i)).coord k ∘ₗ (e i).codRestrict) (by simp)
    (by simp [Finsupp.single_apply, eq_comm]) (by simp))⟩

variable (le : ∀ i, E i ≤ W i)
include le

theorem finLen : FinLen Λ (θ.span E) :=
  have ⟨_, h⟩ := B; have ⟨_, l⟩ := θ.exists_ratio pos (h · |>.le); have := (θ.finLen_and_rlen_span_eq pos one B l).1; .of_le (moduleLength_mono (θ.span_mono le))

variable (zero : ∀ a, φ a = 0 ↔ p ∣ a) (r : ∀ i, P i →ₛₗ[φ] V i) {e : I → ℕ} (kill : θ.Kills (p ^ e ·))
include zero kill

theorem le_rlen_span_of_ratio_map (lim : θ.Ratio (fun i => finrank k ((E i).map (r i))) x) : x ≤ rlen Λ (θ.span E) := by
  have := θ.finLen pos one B le
  obtain ⟨C, h⟩ := B
  choose n v l a _ mem dual eq using fun i => (h i).smith (le i)
  have sub := kill.span_le (E := fun i => E i ⊔ (p ^ e i • LinearMap.id).range) (F := E) (.of_forall fun i x m => by
    obtain ⟨y, m, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m; exact ⟨-z, by simpa⟩)
  have := FinLen.of_le (moduleLength_mono sub)
  classical
  refine le_trans ?_ (realLength_mono sub)
  refine θ.le_rlen_span_of_dual (β := fun i => {j // φ (a i j) ≠ 0}) one pos lim (v · ·) (l · ·) (fun i j => ?_) (by simp [dual]) (.of_forall fun i => ?_)
  · obtain ⟨b, z⟩ := φ.surjective (φ (a i j))⁻¹
    obtain ⟨c, z⟩ := (zero (1 - b * a i j)).1 (by simp [z, j.2])
    obtain ⟨b, c, z⟩ := IsCoprime.pow_right (n := e i) (x := a i j) (y := p) ⟨b, c, by linear_combination -z⟩
    exact Submodule.mem_sup.2 ⟨_, Submodule.smul_mem _ b ((eq i).ge (Submodule.subset_span ⟨j, rfl⟩)), _, ⟨c • v i j, rfl⟩, by simp [smul_smul, ← add_smul, z]⟩
  · have := FiniteDimensional.span_of_finite k (Set.finite_range fun j : {j // φ (a i j) ≠ 0} => r i (v i j))
    refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := k) fun j : {j // φ (a i j) ≠ 0} => r i (v i j))
    rw [eq, Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    by_cases z : φ (a i j) = 0 <;> rw [map_smulₛₗ]
    exacts [by simp [z], Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, z⟩, rfl⟩)]

theorem rlen_span_le_of_ratio (ker : ∀ i x, r i x = 0 → ∃ y, p • y = x) (U : ∀ i, Submodule k (V i)) [∀ i, FiniteDimensional k (U i)] (lim : θ.Ratio (finrank k <| U ·) x)
    (near : ∀ᶠ i in θ.filter, ∀ x ∈ W i, ∀ j < e i, p ^ j • x ∈ E i → r i x ∈ U i) : rlen Λ (θ.span E) ≤ x := by
  obtain ⟨C, h⟩ := B
  choose n v l a _ mem dual eq using fun i => (h i).smith (le i)
  classical
  obtain ⟨_, le⟩ := θ.realLength_le (β := fun i => {j // ¬p ^ e i ∣ a i j}) one pos lim (v · ·) (fun _ => le_rfl) <| near.mono fun i near => by
    refine LinearIndependent.fintype_card_le_finrank (R := k) (b := fun j => ⟨r i (v i j), ?_⟩) (.of_comp (U i).subtype (Fintype.linearIndependent_iff.2 fun c z j => ?_))
    · obtain ⟨b, z, nb⟩ := FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd ⟨e i, fun d => j.2 ((pow_dvd_pow p (Nat.le_succ _)).trans d)⟩
      exact ((U i).smul_mem_iff ((zero b).not.2 nb)).1 (map_smulₛₗ (r i) .. ▸ near _ (Submodule.smul_mem _ b (mem i j)) _
        (not_le.1 fun l => j.2 ((pow_dvd_pow p l).trans ⟨b, z⟩)) (by rw [smul_smul, ← z]; exact (eq i).ge (Submodule.subset_span ⟨j, rfl⟩)))
    obtain ⟨c, rfl⟩ := φ.surjective.comp_left c
    obtain ⟨y, z⟩ := ker i (∑ j, c j • v i j) (by simpa using z)
    exact (zero _).2 ⟨l i j y, by simpa [dual, Subtype.coe_inj] using congr(l i j $z.symm)⟩
  refine (realLength_mono (kill.span_le (.of_forall fun i x m => ?_))).trans le
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ((eq i).le m)
  choose y m using fun j => show ∃ y, c j • a i j • v i j + p ^ e i • y ∈ Submodule.span A (.range fun j : {j // ¬p ^ e i ∣ a i j} => v i j) from
    (em (p ^ e i ∣ a i j)).elim (fun ⟨b, z⟩ => ⟨-(c j * b) • v i j, Set.mem_of_eq_of_mem (by rw [z]; module) (zero_mem _)⟩)
      fun n => ⟨0, by rw [smul_zero, add_zero]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, n⟩, rfl⟩))⟩
  exact ⟨∑ j, y j, by simpa only [smul_sum, sum_add_distrib] using sum_mem fun j (_ : j ∈ univ) => m j⟩

end Action
end GaussianVarieties.Fibre
