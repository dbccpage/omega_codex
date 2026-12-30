import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.Coordinates
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.AlmostHomomorphisms

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale Function
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Grading

variable (P : Points) {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

section

variable {R α β : Type} [CommRing R] [Finite R] {M : ℕ} [NeZero M] {kind : Bool} {N : Ideal R} {ψ : σ → R} {j : σ} {u : R}

structure Degenerates (kind : Bool) (N : Ideal R) (ψ : σ → R) (κ : (σ → Digit R M) → α) : Prop where
  uniform : IsUniform κ
  line : kind = true → P.noise κ ∔ P.infoMod (layer M true fun _ => N) = P.infoMod (wholeLine M N ψ)
  plane : kind = false → P.info κ ∔ P.infoMod (layer M false fun _ => N) = P.infoMod ((layer M false fun _ => N) ⊓ (dot M ψ).ker)
  mass : P.mass (datum P (Fintype.card σ) kind (P.noise κ)) = -logIndex (layer M kind fun _ : σ => N)

theorem Degenerates.congr {P} {κ : (σ → Digit R M) → α} {κ' : (σ → Digit R M) → β} (h : Degenerates P kind N ψ κ)
    (e : ∀ x y, κ x = κ y ↔ κ' x = κ' y) : Degenerates P kind N ψ κ' :=
  ⟨h.uniform.congr e, P.noise_infoSubWhole_congr e ▸ h.line, P.info_congr e ▸ h.plane, P.noise_infoSubWhole_congr e ▸ h.mass⟩

variable (M N) in
def along (u : R) (j : σ) : (σ → Digit R M) →+ Digit R M ⧸ tail M true N :=
  (QuotientAddGroup.mk' _).comp (.mk' (fun x => (u * (x j).1, 0)) (by simp [mul_add]))

theorem along_eq {x : σ → Digit R M} {z : Digit R M} : along M N u j x = z ↔ u * (x j).1 - z.1 ∈ N :=
  QuotientAddGroup.eq_iff_sub_mem.trans (by simp [mem_tail])

theorem along_line (hu : u * ψ j = 1) {J : Digit R M → σ → Digit R M} (hJ : ∀ z l, (J z l).1 = ψ l * z.1) (z) :
    along M N u j (J z) = z := along_eq.2 (by simp [hJ, ← mul_assoc, hu])

theorem degenerates_line (hu : u * ψ j = 1) {J : Digit R M → σ → Digit R M} (hJ : ∀ z l, (J z l).1 = ψ l * z.1)
    {sec : Digit R M ⧸ tail M true N → Digit R M} (mk : ∀ q, (sec q : Digit R M ⧸ tail M true N) = q) :
    Degenerates P true N ψ fun x => x - J (sec (along M N u j x)) := by
  have inv q : along M N u j (J (sec q)) = q := (along_line hu hJ _).trans (mk q)
  have frame := isFrame_retract (along M N u j) inv
  refine ⟨frame.left, fun _ => ?_, nofun, ?_⟩
  · have zero x : along M N u j x = 0 ↔ u * (x j).1 ∈ N := by simpa using along_eq (z := 0) (x := x)
    have mem z : (J z : _ ⧸ wholeLine M N ψ) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨z.1, by simp [hJ]⟩
    have inj : Injective fun x : σ → Digit R M => (x - J (sec (along M N u j x)), (x : _ ⧸ layer M true fun _ : σ => N)) := fun x y e => by
      rw [Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem] at e
      exact frame.eq x y e.1 (by rw [← sub_eq_zero, ← map_sub, zero]; exact N.mul_mem_left _ (mem_layer.1 e.2 j).1)
    have factors x y (e : x - J (sec (along M N u j x)) = y - J (sec (along M N u j y))) : (x : _ ⧸ wholeLine M N ψ) = y := by
      simpa [mem] using congrArg (QuotientAddGroup.mk (s := wholeLine M N ψ)) e
    have := (P.info_coneAdd_info (isUniform_mk _) (isUniform_mk (wholeLine M N ψ)) (isUniform_of_injective inj) factors
      (mk_factorsThrough (layer_le_wholeLine ψ)) fun x y e => by
        obtain ⟨z, a, b⟩ := frame.exists_pair x y
        obtain ⟨c, hc⟩ := QuotientAddGroup.eq_iff_sub_mem.1 ((factors _ _ a).trans e)
        rw [← sub_eq_zero, ← map_sub, zero] at b
        have : c ∈ N := by convert sub_mem b (N.mul_mem_left u (hc j)) using 1; linear_combination (-c) * hu
        exact ⟨z, a, QuotientAddGroup.eq_iff_sub_mem.2 (mem_layer.2 fun l =>
          ⟨(Submodule.sub_mem_iff_left _ (N.mul_mem_left _ this)).1 (hc l), nofun⟩)⟩).1
    rw [P.info_of_injective inj, coneAdd_comm, coneAdd_comm (P.whole _)] at this
    rw [coneAdd_comm, Points.noise, ← P.coneAdd_neg_assoc, Points.infoMod, this, P.coneAdd_whole_neg]; rfl
  · rw [datum, P.mass_smul, P.mass_noise frame.left, ← frame.logRange_add, logIndex_layer,
      logRange_of_surjective (Z := along M N u j) fun q => ⟨_, inv q⟩]
    simp [logIndex, AddSubgroup.index]

theorem degenerates_plane (hu : u * ψ j = 1) {Φ : (σ → Digit R M) → Digit R M}
    (hΦ : ∀ x, ∀ t ∈ layer M false fun _ => N, Φ (x + t) = Φ x + (dot M ψ t, 0))
    {sec : Digit R M ⧸ tail M false N → Digit R M} (mk : ∀ q, (sec q : Digit R M ⧸ tail M false N) = q) :
    Degenerates P false N ψ fun x => Φ x - sec (Φ x) := by
  generalize def_κ : (fun x => Φ x - sec (Φ x)) = κ
  have mem x : κ x ∈ tail M false N := def_κ ▸ QuotientAddGroup.eq_iff_sub_mem.1 (mk _).symm
  have add x t (h : t ∈ layer M false fun _ => N) : κ (x + t) = κ x + (dot M ψ t, 0) := by
    have : (((dot M ψ t, 0) : Digit R M) : _ ⧸ tail M false N) = 0 := (QuotientAddGroup.eq_zero_iff _).2
      (mem_tail.2 ⟨N.sum_mem fun l _ => N.mul_mem_left _ (mem_layer.1 h l).1, fun _ => rfl⟩)
    simp only [← def_κ, hΦ x t h, QuotientAddGroup.mk_add, this, add_zero]; abel
  have onto (x : σ → Digit R M) z (h : z ∈ tail M false N) : ∃ y, κ y = z ∧ (y : _ ⧸ layer M false fun _ : σ => N) = x := by
    have k := mem_tail.1 (sub_mem h (mem x))
    have t := single_mem (M := M) (kind := false) (n := fun _ => N) (j := j) (N.mul_mem_left u k.1)
    refine ⟨_, ?_, QuotientAddGroup.mk_add_of_mem x t⟩
    rw [add _ _ t, dot_single, mul_left_comm, ← mul_assoc, hu, one_mul, ← k.2 rfl]; exact add_sub_cancel ..
  have same (x y : σ → Digit R M) : (x : _ ⧸ (layer M false fun _ : σ => N) ⊓ (dot M ψ).ker) = (y : σ → Digit R M) ↔
      κ x = κ y ∧ (x : _ ⧸ layer M false fun _ : σ => N) = y := by
    obtain ⟨t, rfl⟩ := add_left_surjective y x
    simp only [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_left, AddSubgroup.mem_inf]
    by_cases h : t ∈ layer M false fun _ => N <;> simp [h, add]
  have indep : IsIndependent κ (QuotientAddGroup.mk (s := layer M false fun _ : σ => N)) :=
    ⟨fun x y => onto y _ (mem x), (isUniform_mk _).congr fun x y => (same x y).trans (by simp)⟩
  refine ⟨indep.left, nofun, fun _ => (P.info_eq_coneAdd indep same).symm, ?_⟩
  have : Set.range κ = tail M false N := Set.Subset.antisymm (Set.range_subset_iff.2 mem) fun z h => (onto 0 z h).imp fun _ => And.left
  rw [datum, P.noise_infoSubWhole_coneAdd_whole, P.mass_coneAdd, P.mass_smul, P.mass_info indep.left, P.mass_neg, logRange, this, logIndex_layer,
    logIndex_eq, Nat.card_fun, Nat.cast_pow, log_pow, Nat.card_eq_fintype_card (α := σ), NNReal.coe_natCast, SetLike.coe_sort_coe]
  ring

theorem BarycentreData.graded {P} {V : Type} [Fintype V] (m : BarycentreData P V (σ → Digit R M) (Fintype.card σ)) {cls : V → σ} {ψ : V → σ → R}
    {ε : ℝ} {ϖ : R} (nil : IsNilpotent ϖ) (axis : ∀ k, IsAxis ϖ (ψ k) (cls k)) (weight : ∀ j, |∑ k with cls k = j, (m.w k : ℝ) - 1| ≤ ε)
    {κ : V → (σ → Digit R M) → α} (h : ∀ k, Degenerates P kind N (ψ k) (κ k)) {η}
    (hη : η = m.bar fun k => (Fintype.card σ : ℝ≥0)⁻¹ • datum P (Fintype.card σ) kind (P.noise (κ k))) :
    ‖η‖ ^ 2 + ⟪η, P.infoMod (layer M kind fun _ => N)⟫ ≤ Fintype.card σ * ε * log (Nat.card (σ → Digit R M)) := by
  have ne : (Fintype.card σ : ℝ≥0) ≠ 0 := by simp
  have mass : P.mass η = -logIndex (layer M kind fun _ : σ => N) := by
    simp only [hη, m.mass_bar, P.mass_smul, (h _).mass, ← Finset.sum_mul, m.total]; simp
  cases kind
  · simp only [datum, smul_coneAdd _ _ (P.neg _), inv_smul_smul₀ ne, P.noise_infoSubWhole_coneAdd_whole] at hη
    rw [m.bar_coneAdd const_neg (by simp [m.mass_bar]) _ (t := 1) (by simp [← Finset.sum_mul, m.total]), one_smul] at hη
    have := m.planes nil axis weight (fun k => .info (κ k)) (fun k => (P.norm_info_sq_le _).trans (logRange_le_log_card _)) fun k => (h k).plane rfl
    rw [hη, P.mass_coneAdd, P.mass_neg] at mass
    rw [hη, norm_coneAdd_sq, P.coneAdd_neg_inner, P.norm_neg_sq, P.inner_neg, P.mass_infoMod]
    linarith
  · simp only [datum, inv_smul_smul₀ ne] at hη
    exact hη ▸ m.lines nil axis weight (fun k => .noise (κ k))
      (fun k => (P.norm_noise_sq (h k).uniform).trans_le (sub_le_self _ (logRange_nonneg _))) fun k => (h k).line rfl

end

variable {I : Type} {S : Scale I} {R A : I → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {D : ∀ i, Set (Digit (R i) (M i))} {N : ∀ i, Ideal (R i)} {ψ : ∀ i, σ → R i} {j : I → σ}

variable (S) in
def HasGauge (kind : Bool) (N : ∀ i, Ideal (R i)) (ψ : ∀ i, σ → R i) (e : ∀ i, (σ → Digit (R i) (M i)) ≃ A i) (K : ∀ i, Set (A i)) : Prop :=
  ∃ κ : ∀ i, A i → ℕ, S.IsGauge κ K ∧ S.Maps (fun _ x => x) (fun i => almostKer (κ i)) K ∧
    ∀ i, Degenerates P kind (N i) (ψ i) fun x => κ i (e i x)

theorem hasGauge_line (approx : S.IsApprox D) (h : IsComplement S D fun i => tail (M i) true (N i)) (unit : ∀ i, IsUnit (ψ i (j i)))
    {e : ∀ i, (σ → Digit (R i) (M i)) ≃ A i} {f : ∀ i, (σ → Digit (R i) (M i)) →+ A i} (c : S.Close (fun i => e i) fun i => f i)
    {l : ∀ i, Digit (R i) (M i) → A i} (hom : S.IsAlmostHom l) (J : ∀ i, Digit (R i) (M i) → σ → Digit (R i) (M i))
    (hJ : ∀ i z k, (J i z k).1 = ψ i k * z.1) (eq : ∀ i z, f i (J i z) = l i z) : HasGauge P S true N ψ e fun i => l i '' D i := by
  choose u hu using fun i => (unit i).exists_left_inv
  obtain ⟨sec, s⟩ := exists_isSection approx h
  have he := (isAlmostHom f).congr c.symm
  have eJ : S.Close (fun i z => e i (J i z)) l := by simpa only [eq] using c.comp J
  have Je : S.Close (fun i z => (e i).symm (l i z)) J := by simpa using he.symm.close eJ.symm
  have homJ := (he.symm.comp hom).congr Je
  have homκ := isAlmostHom_id.sub (homJ.comp (s.hom.comp (isAlmostHom fun i => along (M i) (N i) (u i) (j i))))
  have deg i := degenerates_line P (hu i) (hJ i) (s.mk_eq i)
  obtain ⟨κ, same, a, b⟩ := exists_nat (K := fun i => l i '' D i) (homκ.comp he.symm) (fun i => (deg i).uniform.comp_equiv (e i).symm) fun Ω g => by
    rw [hom.within_image]
    refine ⟨fun few => ⟨_, s.within.comp fun i x => along (M i) (N i) (u i) (j i) ((e i).symm (g i x)), ?_⟩, fun ⟨z, w, k⟩ => ?_⟩
    · simpa using (he.close ⟨few⟩).trans (eJ.comp _)
    · refine (homκ.close ((he.symm.close k).trans (Je.comp z))).fewValues_of_close ?_
      simpa only [along_line (hu _) (hJ _)] using (homJ.close (s.close w)).few
  exact ⟨κ, a, b, fun i => (deg i).congr (by simp [same])⟩

theorem hasGauge_plane (approx : S.IsApprox D) (h : IsComplement S D fun i => tail (M i) false (N i)) (unit : ∀ i, IsUnit (ψ i (j i)))
    {e : ∀ i, A i ≃ (σ → Digit (R i) (M i))} {f : ∀ i, A i →+ σ → Digit (R i) (M i)} (c : S.Close (fun i => e i) fun i => f i)
    {φ : ∀ i, A i → Digit (R i) (M i)} {Φ : ∀ i, (σ → Digit (R i) (M i)) → Digit (R i) (M i)} (hom : S.IsAlmostHom Φ)
    (hΦ : ∀ i x, ∀ t ∈ layer (M i) false fun _ => N i, Φ i (x + t) = Φ i x + (dot (M i) (ψ i) t, 0)) (eq : ∀ i m, Φ i (f i m) = φ i m) :
    HasGauge P S false N ψ (fun i => (e i).symm) fun i => almostPreimage (φ i) (D i) := by
  choose u hu using fun i => (unit i).exists_left_inv
  obtain ⟨sec, s⟩ := exists_isSection approx h
  have he := hom.comp ((isAlmostHom f).congr c.symm)
  have close : S.Close (fun i m => Φ i (e i m)) φ := by simpa only [eq] using hom.close c
  have deg i := degenerates_plane P (hu i) (hΦ i) (s.mk_eq i)
  obtain ⟨κ, same, a, b⟩ := exists_nat (K := fun i => almostPreimage (φ i) (D i))
    (he.sub (s.hom.comp ((isAlmostHom fun _ => QuotientAddGroup.mk' _).comp he))) (fun i => (deg i).uniform.comp_equiv (e i)) fun Ω g => by
    rw [(he.congr close).within_preimage approx]
    exact ⟨fun few => ((close.comp g).symm.trans ⟨few⟩).within (s.within.comp _), fun w => (s.close ((close.comp g).within w)).few⟩
  exact ⟨κ, a, b, fun i => (deg i).congr (by simp [same])⟩

end FontaineMazurTheory.Local.Lattice.Grading
