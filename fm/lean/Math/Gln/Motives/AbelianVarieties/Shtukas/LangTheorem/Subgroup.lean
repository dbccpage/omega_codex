import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.FreeLists
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicSummand
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Function Fibre Finset Module

variable {I : Index} {S : I → System} {φ : Fibre I S} {R M P Q : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [AddCommGroup P] [Module R P] {n b : I → ℕ} {ε ν : ℝ}

theorem exists_diff' {X X' M Z : Type} [AddCommGroup X] [AddCommGroup X'] [DecidableEq X] [DecidableEq X'] [Finite Z] [Nonempty M]
    (m : M → X) (f : X →+ X') (ι : Z → X) (K : M → Prop) (h : ∀ y, f y = 0 → ∃ x, m x = y ∧ K x ∧ ∃ z, ι z = m x)
    {Ξ : Finset X} (ne : Ξ.Nonempty) : ∃ Ξ' : Finset M, Ξ'.Nonempty ∧ (∀ x ∈ Ξ', K x ∧ ∃ a ∈ Ξ, m x + a ∈ Ξ) ∧
      #Ξ ≤ #(Ξ'.image m) * #(Ξ.image f) ∧ #(Ξ'.image m) ≤ Nat.card Z := by
  classical
  obtain ⟨a, ha, mx⟩ := exists_max_image Ξ (fun a => #{y ∈ Ξ | f y = f a}) ne
  set A := {y ∈ Ξ | f y = f a}
  choose! z hz hK hι using fun y (hy : y ∈ A) => h (y - a) (by rw [map_sub, (mem_filter.1 hy).2, sub_self])
  refine ⟨A.image z, ⟨z a, mem_image_of_mem z (by simp [A, ha])⟩, forall_mem_image.2 fun y hy =>
    ⟨hK y hy, a, ha, by rw [hz y hy, sub_add_cancel]; exact (mem_filter.1 hy).1⟩, ?_, ?_⟩
  · rw [image_image, image_congr (f := m ∘ z) (g := (· - a)) hz, card_image_of_injective _ sub_left_injective]
    exact card_le_mul_card_image _ _ (forall_mem_image.2 mx)
  · let _ := Fintype.ofFinite Z
    rw [Nat.card_eq_fintype_card, image_image]
    exact (card_le_card (t := univ.image ι) (image_subset_iff.2 fun y hy => by simpa using hι y hy)).trans card_image_le

open Classical in
theorem exists_diff [Module.Finite R P] {n : ℕ} (e : (P × Q) ≃ₗ[R] M) {g : M →ₗ[R] Q} (hg : ∀ z, g (e z) = z.2)
    {Ξ : Finset (Res R M n)} (ne : Ξ.Nonempty) : ∃ Ξ' : Finset M, Ξ'.Nonempty ∧
      (∀ x ∈ Ξ', g x = 0 ∧ ∃ a, Res.mk R n a ∈ Ξ ∧ Res.mk R n (x + a) ∈ Ξ) ∧
      #Ξ ≤ #(Ξ'.image (Res.mk R n)) * #(Ξ.image (Res.map n g)) ∧ #(Ξ'.image (Res.mk R n)) ≤ Nat.card (Res R P n) := by
  refine (exists_diff' (Res.mk R n) (Res.map n g) (Res.map n (e.toLinearMap ∘ₗ .inl R P Q)) (g · = 0)
    (Res.mk_surjective.forall.2 <| e.surjective.forall.2 fun z k => ?_) ne).imp fun _ h =>
    ⟨h.1, fun x m => ⟨(h.2.1 x m).1, Res.mk_surjective.exists.1 (h.2.1 x m).2⟩, h.2.2⟩
  rw [Res.map_mk, hg] at k
  obtain ⟨w, hw⟩ := Res.mk_eq_zero.1 k
  refine ⟨e (z.1, 0), (Res.mk_eq_mk.2 ⟨e (0, w), ?_⟩).symm, hg _, Res.mk R n z.1, Res.map_mk _ _⟩
  rw [← map_sub, ← map_smul]; congr 1; ext <;> simp [hw]

variable [Module.Free R M] [Module.Finite R M] [Module.Free R Q] [Module.Finite R Q]

omit [Module.Finite R Q] in
theorem exists_split {g : M →ₗ[R] Q} (h : Surjective g) :
    ∃ e : ((Fin (finrank R M - finrank R Q) → R) × Q) ≃ₗ[R] M, ∀ z, g (e z) = z.2 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g .id h
  have gs (y) : g (s y) = y := congr($hs y)
  have c : IsCompl (LinearMap.range s) (LinearMap.ker g) := by
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun x _ =>
      Submodule.mem_sup.2 ⟨_, ⟨g x, rfl⟩, x - s (g x), by simp [gs], by simp⟩⟩
    rintro _ ⟨y, rfl⟩ (z : g _ = 0)
    rw [(gs y).symm.trans z, map_zero]
  let f := LinearEquiv.ofInjective s (LeftInverse.injective gs)
  have := Module.Free.of_equiv f
  have := Adic.free_of_isCompl c
  have rk := Adic.finrank_add_of_isCompl c
  rw [← f.finrank_eq] at rk
  exact ⟨((Module.finBasisOfFinrankEq R (LinearMap.ker g) (by omega)).equivFun.symm.prodCongr f).trans
    (Submodule.prodEquivOfIsCompl _ _ c.symm), fun z => by simp [f, gs]⟩

theorem exists_splits {g : I → M →ₗ[R] Q} (h : ∀ᶠ i in I.𝒰, Surjective (g i)) : ∃ k, k + finrank R Q = finrank R M ∧
    ∃ e : I → ((Fin k → R) × Q) ≃ₗ[R] M, ∀ᶠ i in I.𝒰, ∀ z, g i (e i z) = z.2 := by
  obtain ⟨e, -⟩ := exists_split h.exists.choose_spec
  have := Nonempty.intro e
  exact ⟨_, by simpa using e.finrank_eq, I.skolem (h.mono fun _ => exists_split)⟩

theorem subgroup_list [StateTheory] [NoisesExist] [Module.Free R P] [Module.Finite R P]
    {Φ : ∀ i, (S i).Flag (Res R M (n i))} (h : φ.State Φ) (hn : I.PowSize R n ν) (le : b ≤ n) (hb : I.PowSize R b ε)
    (hε : 0 < ε) (e : I → (P × Q) ≃ₗ[R] M) {g : I → M →ₗ[R] Q} (hg : ∀ i z, g i (e i z) = z.2) {p w : ℕ} {d : ℝ}
    {Ξ : ℕ → ∀ i, Finset (Res R M (n i))} (ne : ∀ k i, (Ξ k i).Nonempty)
    (lev : ∀ k < p + w, ∀ x : I → M, (∀ᶠ i in I.𝒰, Res.mk R (n i) (x i) ∈ Ξ k i) →
      φ.Mor (fun i => (((k + 1) / ((p + w : ℕ) + 2) : ℝ) • ((S i).β R (n i) (b i)))) Φ (ray R n x))
    (cnt : ∀ᶠ i in I.𝒰, (∑ k ∈ range (p + w), Real.log (Nat.card (Res R M (n i)) / #(Ξ k i))) / ((p + w : ℕ) + 2) ≤
      Real.log (Nat.card (Res R M (n i))) - d * I.U i) :
    ∃ (J : ℕ) (x : Fin J → I → M) (l : Fin J → Fin w), (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧
      (∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) ∧
      (∀ j, φ.Mor (fun i => ((((p + l j : ℕ) + 1) / ((p + w : ℕ) + 2) : ℝ) • ((S i).β R (n i) (b i)))) Φ (ray R n (x j))) ∧
      (p + w + 2) * (d - φ.rk Φ fun i => Res.map (n i) (g i)) ≤ (2 * finrank R M + p * finrank R P) * ν +
        (∑ j, (l j + 1 : ℝ) + (p + w) * (finrank R Q + 1) + w * (finrank R M + 1)) * ε := by
  classical
  choose Ξ' ne' mem mul small using fun k i => exists_diff (e i) (hg i) (ne k i)
  let out {i} : Res R M (n i) → M := surjInv Res.mk_surjective
  have mo {i} (y : Res R M (n i)) : Res.mk R (n i) (out y) = y := surjInv_eq _ y
  obtain ⟨J', y, l', my, fy, cy⟩ := exists_list hn.modulus hb hε (fun i => g i) (p + w) (fun k i => (Ξ k i).image out)
    fun k i => (ne k i).image _
  obtain ⟨J, x, l, mx, fx, cx⟩ := exists_list hn.modulus hb hε (fun _ x => x) w (fun k => Ξ' (p + k)) fun k => ne' _
  refine ⟨J, x, l, fun j => (mx j).mono fun i m => (mem _ _ _ m).1, fx, fun j => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := I.skolem ((mx j).mono fun i m => (mem _ _ _ m).2)
    refine ((lev _ (by simp) _ (ha.mono fun _ h => h.2)).sub (lev _ (by simp) _ (ha.mono fun _ h => h.1))).ext fun i z => ?_
    simp [Res.map_toSpanSingleton]
  have rk := sum_le_rk (u := fun j => ((l' j + 1) / ((p + w : ℕ) + 2) : ℝ)) h hn.modulus le hb
    (fun j => ⟨by positivity, div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩)
    (fun j => lev _ (l' j).2 (y j) ((my j).mono fun i m => by obtain ⟨z, m, e⟩ := mem_image.1 m; rwa [← e, mo])) fy
  rw [← sum_mul, ← sum_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), Nat.cast_add] at rk
  have lim := (((hn.card_res M).tendsto.const_mul 2).add ((hn.card_res P).tendsto.const_mul (p : ℝ))).add
    ((hb.const_mul two_pos).tendsto.const_mul
      (∑ j, (l' j + 1 : ℝ) + ∑ j, (l j + 1 : ℝ) + (p + w) * (finrank R Q + 1) + w * (finrank R M + 1)))
  suffices (p + w + 2) * d ≤ _ from by linarith [(this.trans_eq lim.limUnder_eq :)]
  refine (ge_of_tendsto lim ?_).trans_eq lim.limUnder_eq.symm
  filter_upwards [cnt, cx, cy] with i cnt cx cy
  have im (k) : ((Ξ k i).image out).image (fun x => Res.mk R (n i) (g i x)) = (Ξ k i).image (Res.map (n i) (g i)) := by
    rw [image_image]; exact image_congr fun z _ => congrArg (Res.map (n i) (g i)) (mo z)
  have p₁ (k) : (0 : ℝ) < #(Ξ k i) := by simpa using ne k i
  have p₂ (k) : (0 : ℝ) < #((Ξ' k i).image (Res.mk R (n i))) := by simpa using ne' k i
  have p₃ (k) : (0 : ℝ) < #((Ξ k i).image (Res.map (n i) (g i))) := by simpa using ne k i
  have a := sum_le_sum (s := range (p + w)) fun k _ => (Real.log_le_log (p₁ k)
    (mod_cast mul k i)).trans_eq (Real.log_mul (p₂ k).ne' (p₃ k).ne')
  have b := sum_le_sum (s := range p) fun k _ => Real.log_le_log (p₂ k) (Nat.cast_le.2 (small k i))
  rw [sum_add_distrib, sum_range_add (fun k => Real.log #((Ξ' k i).image _))] at a
  rw [div_le_iff₀ (by positivity)] at cnt
  simp only [im, Real.log_div (Nat.cast_pos.2 (Nat.card_pos (α := Res R M (n i)))).ne' (p₁ _).ne', sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_add] at cnt cy b
  simp only [mul_div_assoc', ← add_div]
  rw [le_div_iff₀ (I.U_pos i)]
  linarith

end ShtukaTheory.Lang
