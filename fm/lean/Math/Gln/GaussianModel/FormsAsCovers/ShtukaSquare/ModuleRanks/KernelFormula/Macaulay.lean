import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.ThickModules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.BoundedPresentation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixAsOperator

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal NNReal
variable {R 𝔾 ι : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {J : Set (ℝ × R)} {C : ℝ} {k k' : ℚ} {B B' : ℝ≥0}

section
variable {Y : Space R} [Fintype ι] [DecidableEq ι] {E : ι → ι → R}

theorem card_mul_norm (units : Hall.IsUnits E) (i) : Fintype.card ι * ‖E i i‖ = 1 := by
  have le (i j) : ‖E j j‖ ≤ ‖E i i‖ := by simpa [units.mul] using (rank_mul_le_left (E j i * E i i) (E i j)).trans (rank_mul_le_right ..)
  have this (Z : Finset ι) : Z.card * ‖E i i‖ = ‖∑ j ∈ Z, E j j‖ := by
    induction Z using Finset.cons_induction with
    | empty => simp
    | cons j Z n e =>
      rw [Finset.sum_cons, OpField.rank_add, ← e, (le i j).antisymm (le j i)] <;> simp +contextual [Finset.sum_mul, Finset.mul_sum, units.mul, n, add_mul, add_comm]
  simpa [units.sum] using this .univ

theorem corner (units : Hall.IsUnits E) (const : ∀ i j, E i j ∈ consts R) (gens : IsGens J) (comm : ∀ i j, ∀ p ∈ J, Commute (E i j) p.2) (Z : Finset ι) (b) :
    ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, Fintype.card ι * N.G (N.im (∑ i ∈ Z, E i i) b b) (N.cl J b) ≤ Z.card * N.quo J b := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (ThickModuleData.has (const_mem (const i j))).and
    (ThickModuleData.takes (Y := Y) (a := b) (.of_commute gens (const_mem (const i j)) (comm i j)) gens gens (add_zero _))] with N h
  have mem (i j) : E i j ∈ N.𝓡.sec (b - b) := (h i j).1.mem
  have le : N.im (∑ i ∈ Z, E i i) b b ≤ Z.sup fun i => N.im (E i i) b b := by
    rintro _ ⟨ξ, x, rfl⟩
    rw [N.thick.map_sum Z fun i => mem i i, LinearMap.sum_apply]
    exact sum_mem fun i m => Finset.le_sup (f := fun i => N.im (E i i) b b) m ⟨ξ, x, rfl⟩
  grw [le, N.G.finsetSup_le, Finset.mul_sum, ← nsmul_eq_mul Z.card]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  let φ : N.M.V →ₗ[N.Λ] ι → N.M.V := .pi fun j => N.M.act b b (E i j)
  refine le_trans (by simp) ((N.G.mono (X := .pi .univ fun _ => N.im (E i i) b b) (Y := .pi .univ fun _ => N.cl J b) (fun ξ m => ?_)
    (map_le_iff_le_comap.2 fun ξ m j _ => (h i j).2 m)).trans (N.G.map_le φ (N.M.part b) (N.cl J b)))
  choose η x e using fun j => m j trivial
  exact ⟨∑ j, N.M.act b b (E j i) (η j), sum_mem fun j _ => N.thick.mem_part (mem j i) (x j), funext fun j => by
    simp [φ, N.thick.act_act (mem ..) (mem ..), units.mul, apply_ite (N.M.act b b), DFunLike.ite_apply, N.thick.zero, e]⟩

variable (Y) in
def Cuts (e : R) (r : ℝ) : Prop := e ∈ consts R ∧ ∀ b, ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, N.G (N.im e b b) (N.cl ∅ b) ≤ .ofReal r * N.quo ∅ b

variable (Y) in
theorem exists_cuts {r : ℚ} (p : 0 ≤ r) (l : r ≤ 1) : ∃ e : R, e * e = e ∧ ‖e‖ = r ∧ Cuts Y e r ∧ Cuts Y (1 - e) (1 - r) := by
  lift r to ℚ≥0 using p
  have : NeZero r.den := ⟨r.den_ne_zero⟩
  obtain ⟨E, units, const, -⟩ := exists_passing (R := R) (Fin r.den) Set.countable_empty
  obtain ⟨Z, -, card⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (Fin r.den))) (n := r.num) (by
    simpa using NNRat.le_def.1 (show r ≤ 1 from mod_cast l))
  have pos : (0 : ℝ) < r.den := by positivity
  have key (Z : Finset (Fin r.den)) : ‖∑ i ∈ Z, E i i‖ ≤ Z.card / r.den ∧ Cuts Y (∑ i ∈ Z, E i i) (Z.card / r.den) :=
    ⟨(norm_sum_le ..).trans (by simp [fun i => eq_inv_of_mul_eq_one_right (card_mul_norm units i), div_eq_mul_inv]), sum_mem fun i _ => const i i, fun b => (corner units const .empty (by simp) Z b).mono fun N l => by
      rw [ENNReal.ofReal_div_of_pos pos, ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]; simpa using l⟩
  have a := key Z; have b := key Zᶜ
  have eq : (Z.card / r.den : ℝ) = (r : ℚ) := by rw [card, ← NNRat.cast_def]; simp
  rw [eq_sub_of_add_eq ((Z.sum_compl_add_sum _).trans units.sum), Finset.card_compl, Nat.cast_sub Z.card_le_univ, Fintype.card_fin, sub_div, div_self pos.ne'] at b
  rw [eq] at a b
  refine ⟨_, by simp +contextual [Finset.sum_mul_sum, units.mul], a.1.antisymm ?_, a.2, b.2⟩
  linarith [b.1, norm_le_norm_add_norm_sub' 1 (∑ i ∈ Z, E i i), show ‖(1 : R)‖ = 1 by simp]

variable (Y) in
def Grows (k : ℚ) (B : ℝ≥0) : Prop := ∀ ⦃J⦄, IsGens J → ∀ᶠ N : ThickModuleData Y in largeRingFilter Y, ∀ T T', T ≤ T' → (∀ g ∈ N.𝒢, T' - T ≤ k * (T - g)) → N.quo J T' ≤ B * N.quo J T

theorem Grows.add (a : Grows Y k B) (b : Grows Y k' B') (p : 0 < k) (q : 0 < k') : Grows Y (k + k') (B' * B) := fun J gens => by
  filter_upwards [a gens, b gens] with N a b T T' le near
  obtain ⟨x, px, rfl⟩ : ∃ x ≥ 0, T + (k + k') * x = T' := ⟨(T' - T) / (k + k'), div_nonneg (by linarith) (by linarith), by field_simp; ring⟩
  replace near (g m) : x ≤ T - g := le_of_mul_le_mul_left (by linarith [near g m]) (add_pos p q)
  grw [b (T + k * x) _ (by nlinarith) fun g m => by nlinarith [near g m, mul_nonneg q.le (mul_nonneg p.le px)], a T _ (by nlinarith) fun g m => by nlinarith [near g m]]
  simp [mul_assoc]

end

namespace Nice
variable {Y : Geometry R} (h : Nice 𝔾 Y C)
include h

theorem general (n : ℕ) : ∃ θ > (0 : ℚ), ∀ a > (0 : ℚ), ∀ F : Set R, F.Countable → ∃ s ∈ sec R a, ∃ c ∈ consts R, (∀ f ∈ F, Commute s f) ∧
    (∀ t : ℝ, a ≤ θ * t → Y.Γ t ≤ cl Y.toSpace {((a : ℝ), s), (0, c)} t) ∧
      ∀ J, IsGens J → (∀ p ∈ J, p.2 ∈ F) → ∀ b, ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, N.G (N.im c b b) (N.cl J b) ≤ N.quo J b / (n + 1) := by
  obtain ⟨E, units, const, -⟩ := exists_passing (R := R) (Fin (n + 1)) Set.countable_empty
  obtain ⟨θ', pos, gen⟩ := h.exists_general (const 0 0) (by simp [units.mul]) fun z => by have := card_mul_norm units 0; norm_num [z] at this
  obtain ⟨θ, pθ, lt⟩ := exists_rat_btwn pos
  refine ⟨θ, mod_cast pθ, fun a pa F count => ?_⟩
  have pa : (0 : ℝ) < a := mod_cast pa
  obtain ⟨s, ms, c, mc, gen⟩ := gen a pa (by simp)
  have := count.to_subtype
  obtain ⟨fr, l⟩ := exists_frame fun f : F => f.1
  have comm (σ : R) (f) (m : f ∈ F) : Commute (moveHom (copySites fr 0) σ) f := ((l.apply ⟨f, m⟩).of_frame (fresh_apart ..)).comm
  have conj (x y : R) : ∃ u : (consts R)ˣ, moveHom (copySites fr 0) x = u.1 * x * u⁻¹.1 ∧ moveHom (copySites fr 0) y = u.1 * y * u⁻¹.1 :=
    (exists_exchange (copySites fr 0) (Set.toFinite {x, y}).countable).imp fun u e => by
      rw [e x (by simp), e y (by simp)]; simpa [mul_assoc, ← Subring.coe_mul] using ⟨rfl, rfl⟩
  generalize moveHom (A := R) (copySites fr 0) = φ at comm conj
  have keep {c} (m : c ∈ consts R) : φ c ∈ consts R := let ⟨u, e, _⟩ := conj c c; e ▸ mul_mem (mul_mem u.1.2 m) u⁻¹.1.2
  obtain ⟨u, e, e'⟩ := conj s (c * E 0 0)
  have ms' : φ s ∈ sec R a := e ▸ mul_const_mem (const_mul_mem u.1.2 ms) u⁻¹.1.2
  have mc' := keep (mul_mem mc (const 0 0))
  refine ⟨_, ms', _, mc', comm s, fun t l ξ x => ?_, fun J gens sub b => ?_⟩
  · have takes : Takes Y.toSpace 0 u.1 {((a : ℝ), s), (0, c * E 0 0)} {((a : ℝ), φ s), (0, φ (c * E 0 0))} := .of_gens (const_mem u.1.2) fun p m => by
      have : φ p.2 = u.1 * p.2 * u⁻¹.1 ∧ φ p.2 ∈ secs Y.toSpace {((a : ℝ), φ s), (0, φ (c * E 0 0))} p.1 := by
        obtain rfl | rfl := m; exacts [⟨e, mem_ideal_sections (.inl rfl) ms'⟩, ⟨e', mem_ideal_sections (.inr rfl) (const_mem mc')⟩]
      convert ideal_sections_mul (w' := 0 + p.1) this.2 (const_mem u.1.2) using 1
      simp [this.1, mul_assoc, ← Subring.coe_mul]
    simpa only [zero_add, ← mul_smul, ← Subring.coe_mul, u.mul_inv, Subring.coe_one, one_smul] using
      takes.smul (gen t (by nlinarith [pos_of_mul_pos_right (pa.trans_le l) pθ.le]) (Y.const_smul_mem u⁻¹.1.2 x))
  filter_upwards [corner (Y := Y.toSpace) (units.map φ) (keep <| const · ·) gens (fun _ _ p m => comm _ _ (sub p m)) {0} b, ThickModuleData.has (const_mem (keep mc)),
    ThickModuleData.has (const_mem (keep (const 0 0))), ThickModuleData.takes (a := b) (.of_commute gens (const_mem (keep mc)) fun p m => comm c _ (sub p m)) gens gens (add_zero _)] with N l x y t
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, map_mul, ← ThickModuleData.map_im (x.mem (add_zero _)) (y.mem (add_zero _)), N.G.map_left]
  grw [← t]; simpa using l

theorem grows {c : ℝ≥0} (pos : 0 < c) : ∃ θ > 0, Grows Y.toSpace θ (1 + c) := by
  obtain ⟨n, big⟩ := exists_nat_ge c⁻¹
  obtain ⟨θ, pθ, gen⟩ := h.general n
  refine ⟨θ, pθ, fun J gens => eventually_countable_forall.2 fun T => eventually_countable_forall.2 fun T' => eventually_imp_distrib_left.2 fun le => ?_⟩
  obtain rfl | lt := le.eq_or_lt
  · exact .of_forall fun _ _ => le_mul_of_one_le_left' (by simp)
  obtain ⟨s, ms, e, me, comm, onto, small⟩ := gen _ (sub_pos.2 lt) _ (gens.count.image Prod.snd)
  filter_upwards [small J gens (fun p m => ⟨p, m, rfl⟩) T', ThickModuleData.has ms, ThickModuleData.takes (a := T) (b := T') (.of_commute gens ms fun p m => comm _ ⟨p, m, rfl⟩) gens gens,
    ThickModuleData.inside (a := T') (b := T') ((IsGens.single (const_mem me) (zero_mem _)).insert ms (cast_mem _)) (const_mem (one_mem _))] with N small has takes inside near
  have : N.quo J T' ≤ N.quo J T + N.quo J T' / (n + 1) := by
    refine (N.G.mono_left (inside fun g m => (Y.times_one _).trans_le (onto _ ?_))).trans ((ThickModuleData.excess_insert (a := T)).trans (add_le_add (ThickModuleData.im_le_quo has.mem takes) ?_))
    · exact_mod_cast (near g m).trans (by gcongr)
    grw [← insert_empty_eq, ThickModuleData.excess_insert (add_zero _), small, N.G.eq_zero (ThickModuleData.cl_mono J.empty_subset), add_zero]
  lift N.quo J T to ℝ≥0 using ThickModuleData.quo_ne_top with x
  lift N.quo J T' to ℝ≥0 using ThickModuleData.quo_ne_top with y
  rw [← Nat.cast_succ, ← ENNReal.coe_natCast, ← ENNReal.coe_div (by simp)] at this
  replace this : (y : ℝ) ≤ x + y / (n + 1) := mod_cast this
  replace big : (1 : ℝ) ≤ n * c := mod_cast (inv_le_iff_one_le_mul₀ pos).1 big
  suffices (y : ℝ) ≤ (1 + c) * x from mod_cast this
  field_simp at this
  exact le_of_mul_le_mul_left (by nlinarith [x.coe_nonneg]) (pos_of_mul_pos_left (one_pos.trans_le big) c.coe_nonneg)

theorem grows_far (k : ℚ) : ∃ k' ≥ k, ∃ B, Grows Y.toSpace k' B := by
  obtain ⟨θ, pos, grows⟩ := h.grows one_pos
  have (n : ℕ) : ∃ B, Grows Y.toSpace ((n + 1) * θ) B := by
    induction n with
    | zero => exact ⟨_, by simpa using grows⟩
    | succ n i => exact ⟨_, by rw [add_one_mul, Nat.cast_succ]; exact i.choose_spec.add grows (by positivity) pos⟩
  obtain ⟨n, l⟩ := exists_nat_ge (k / θ)
  exact ⟨_, (div_le_iff₀ pos).1 (by linarith), this n⟩

end Nice
end FormsAsCovers.Blur.ModuleRanks.Formula
