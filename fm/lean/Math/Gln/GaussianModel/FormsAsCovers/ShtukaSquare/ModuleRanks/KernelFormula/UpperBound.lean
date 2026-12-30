import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Macaulay
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Presentation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula.System
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal NNReal
variable {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Preorder ℒ] {X : Set (ℝ × R)} {T δ C : ℝ} {a D k : ℚ} {u τ : R}
  {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)} {Y : Geometry R} {S : System I Y.toSpace} (h : Nice 𝔾 Y C)
  (spans : S.Spans u T) (gens : IsGens X) (takes : Takes Y.toSpace S.w u X S.B)
include h spans gens takes

theorem Spans.step {l} {b : Ω l → R} (mτ : τ ∈ sec R δ) (mb : ∀ c, b c ∈ sec R δ) (null : u * τ - ∑ c, S.a l c * b c ∈ secs Y.toSpace S.B (S.w + δ)) (e : a + δ = D) :
    ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ N.𝒢, T ≤ D - g) →
      N.quo ∅ D + ∑ c, N.quo (I l c) D ≤ N.quo ∅ a + N.quo X D + 2 * (N.m * ∑ g ∈ N.𝒢, Y.G (Y.Γ (D - g)) (Y.im τ (a - g))) := by
  let J (Z) (ω : Option (Ω l)) := ω.elim Z (I l)
  let p (ω : Option (Ω l)) := ω.elim τ b
  let W (Z) (g : ℚ) := (Y.Γ (a - g)).map (column _ _ p) ⊔ .pi .univ fun ω => cl Y.toSpace (J Z ω) (D - g)
  have one := IsGens.single (const_mem (one_mem (consts R))) (zero_mem _)
  have gJ {Z} (z : IsGens Z) : ∀ ω, IsGens (J Z ω) := Option.rec z (S.emb l).src
  have key {Z ζ} {g : ℚ} {ξ : Option (Ω l) → Y.Amb} (z : ζ ∈ Y.Γ (a - g)) (x : ∀ c : Ω l, ξ c ∈ Y.Γ (D - g))
      (k : ∑ c, S.a l c • ξ c - u • τ • ζ ∈ cl Y.toSpace S.B (S.w + (D - g))) (i : ξ none - τ • ζ ∈ cl Y.toSpace Z (D - g)) : ξ ∈ W Z g := by
    refine mem_sup.2 ⟨_, ⟨ζ, z, rfl⟩, _, fun ω _ => ω.rec i ((S.emb l).inj (ξ := fun c => ξ c - b c • ζ) (sub_mem (cast_mem D) (cast_mem g))
      (fun c => sub_mem (x c) (sec_smul (mb c) z)) ?_), add_sub_cancel ..⟩
    simpa [smul_sub, sub_smul, Finset.sum_smul, mul_smul] using add_mem k (idealSections_smul (D := S.w + (D - g)) null z)
  have onto (g : ℚ) (le : T ≤ D - g) : Y.G (.pi .univ fun _ => Y.ideal {(0, 1)} (D - g)) (W {(0, 1)} g) ≤ Y.G (Y.Γ (D - g)) (Y.im τ (a - g)) := by
    have all : Y.ideal {(0, 1)} (D - g) = Y.Γ (D - g) := by simp [ideal_eq]
    rw [all]
    refine (Y.G.anti_right (Y' := (Submodule.pi .univ fun _ => Y.Γ (D - g)) ⊓ (Y.times u (Y.im τ (a - g)) ⊔ Y.ideal S.B (S.w + (D - g))).comap
      (dot Y.toSpace (S.a l) ∘ₗ .funLeft _ _ some)) fun ξ m => ?_).trans ?_
    · obtain ⟨_, ⟨_, ⟨ζ, z, rfl⟩, rfl⟩, η, y, eq⟩ := mem_sup.1 m.2
      refine key z (m.1 · trivial) (by simpa [eq_sub_of_add_eq' eq, cl] using Y.G.le_closure _ y) (Y.G.le_closure _ (all.ge (sub_mem (m.1 _ trivial) (sec_smul mτ z))))
    rw [Y.G.self_inf, ← Y.G.map_left]
    refine (Y.G.mono_left (X' := cl Y.toSpace (insert (S.w, u) S.B) (S.w + (D - g))) (map_le_iff_le_comap.2 fun ξ m => ?_)).trans ?_
    · simpa using sum_mem fun c _ => spans.im_le h le (S.a_mem l c) ⟨_, m c trivial, rfl⟩
    grw [cl, Y.G.closure_left, ideal_insert, Y.G.sup_sup, Y.G.self, add_zero]; exact Y.G.map_le ..
  have kills (g : ℚ) : Y.G (.pi .univ fun ω => Y.ideal (J X ω) (D - g)) (W ∅ g) ≤ Y.G (Y.Γ (D - g)) (Y.im τ (a - g)) := by
    refine (Y.G.anti_right (Y' := (Submodule.pi .univ fun ω => Y.ideal (J X ω) (D - g)) ⊓ (Y.im τ (a - g)).comap (.proj none)) ?_).trans ?_
    · rintro ξ ⟨m, ζ, z, eq : τ • ζ = ξ none⟩
      exact key z (fun c => Y.ideal_le ((S.emb l).src c).mem _ (m c trivial)) (sub_mem (sum_mem fun c _ => ((S.emb l).takes c).smul (Y.G.le_closure _ (m c trivial)))
        (eq ▸ takes.smul (Y.G.le_closure _ (m none trivial)))) (by simp [eq])
    rw [Y.G.self_inf, ← Y.G.map_left]
    exact Y.G.mono_left (map_le_iff_le_comap.2 fun ξ m => Y.ideal_le gens.mem _ (m none trivial))
  filter_upwards [eventually_all.2 (ThickModuleData.knows <| gJ one ·), eventually_all.2 (ThickModuleData.knows <| gJ gens ·), eventually_all.2 (ThickModuleData.knows <| gJ .empty ·),
    eventually_all.2 fun ω => ThickModuleData.has (show p ω ∈ sec R δ from ω.rec mτ mb)] with N k₁ k₂ k₃ has le
  have a₁ := (ThickModuleData.columns (fun _ => k₁ none) k₁ (has · |>.mem e)).trans (mul_le_mul_right (Finset.sum_le_sum fun g m => onto g (le g m)) _)
  have a₂ := (ThickModuleData.columns k₂ k₃ (has · |>.mem e)).trans (mul_le_mul_right (Finset.sum_le_sum fun g _ => kills g) _)
  let P (Z) : Submodule N.Λ _ := .pi .univ fun ω => N.cl (J Z ω) D
  have a₃ : N.G ((N.M.top a).map (.pi fun ω => N.M.act a D (p ω))) (P ∅) ≤ N.quo ∅ a := by
    rw [ThickModuleData.quo_empty, SubquotientModule₂.len, SubquotientModule₂.part, N.G.map_left, N.G.map_left]
    exact N.G.anti_right fun ξ x ω _ => ThickModuleData.bot_le_cl (by simpa [N.thick.act_one ((has ω).mem e)] using N.thick.bot ((has ω).mem e) _ x)
  have all (Z) : N.G (N.cl {(0, 1)} D) (N.cl Z D) = N.quo Z D := le_antisymm (by
    grw [← insert_empty_eq, ThickModuleData.excess_insert (add_zero _), N.G.eq_zero (ThickModuleData.cl_mono Z.empty_subset), add_zero]; rfl) (N.G.mono_left (ThickModuleData.im_le rfl (add_zero _)))
  generalize (N.M.top a).map (.pi fun ω => N.M.act a D (p ω)) = U, N.m * ∑ g ∈ N.𝒢, Y.G (Y.Γ (D - g)) (Y.im τ (a - g)) = ε at a₁ a₂ a₃
  have a₄ : N.G (P {(0, 1)}) (P X) = N.quo X D := by simp [P, J, all]
  have := (N.G.triangle _ _ (P ∅)).trans <| add_le_add a₁ <| (N.G.sup_left ..).trans_le <| add_le_add a₃ <| (N.G.triangle ..).trans (add_le_add a₄.le a₂)
  convert this using 1
  · simp [P, J, all]
  · ring

theorem Spans.upper [Countable ℒ] {B} (grows : Grows Y.toSpace k B) (pk : 0 ≤ k) (lt : a < D) : ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ N.𝒢, T ≤ a - g ∧ D - a ≤ k * (a - g)) →
    ∀ ε > 0, ∀ᶠ l in atTop, ∑ c, N.quo (I l c) D ≤ B * (B * N.quo X a) + ε := by
  choose τ mem rank late using fun n : ℕ => decompose h spans.mem (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨z, full⟩ := h.exists_inverse mem rank
  have step (n : ℕ) (l) (t : ℚ) : ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _,
      (∃ b : Ω l → R, (∀ c, b c ∈ sec R (1 / (n + 1))) ∧ u * τ n - ∑ c, S.a l c * b c ∈ secs Y.toSpace S.B (S.w + 1 / (n + 1))) → _ :=
    eventually_imp_distrib_left.2 fun ⟨_, m, null⟩ => spans.step h gens takes (a := t - 1 / (n + 1)) (D := t) (mem n) m null (by simp)
  simp only [← eventually_countable_forall] at step
  filter_upwards [step, grows .empty, grows gens, eventually_countable_forall.2 fun l => eventually_all.2 fun c => grows ((S.emb l).src c)] with N step g₀ gX gI low ε pos
  have near {s t} (x : a ≤ s) (y : t ≤ D) (g) (m : g ∈ N.𝒢) : t - s ≤ k * (s - g) := by nlinarith [(low g m).2]
  obtain ⟨η, pη, small⟩ := ENNReal.exists_pos_mul_lt (a := 2 * B) (by finiteness) pos.ne'
  obtain ⟨t, max⟩ : ∃ t : Set.Ioc a D, ⨆ s : Set.Ioc a D, N.quo ∅ s < N.quo ∅ t + η := by
    have := Set.nonempty_Ioc_subtype lt
    rw [← lt_iSup_iff, ← ENNReal.iSup_add]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ThickModuleData.quo_ne_top) (iSup_le fun s => g₀ a s s.2.1.le (near le_rfl s.2.2))) pη.ne'
  have lim := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := N.m) (tendsto_finsetSum N.𝒢 fun g _ =>
    (full (t.1 - g)).mono (X' := fun n => Y.im (τ n) ((t.1 - 1 / (n + 1) : ℚ) - g)) fun n ξ m => ⟨z n • ξ, by simpa [sub_right_comm] using m.1, m.2⟩) (by simp)) (by simp)
  obtain ⟨n, error, room⟩ := ((lim.eventually_le_const (u := η) (by simpa)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ)).eventually_lt_const (sub_pos.2 t.2.1))).exists
  refine (late n).mono fun l m => ?_
  have := step n l t m fun g m => (low g m).1.trans (by gcongr; exact t.2.1.le)
  grw [error, (le_iSup (fun s : Set.Ioc a D => N.quo ∅ s) ⟨t - 1 / (n + 1), by linarith, (sub_le_self _ (by positivity)).trans t.2.2⟩).trans max.le, add_assoc, add_assoc,
    ENNReal.add_le_add_iff_left ThickModuleData.quo_ne_top, gX a t t.2.1.le (near le_rfl t.2.2)] at this
  grw [Finset.sum_le_sum fun c _ => gI l c t D t.2.2 (near t.2.1.le le_rfl), ← Finset.mul_sum, this, ← small]
  exact le_of_eq (by ring)

end FormsAsCovers.Blur.ModuleRanks.Formula.System
