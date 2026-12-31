import Gln.GaussianModel.Varieties.Fibre.Generic.GraphIdealPower
import Gln.GaussianModel.Varieties.Fibre.Generic.IteratedContraction

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound Contract Module Finsupp

variable {A F R α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]
  [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {S : Blocks} {X : Variety A} {Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y S] [Jets.Base X] {E : Ord X} {G : Ord X →₀ ℝ}
  {s : S.ι → ℕ} {a b d l : ℕ} {y : Λ Y γ} {v : List ℕ}

variable (X a) in
structure Large : Prop where
  positive : 0 < a
  moving₂ (k) : S.moving k
  room : Roomy X a
  cut : ∀ s, (∀ k, 0 < s k) → ∀ E : Ord X, E.Regular s (2 * a) → E.Cut s (2 * a) → ∀ d ≥ 2 * a, (E.omega d).Cut s (2 * a)
  long : ∀ᶠ l in atTop, ∀ w : List ℕ, w.length = l → (∀ d ∈ w, 2 * a ≤ d) → ∃ c, ∀ u, (∀ i, 0 < u i) → ∀ (E : Ord X) M, E.Models a u M →
    (w.foldr (fun d E => E.omega d) E).Summand u (c + a)
  word (w : List ℕ) : (∀ d ∈ w, 2 * a ≤ d) → ∃ c, ∀ u, (∀ i, 0 < u i) → (Ord.ofWord X w).Summand u (c + a)

variable (Y γ s a) in
def cls : (Ord X →₀ ℝ) →ₗ[ℝ] Λ Y γ := linearCombination ℝ fun E => γ.limCl fun i => (volume γ s i ^ E.word.length)⁻¹ • ordAt R Y E (s * S.units (γ.n i)) a

omit [Flat A Qbar] in
theorem Has.cls_eq (h : Has E s a γ y) : cls γ Y s a (single E 1) = y := by rw [cls, linearCombination_single, one_smul, h.lim.limCl_eq]

variable (Y γ s a) in
def Fine (E : Ord X) : Prop := (∃ y : Λ Y γ, Has E s a γ y) ∧ E.Cut s (2 * a) ∧ ∀ d ∈ E.word, 0 < d

variable (X Y γ s a) in
abbrev space : Submodule ℝ (Ord X →₀ ℝ) := supported ℝ ℝ {E | Fine γ Y s a E}

theorem eq_of_supported {ι M : Type} [AddCommGroup M] [Module ℝ M] (f g : (ι →₀ ℝ) →ₗ[ℝ] M) {s G} (m : G ∈ supported ℝ ℝ s) (h : ∀ E ∈ s, f (single E 1) = g (single E 1)) : f G = g G :=
  LinearMap.eqOn_span (Set.forall_mem_image.2 h) ((supported_eq_span_single ..).le m)

variable (X) in
abbrev omega (d : ℕ) : End ℝ (Ord X →₀ ℝ) := lmapDomain ℝ ℝ (·.omega d)

omit [Algebra A Qbar] [Flat A Qbar] in
theorem prod_omega (r) : (v.map (omega X)).prod (single E r) = single (v.foldr (fun d E => E.omega d) E) r := by induction v <;> simp [*]

omit [Algebra A Qbar] [Flat A Qbar] in
theorem act_eq (D) : Ord.act D = words (omega X) D := Finsupp.sum_congr fun _ _ => congrArg (D _ • ·) (lhom_ext (by simp [prod_omega]))

variable (S) in
abbrev κ : ℝ := ∏ k, (S.factor k).d.factorial

namespace Large
variable (L : Large X a) (pos : ∀ k, 0 < s k)
include L pos

theorem fine_unit : Fine γ Y s a (.unit X) := ⟨⟨_, has_unit L.moving₂ pos L.room⟩, cut_unit, List.forall_mem_nil _⟩

theorem fine_word (h : Fine γ Y s a E) (l : ∀ d ∈ v, 2 * a ≤ d) : Fine γ Y s a (v.foldr (fun d E => E.omega d) E) :=
  List.foldrRecOn v _ h fun _ ⟨⟨_, h⟩, c, k⟩ d m => ⟨⟨_, h.omega L.moving₂ pos L.room (l d m)⟩, L.cut s pos _ (regular_of_models h.models (by omega)) c d (l d m),
    List.forall_mem_cons.2 ⟨(Nat.mul_pos two_pos L.positive).trans_le (l d m), k⟩⟩

theorem hilbert (m : G ∈ space γ X Y s a) (l : a ≤ d) :
    linearCombination ℝ (fun E : Ord X => E.hilbert (γ.filter.map γ.n) s d) G = Λ.chi (cls γ Y s a G * unitLineBundle Y s γ d) / S.vol (s ·) :=
  eq_of_supported _ (.mulRight ℝ _ ∘ₗ Λ.chi.toLinearMap ∘ₗ .mulRight ℝ _ ∘ₗ cls γ Y s a) m fun E ⟨⟨_, h⟩, _⟩ => by simp [h.cls_eq, h.hilbert L.moving₂ pos l, mul_comm, div_eq_mul_inv]

theorem jet_mem (m : G ∈ space γ X Y s a) (l : 2 * a ≤ d) : Ord.jet (γ.filter.map γ.n) s d G ∈ space γ X Y s a :=
  (supported_eq_span_single ..).trans_le (Submodule.span_le (p := .comap (Ord.jet _ s d) (space γ X Y s a)) |>.2 <| Set.image_subset_iff.2 fun E h =>
    Submodule.smul_mem (space ..) _ <| Set.mem_of_eq_of_mem ((linearCombination_single ..).trans (one_smul ..)) <|
      sub_mem (Submodule.smul_mem _ _ (single_mem_supported ℝ 1 (L.fine_unit pos))) (single_mem_supported ℝ 1 (L.fine_word pos (v := [d]) h (by simpa)))) m

theorem cls_jet (m : G ∈ space γ X Y s a) (l : 2 * a ≤ d) : cls γ Y s a (Ord.jet (γ.filter.map γ.n) s d G) = cls γ Y s a G * (unitLineBundle Y s γ d * κ S • jetClass Y γ s) :=
  eq_of_supported (cls γ Y s a ∘ₗ Ord.jet _ s d) (.mulRight ℝ _ ∘ₗ cls γ Y s a) m fun E ⟨⟨_, h⟩, _⟩ => by
    simp [-smul_single, Ord.jet, h.cls_eq, (has_unit (γ := γ) (Y := Y) L.moving₂ pos L.room).cls_eq, (h.omega L.moving₂ pos L.room l).cls_eq, mul_left_comm, κ]

variable (Y γ s b) in
abbrev _root_.GaussianVarieties.Fibre.Generic.Counts (a d : ℕ) (G : Ord X →₀ ℝ) : Prop := ∀ {α : Type} [Fintype α] {W : Problem S F α}, γ.IsCycle (stretch (s ·) W) →
  (∀ b ≥ d, γ.defectAt s W b = 0) → linearCombination ℝ (fun E : Ord X => E.generic s γ W b) G = Λ.chi (cls γ Y s a G * (unitLineBundle Y s γ b * γ.cl Y (stretch (s ·) W))) / S.vol (s ·)

theorem counts (m : G ∈ supported ℝ ℝ {E | Fine γ Y s a E ∧ ∃ c, (∀ n > 0, E.Summand (n • s) (c + a)) ∧ d + (S.width + 2) * (c + a + 2) ≤ b}) : Counts γ Y s b a d G :=
  fun cyc reg => eq_of_supported _ (.mulRight ℝ _ ∘ₗ Λ.chi.toLinearMap ∘ₗ .mulRight ℝ _ ∘ₗ cls γ Y s a) m fun E ⟨⟨⟨y, h⟩, _⟩, _, k, l⟩ => by
    simp [h.cls_eq, h.generic L.moving₂ pos L.room k le_add_self cyc reg l, mul_assoc, mul_left_comm y, div_eq_mul_inv]

omit pos in
theorem eventually_word (l : ∀ d ∈ v, 2 * a ≤ d) (d) : ∀ᶠ b in atTop, Counts γ Y 1 b a d (single (.ofWord X v) 1) :=
  have ⟨c, h⟩ := L.word v l
  (eventually_ge_atTop _).mono fun _ k => L.counts (fun _ => one_pos)
    (single_mem_supported ℝ 1 ⟨L.fine_word (fun _ => one_pos) (L.fine_unit fun _ => one_pos) l, c, fun _ p => h _ fun _ => mul_pos p one_pos, k⟩)

omit pos in
theorem eventually_long (d) : ∀ᶠ l in atTop, ∀ Θ ∈ supported ℝ ℝ {w : List ℕ | w.length = l ∧ ∀ d ∈ w, 2 * a ≤ d}, ∀ᶠ b in atTop, ∀ s, (∀ k, 0 < s k) →
    ∀ G ∈ space γ X Y s a, Counts γ Y s b a d (Ord.act Θ G) := L.long.mono fun l h Θ m => by
  choose! c h using fun w (k : w ∈ Θ.support) => h w (m k).1 (m k).2
  filter_upwards [Θ.support.eventually_all.2 fun w _ => eventually_ge_atTop (d + (S.width + 2) * (c w + a + 2))] with b big s pos G g
  refine L.counts pos ?_
  rw [Ord.act, Finsupp.sum, LinearMap.sum_apply]
  exact sum_mem fun w k => Submodule.smul_mem _ _ <| supported_comap_lmapDomain ℝ ℝ _ _ fun E o => ⟨L.fine_word pos (g o) (m k).2, c w,
    fun n p => h w k _ (fun k => mul_pos p (pos k)) E _ ((g o).1.choose_spec.models n p).choose_spec, big w k⟩

end Large

set_option backward.isDefEq.respectTransparency false in
open TensorProduct in
theorem Has.generic_empty (h : Has E s a γ y) (mov : ∀ k, S.moving k) (pos : ∀ k, 0 < s k) (l : a ≤ b) :
    E.generic s γ (∅ : Problem S F Unit) b = Λ.chi (y * unitLineBundle Y s γ b) / S.vol (s ·) := by
  refine congrArg (· / _) (Tendsto.limUnder_eq (tendsto_const_nhds.congr fun t => .symm <| Tendsto.limUnder_eq <| (h.lim.mul (limCl_twist_beam Y s γ b)).chi.congr fun i => congrArg (· / _) ?_))
  obtain ⟨⟨b, rfl⟩, M, ν, m⟩ := And.intro (Nat.exists_eq_add_of_le' l) (h.models _ (γ.pos i))
  beta_reduce
  rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_eq_div, volume, units_eq mov, t.eq_empty_of_isEmpty, ClassSpace.mul_twist, mul_one, image_sections (Y := Y)]
  refine congrArg (· / _) (.trans ?_ ((rdim_span_tmul_eq_finrank (R := R) (sections Y (γ.n i • s) (b + a) (E.set _)) fun _ => sections_mem).symm.trans
    (realModuleDim_congr (Submodule.equivMapOfInjective ((LinearMap.const (ι := Unit)).compLeft _) (fun _ _ e => funext fun i => congr($e i ())) _ ≪≫ₗ .ofEq _ _ ?_))))
  · obtain ⟨μ, inj, k⟩ := m.exists_extend Y
    have := m.nice.finite
    rw [← k, ← (Submodule.equivMapOfInjective (μ.hom.restrictScalars Qbar) inj _).finrank_eq, add_smul, ← ClassSpace.twist_twist, ← lift_eq ⟨ν, m⟩ fun k => mul_pos (γ.pos i) (pos k),
      ClassSpace.twist_ord, ClassSpace.chi_ord .of_finite, Variety.Mod.euler_twist, zero_add, ← e.change_unit e', ← map_nsmul, ((extension Y M).good (m.nice.at (e.smul_mem_cone ..))).euler]; rfl
  refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 fun f m p _ => Problem.mem_sol.2 ⟨fun _ => ?_, by simp [Problem.map]⟩)))
    (le_iInf fun _ => Submodule.map_le_iff_le_comap.2 fun _ => id)) fun v m => ⟨_, (Submodule.mem_iInf _).1 m.2 (), rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem _ ((Class.map_toRing _).le ⟨_, Y.O.mem_of_eq (sections_mem m p) (map_nsmul ..).symm, rfl⟩)

end GaussianVarieties.Fibre.Generic
