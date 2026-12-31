import Gln.GaussianModel.QuaternionForms.Position.Variety.ConeCovering
import Gln.GaussianModel.QuaternionForms.Position.Gradient.FibreProduct

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B R R' κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R'] [NRing B]
  [HasConst B] [Fintype κ] {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S} {P : Profile D} {Γ : Ground Δ}
  {m : Γ.ι → Point c} {V : Vars c d Unit} {y : Pt B} [y.IsAnchored]

theorem Ground.scale {χ β : ℝ → ℝ} (a : Cutoff χ) (b : Cutoff β) (o : ∀ d ∈ tsupport β, Off P d) (z : ∫ τ, χ τ = 0) :
    ∫ z, χ (level z.1) * (β (level z.1 - level z.2) * ker P z.1 z.2 ^ 2) ∂(vol Γ.Cone).prod (vol Γ.Cone) = 0 := by
  by_contra n
  rw [integral_prod _ (.of_integral_ne_zero n)] at n
  let w := Γ.member Γ.nonempty.some
  have this (x : Γ.Cone) : ∫ z, β (level x - level z) * ker P x z ^ 2 ∂vol Γ.Cone = ∫ t, β (-t) * mean (fun z => ker P.adj z w ^ 2) (t + level w) := by
    rw [integral_vol (f := fun z => β (level x - level z) * ker P x z ^ 2) ((continuous_ratio_mul b.continuous o).comp (.prodMk_right x))
      (hasCompactSupport_level (b.compact.comp_homeomorph (.subLeft (level x)))).mul_right, ← integral_add_right_eq_self _ (level x)]
    congr with t
    rw [mean_level_mul fun τ => β (level x - τ), sub_add_cancel_right]
    by_cases h : β (-t) = 0; · simp [h]
    have u := o _ (subset_closure h)
    rw [Ground.mean_sq (by simpa using Off.adj (P := P) (x := 0) (y := t) (by simpa)) w x]
    exact congrArg _ (mean_congr fun z l => by rw [Cylinder.ker_adj (by simpa [l])])
  simp only [integral_const_mul, this] at n
  rw [integral_level_mul continuous_const a] at n
  simp [integral_mul_const, z] at n

theorem exists_side (e : conf y m = Γ.pt) (V' : Vars c d' κ) (i : κ) : ∃ (π : (Δ.variety V).Hom (Δ.variety V')) (b : y.comap π.base = y),
    π.base = .id B ∧ π.line () = i ∧ (∀ a, π.ring (V.var () a) = V'.var i a) ∧
      ∀ x, π.map b x ∈ punctured Δ V y → Γ.Lands x.1 (fun i => V'.old (m i)) (V'.var i) (position Γ m V y (π.map b x)) := by
  obtain ⟨π, b, r, l⟩ := (Δ.isPower V).exists_hom (Δ.isPower V') (.id B) (V.lift V'.alg fun _ => V'.var i) (.punit i) (by simp) (by simp) (by simp [Embedding.punit])
  refine ⟨π, Variety.Hom.comap_eq b y, b, by rw [l]; rfl, by simp [r], fun x h => ?_⟩
  have := (Ground.lands_configuration_var_iff (fun o : Option Γ.ι => o.elim (V.var ()) fun i => V.old (m i)) some none).2 (lands_position e h)
  rwa [Variety.Hom.coe_map, configuration_comap (fun o : Option Γ.ι => o.elim (V'.var i) fun i => V'.old (m i))
    (fun a => by rw [← V.alg_const, r, V.lift_alg, V'.alg_const]) (by rintro (_ | _) <;> simp [r]), Ground.lands_configuration_var_iff] at this

theorem exists_couples (e : conf y m = Γ.pt) {Y : Cut (chosen Γ m V y) (punctured Δ V y)} (G : Y.Gradient) (ω : Y.Ω = (Δ.variety V).Ω y 0)
    (δ : ∀ φ f, Y.Δ φ f = (Δ.variety V).inter y φ (.hess f ::ₘ 0)) (curve : Y.IsCurve) (V' : Vars c d' (Unit ⊕ Unit)) :
    ∃ (H : Set ((Δ.variety V').space y → ℝ≥0∞)) (_ : Boxed H) (p q : _) (W : Cut H (p ⁻¹' punctured Δ V y ∩ q ⁻¹' punctured Δ V y)) (G' : W.Gradient),
      Couples D G (position Γ m V y) G' := by
  have lin := linear e G ω curve
  obtain ⟨π, a, ba, la, ra, left⟩ := exists_side (V := V) e V' (.inl ())
  obtain ⟨σ, b, bb, lb, rb, right⟩ := exists_side (V := V) e V' (.inr ())
  let H := (· ∘ π.map a) '' chosen Γ m V y ∪ (· ∘ σ.map b) '' chosen Γ m V y ∪ greens Δ _ (V'.var (.inl ())) (V'.var (.inr ()))
  have pa : Pulls (π.map a) H (chosen Γ m V y) := ⟨by fun_prop, fun h => .inl (.inl ⟨_, h, rfl⟩)⟩
  have pb : Pulls (σ.map b) H (chosen Γ m V y) := ⟨by fun_prop, fun h => .inl (.inr ⟨_, h, rfl⟩)⟩
  have box : Boxed H := Variety.boxed <| by
    rintro (_ | _)
    · convert pa.mem (.inl rfl) using 2; simp [depthAt_of_hom ra]
    · convert pb.mem (.inl rfl) using 2; simp [depthAt_of_hom rb]
  have one := Pulls.of_subset (chosen_subset Γ m V y)
  have sub : H ⊆ (Δ.variety V').coords y := union_subset (union_subset (image_subset_iff.2 fun _ h => (π.pulls a).mem (one.mem h))
    (image_subset_iff.2 fun _ h => (σ.pulls b).mem (one.mem h))) (image_subset_iff.2 fun P _ => (Δ.coord_var V' P (by simp)).mem)
  have two := Pulls.of_subset sub
  have reg := (pa.isRegion Y.isRegion).inter (pb.isRegion Y.isRegion)
  let l (x) := level (position Γ m V y x)
  have sm : SmoothOn (chosen Γ m V y) l (punctured Δ V y) := fun _ h => smoothAt_log (lin.affine h)
  have up {f : _ → ℝ} {K} (s : SmoothOn (chosen Γ m V y) f K) : SmoothOn ((Δ.variety V).coords y) f K := fun x h => one.smoothAt (s x h)
  have cut : IsCut ((Δ.variety V').coords y) {.sq (l ∘ π.map a - l ∘ σ.map b)} (π.map a ⁻¹' punctured Δ V y ∩ σ.map b ⁻¹' punctured Δ V y) :=
    fun q n x h => Multiset.mem_singleton.1 n ▸ ⟨rfl, two.smoothAt ((pa.smoothAt (sm _ h.1)).sub (pb.smoothAt (sm _ h.2)))⟩
  obtain ⟨W, ω', δ', -⟩ := exists_cut sub reg cut
  obtain ⟨G'⟩ := W.nonempty_gradient ((((countable_chosen ..).image _).union ((countable_chosen ..).image _)).union countable_greens)
  have o : IsRegion ((Δ.variety V).coords y) (punctured Δ V y) := one.isRegion Y.isRegion
  have z : IsCut ((Δ.variety V).coords y) 0 (punctured Δ V y) := by simp [IsCut]
  have f := ((Δ.isPower V).indep (Δ.isPower V) (Δ.isPower V') (π := π) (σ := σ) (by simp [Unique.forall_iff, la, lb]) (fun _ => la ▸ ra) fun _ => lb ▸ rb).isFibreProduct
    (Sum.rec (fun _ => .inl ⟨_, la⟩) fun _ => .inr ⟨_, lb⟩) ba bb a b (by simp) o z o z (show IsRegion _ (_ ∩ _) from two.isRegion reg) cut (up sm) (up sm) rfl le_rfl
  refine ⟨H, box, _, _, W, G', lin, ⟨pa, pb, f.proper, le_rfl, sm, sm, fun t u v w => ?_, fun t u v w => ?_, fun t u v w => ?_⟩, fun {φ g h} k s t => ?_,
    fun {P x} u v off => ?_, Ground.scale⟩
  · simpa only [ω, ω', δ, δ', Variety.cut_Ω, Variety.cut_Δ] using f.left t u (up v) (up w)
  · simpa only [ω, ω', δ, δ', Variety.cut_Ω, Variety.cut_Δ] using f.right t u (up v) (up w)
  · simpa only [ω, ω', Variety.cut_Ω] using f.mixed t u (up v) (up w)
  · rw [ω']
    exact weighted_green (two.isRegion reg) (fun x h => two.affineAt (pa.affineAt (lin.affine h.1))) (fun x h => two.affineAt (pb.affineAt (lin.affine h.2)))
      (fun x h => (lin.tendsto h.2).comp ((pb.comp two).tendsto x)) ⟨k.toIsTest, fun x h => two.smoothAt (k.smooth x h), fun n => two.tendsto _ (k.zero n)⟩ s
      fun x h => two.affineAt (t x h)
  obtain ⟨K, n, s, k⟩ := local_compact_nhds (x := (l (π.map a x), l (σ.map b x))) (((isOpen_off P).preimage continuous_sub).mem_nhds off)
  refine ⟨_, inter_mem (reg x ⟨u, v⟩) (((lin.tendsto u).comp (pa.tendsto x)).prodMk_nhds ((lin.tendsto v).comp (pb.tendsto x)) n),
    (affineOn_gr (H := H) subset_union_right k s fun x h => ⟨(left x h.1.1).good, (right x h.1.2).good, ?_⟩).congr fun x h => ?_⟩
  · rw [(left x h.1.1).level, (right x h.1.2).level]; exact h.2
  · exact (((left x h.1.1).gr (right x h.1.2) (s h.2)).trans (Ground.green_eq ..)).symm

end QuaternionForms.Position
