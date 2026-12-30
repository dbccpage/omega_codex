import Gln.GaussianModel.MaassForms.Lamination.Tree.ModularCurvePoints
import Gln.GaussianModel.MaassForms.Lamination.Tree.FixedPoints
import Gln.GaussianModel.MaassForms.Adelic.CuspVolume
import Gln.GaussianModel.MaassForms.Curve.Divisor
noncomputable section
namespace Maass.Lamination
open Adelic Set Filter Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : InvariantVertexPoints ℓ}

instance locallyFree_group : LocallyFree (𝔾 ℓ) (G ℓ) := ⟨.of_forall fun g x h => by simpa using h⟩

theorem Tree.exists_pt_above (x : Z.Pt) : ∃ p g, ∃ z : Z, z.1 ∈ above ℓ p ∧ pt g z = x := by
  obtain ⟨g, z, rfl⟩ := exists_pt x
  obtain ⟨p, γ, h⟩ := exists_smul_mem_above.2 (Z.vertex z.2)
  exact ⟨p, g * rat γ⁻¹, γ • z, h, by rw [pt_mul, inv_smul_smul]⟩

theorem Tree.smul_pt_eq {u g g' : G ℓ} {y x : Z} : u • pt g' x = pt g y ↔ ∃ γ, γ • x = y ∧ g * rat γ * g'⁻¹ = u := by
  rw [smul_pt, eq_comm, pt_eq_pt]; simp only [mul_inv_eq_iff_eq_mul]; grind

theorem Tree.mem_K_of_smul {p q} {γ : RationalGLUnitDet ℓ} {x y : Z} (h : x.1 ∈ above ℓ p) (k : y.1 ∈ above ℓ q) (e : γ • x = y) : p = q ∧ γ ∈ K ℓ p :=
  (smul_mem_above h).1 (by subst e; exact k)

theorem Tree.finite_Γv {C : Set (G ℓ)} (c : IsCompact C) (n g g') : {γ ∈ Γv ℓ n | g * γ * g'⁻¹ ∈ C}.Finite := ((card_le_alt c n).choose_spec g g').1

theorem InvariantVertexPoints.locallyFree (Z : InvariantVertexPoints ℓ) : LocallyFree (𝔾 ℓ) Z.Pt := ⟨eventually_ratio.mono fun u h x e => by
  obtain ⟨p, g, z, m, rfl⟩ := Tree.exists_pt_above x
  obtain ⟨γ, k, rfl⟩ := Tree.smul_pt_eq.1 e
  simp [rat_eq_one_of_ratio (InvariantVertexPoints.mem_𝔥 z) (congrArg Subtype.val k) (h g γ (norm_ratio_le (γ := 1) (by simpa using (Tree.mem_K_of_smul m m k).2)) rfl)]⟩

theorem Tree.alt_le_mul_Γv {C : Set (G ℓ)} (c : IsCompact C) (p : Bool) : ∃ Y, ∀ g ∈ C, ∀ γ ∈ Γv ℓ p.toInt, alt (g * γ) ≤ Y := by
  obtain ⟨Y, h⟩ := (c.mul (finite_range fun e => rat (turn p e)).isCompact).bddAbove_image continuous_alt.continuousOn
  refine ⟨Y, fun g m γ k => ?_⟩
  obtain ⟨e, k, -⟩ := existsUnique_adjacentEdgeMatrix k
  exact h ⟨_, mul_mem_mul m (mem_range_self e), by rw [← alt_mul _ (Γe_le false k)]; simp [turn, mul_assoc]⟩

theorem Tree.exists_lt_alt (Y : ℝ) : ∃ g : G ℓ, Y < alt g := by
  obtain ⟨r, e⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ) UpperHalfPlane.I ⟨⟨0, max 1 (Y + 1)⟩, by simp⟩
  exact ⟨1 * real r⁻¹, by rw [alt_real (one_mem _)] <;> simp [e, UpperHalfPlane.im]⟩

theorem InvariantVertexPoints.isPoints (Z : InvariantVertexPoints ℓ) : Points (𝔾 ℓ) Z.Pt where
  toLocallyFree := Z.locallyFree
  nonempty := Z.nonempty.to_subtype.map (pt 1)
  unbounded x h := by
    have := Z.locallyFree
    obtain ⟨p, g, z, m, rfl⟩ := Tree.exists_pt_above x
    obtain ⟨C, c, l⟩ := exists_compact_of_far h (pt 1 z)
    obtain ⟨Y, b⟩ := Tree.alt_le_mul_Γv c p
    obtain ⟨u, a⟩ := Tree.exists_lt_alt (ℓ := ℓ) Y
    obtain ⟨v, k, e⟩ := l (a := pt u z) ⟨⟨u, by simp⟩, not_not.2 ⟨u * g⁻¹, by simp⟩⟩
    obtain ⟨γ, rfl, s⟩ := pt_eq_pt.1 e
    exact a.not_ge (b _ (by simpa) _ (rat_mem_Γv.2 (Tree.mem_K_of_smul m m s.symm).2))

instance InvariantVertexPoints.points (Z : InvariantVertexPoints ℓ) : Points (𝔾 ℓ) Z.Pt := Z.isPoints

theorem alt_le_of_fixed {C : Set (G ℓ)} (c : IsCompact C) :
    ∃ Y, ∀ p g, ∀ γ ∈ K ℓ p, g * rat γ * g⁻¹ ∈ C → ¬IsSquare (γ.1.1.trace ^ 2 - 4 * γ.1.1.det) → alt g ≤ Y := by
  obtain ⟨Y, h⟩ := isSquare_of_alt c
  refine ⟨Y * ℓ ^ 1, fun p g γ m k n => le_of_not_gt fun l => n (h g γ 1 k ?_ l)⟩
  obtain ⟨a, b, c, d⟩ := Tree.mem_K.1 m
  have l := (one_lt_ell (ℓ := ℓ)).le
  simp only [← norm_ratCast, Fin.forall_fin_two, pow_one]
  exact ⟨⟨a.trans l, b.trans (by cases p <;> simp [l])⟩, ((le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ l)).trans c).trans l, d.trans l⟩

theorem eventually_free {C : Set (G ℓ)} (c : IsCompact C) : ∀ᶠ x in far (𝔾 ℓ) Z.Pt, ∀ u ∈ C, u • x = x → u = 1 := by
  obtain ⟨Y, h⟩ := alt_le_of_fixed c
  obtain ⟨D, d, k⟩ := exists_compact_alt (ℓ := ℓ) Y
  have f (t : G ℓ) : {z : Z | ∃ γ, rat γ = t ∧ t ≠ 1 ∧ γ • z = z}.Finite := not_infinite.1 fun i => by
    obtain ⟨-, γ, rfl, n, -⟩ := i.nonempty
    exact i (((finite_fixed n).preimage Subtype.val_injective.injOn).subset fun z ⟨δ, a, _, b⟩ =>
      ⟨InvariantVertexPoints.mem_𝔥 z, (smul_eq_of_rat_eq a.symm _).trans (congrArg Subtype.val b)⟩)
  refine ⟨D, _, d, (finite_iUnion fun p : Bool => (Tree.finite_Γv ((d.inv.mul c).mul d) p.toInt 1 1).biUnion fun t _ => f t).image (pt 1), fun x n => ?_⟩
  obtain ⟨u, m, e, n⟩ : ∃ u ∈ C, u • x = x ∧ u ≠ 1 := by simpa using n
  obtain ⟨p, g, z, a, rfl⟩ := Tree.exists_pt_above x
  obtain ⟨γ, s, rfl⟩ := Tree.smul_pt_eq.1 e
  have v := (Tree.mem_K_of_smul a a s).2
  replace n : rat γ ≠ 1 := by simpa using n
  obtain ⟨_, w, k⟩ := k g (h p g γ v m (mt (rat_eq_one_of_isSquare (InvariantVertexPoints.mem_𝔥 z) (congrArg Subtype.val s)) n))
  obtain ⟨δ, o, rfl⟩ := Γe_le p w
  refine ⟨_, k, _, ⟨δ⁻¹ • z, mem_iUnion.2 ⟨p, mem_iUnion₂.2 ⟨rat (δ⁻¹ * γ * δ), ⟨rat_mem_Γv.2 (mul_mem (mul_mem (inv_mem o) v) o), ?_⟩, _, rfl, ?_, ?_⟩⟩, rfl⟩, ?_⟩
  · simpa [mul_assoc] using mul_mem_mul (mul_mem_mul (inv_mem_inv.2 k) m) k
  · simpa [mul_assoc, inv_mul_eq_one]
  · simp [mul_smul, s]
  · simp [pt_mul]

theorem InvariantVertexPoints.faithful (Z : InvariantVertexPoints ℓ) : FaithfulSMul (G ℓ) Z.Pt := faithfulSMul_iff.2 fun u h =>
  let ⟨x, k⟩ := (eventually_free (Z := Z) (isCompact_singleton (x := u))).exists
  k u rfl (h x)

def kern (Λ : Subgroup (G ℓ)) (φ : G ℓ → ℝ) (g g' : G ℓ) : ℝ := ∑ᶠ γ ∈ (Λ : Set (G ℓ)), φ (g * γ * g'⁻¹)

def flat (E : Divisor (𝔾 ℓ) Z.Pt) (p : Bool) (g : G ℓ) : ℝ := ∑ᶠ z ∈ {z : Z | z.1 ∈ above ℓ p}, E (pt g z)

theorem finite_above (E : Divisor (𝔾 ℓ) Z.Pt) (p) {C : Set (G ℓ)} (c : IsCompact C) :
    {z : Z | z.1 ∈ above ℓ p ∧ ∃ g ∈ C, E (pt g z) ≠ 0}.Finite := by
  obtain ⟨D, F, d, f, h⟩ := E.eventually_zero
  have k (x : Z.Pt) : {z : Z | z.1 ∈ above ℓ p ∧ ∃ g ∈ C, ∃ u ∈ D, u • x = pt g z}.Finite := by
    obtain ⟨q, g', x, a, rfl⟩ := Tree.exists_pt_above x
    refine ((Tree.finite_Γv (c.inv.mul d) q.toInt 1 g').image (Function.invFun rat · • x)).subset fun z ⟨b, g, m, u, k, e⟩ => ?_
    obtain ⟨γ, rfl, rfl⟩ := Tree.smul_pt_eq.1 e
    exact ⟨rat γ, ⟨rat_mem_Γv.2 (Tree.mem_K_of_smul a b rfl).2, by simpa [mul_assoc] using mul_mem_mul (inv_mem_inv.2 m) k⟩,
      Subtype.ext (smul_eq_of_rat_eq (Function.invFun_eq ⟨γ, rfl⟩) _)⟩
  exact (f.biUnion fun x _ => k x).subset fun z ⟨a, g, m, n⟩ => let ⟨u, k, _, l, e⟩ := h n; mem_biUnion l ⟨a, g, m, u, k, e⟩

theorem Tree.finite_flat (E : Divisor (𝔾 ℓ) Z.Pt) (p g) : ({z : Z | z.1 ∈ above ℓ p} ∩ Function.support fun z => E (pt g z)).Finite :=
  (finite_above E p isCompact_singleton).subset fun _ m => ⟨m.1, g, rfl, m.2⟩

theorem Tree.finite_kern (ψ : Profile (𝔾 ℓ)) (n) (g g' : G ℓ) : ((Γv ℓ n : Set (G ℓ)) ∩ Function.support fun γ => ψ (g * γ * g'⁻¹)).Finite :=
  (finite_Γv ψ.hasCompactSupport n g g').subset fun _ m => ⟨m.1, subset_tsupport _ m.2⟩

theorem Tree.flat_about (ψ : Profile (𝔾 ℓ)) {q} {x : Z} (h : x.1 ∈ above ℓ q) (p g) :
    flat (ψ.about (pt 1 x)) p g = if q = p then kern (Γv ℓ q.toInt) ψ g 1 else 0 := by
  classical
  have f := finite_kern ψ q.toInt g 1
  have e (z : Z) (m : z ∈ {z : Z | z.1 ∈ above ℓ p}) :
      ψ.about (pt 1 x) (pt g z) = ∑ t ∈ f.toFinset with Function.invFun rat t • x = z, ψ (g * t * 1⁻¹) := by
    have i (γ : RationalGLUnitDet ℓ) : Function.invFun rat (rat γ) • x = γ • x := Subtype.ext (smul_eq_of_rat_eq (Function.invFun_eq ⟨γ, rfl⟩) _)
    rw [show pt g z = g • pt 1 z by simp, Divisor.about_apply, Divisor.finsum_smul_eq (G := 𝔾 ℓ)]
    refine (finsum_cond_eq_sum_of_cond_iff _ fun {t} n => ?_).trans (Finset.sum_congr rfl (by simp))
    rw [smul_pt_eq, Finset.mem_filter, f.mem_toFinset]
    constructor
    · rintro ⟨γ, e, k⟩
      obtain rfl : rat γ = t := by simpa using k
      exact ⟨⟨rat_mem_Γv.2 (mem_K_of_smul h m e).2, by simpa⟩, (i γ).trans e⟩
    · rintro ⟨⟨⟨γ, -, rfl⟩, -⟩, e⟩
      exact ⟨γ, (i γ).symm.trans e, by simp⟩
  have a (t) (m : t ∈ f.toFinset) : (Function.invFun rat t • x).1 ∈ above ℓ p ↔ q = p := by
    obtain ⟨⟨γ, k, rfl⟩, -⟩ := f.mem_toFinset.1 m
    exact (smul_mem_above h).trans (and_iff_left ((mem_K_congr (Function.invFun_eq ⟨γ, rfl⟩)).2 k))
  rw [flat, finsum_mem_congr rfl e, kern, finsum_mem_eq_sum _ f]
  split_ifs with k
  · rw [← finsum_sum_filter (Function.invFun rat · • x) f.toFinset, finsum_mem_def, indicator_eq_self.2 fun z n => ?_]
    obtain ⟨t, m⟩ := Finset.nonempty_of_sum_ne_zero n
    obtain ⟨l, rfl⟩ := Finset.mem_filter.1 m
    exact (a t l).2 k
  · refine finsum_mem_of_eqOn_zero fun z n => Finset.sum_eq_zero fun t m => ?_
    obtain ⟨l, rfl⟩ := Finset.mem_filter.1 m
    exact (k ((a t l).1 n)).elim

theorem exists_flat (E : Divisor (𝔾 ℓ) Z.Pt) :
    ∃ χ : Bool → Profile (𝔾 ℓ), ∑ p, (χ p).mass = E.mass ∧ ∀ p g, flat E p g = kern (Γv ℓ p.toInt) (χ p) g 1 := by
  obtain ⟨n, α, x, -, rfl⟩ := E.exists_cells univ_mem
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => exact ⟨0, by simp [flat, kern]⟩
  | cons i s _ ih =>
    obtain ⟨χ, m, h⟩ := ih
    obtain ⟨q, u, z, a, e⟩ := Tree.exists_pt_above (x i)
    rw [Finset.sum_cons, ← e, show pt u z = u • pt 1 z by simp, ← Divisor.about_about]
    refine ⟨fun p => (if q = p then (α i).about u else 0) + χ p, ?_, fun p g => ?_⟩
    · simp only [Divisor.mass_add, Finset.sum_add_distrib, m]; cases q <;> simp
    refine (finsum_mem_add_distrib' (Tree.finite_flat ..) (Tree.finite_flat ..)).trans
      (.trans ?_ (finsum_mem_add_distrib' (Tree.finite_kern ..) (Tree.finite_kern ..)).symm)
    refine congrArg₂ _ ((Tree.flat_about _ a p g).trans ?_) (h p g)
    split_ifs with k <;> simp [kern, k]

theorem flat_le (E : Divisor (𝔾 ℓ) Z.Pt) : ∃ B, ∀ p g, flat E p g ≤ B := by
  obtain ⟨χ, -, e⟩ := exists_flat E
  refine (eventually_all (l := atTop)).2 (fun p => ?_) |>.exists
  have c := (χ p).hasCompactSupport
  obtain ⟨Y, y⟩ := Tree.alt_le_mul_Γv c p
  obtain ⟨N, n⟩ := card_le_alt c p.toInt
  obtain ⟨B, b⟩ := (χ p).exists_apply_le
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (|N| * Y * B)] with A z l g
  obtain ⟨f, n⟩ := n g 1
  rw [e, kern, finsum_mem_eq_sum_of_subset (t := f.toFinset) _ (fun t m => f.mem_toFinset.2 ⟨m.1, subset_tsupport _ m.2⟩) fun t m => (f.mem_toFinset.1 m).1]
  obtain k | ⟨t, m⟩ := f.toFinset.eq_empty_or_nonempty
  · rwa [k]
  replace m := f.mem_toFinset.1 m
  have a : alt g ≤ Y := by simpa using y _ m.2 _ (inv_mem m.1)
  have := ((χ p).nonneg 1).trans (b 1)
  have := one_le_alt g
  grw [Finset.sum_le_card_nsmul _ _ B fun _ _ => b _, nsmul_eq_mul, ← ncard_eq_toFinset_card _ f, n, le_abs_self N, a, l]

theorem exists_about (ψ : Profile (𝔾 ℓ)) (g g' : G ℓ) (y x : Z) : ∃ S : Finset (RationalGLUnitDet ℓ), InjOn rat (S : Set (RationalGLUnitDet ℓ)) ∧ (∀ γ ∈ S, γ • x = y) ∧
    (y = x → 1 ∈ S) ∧ ∀ φ : Profile (𝔾 ℓ), Function.support φ ⊆ tsupport ψ → φ.about (pt g' x) (pt g y) = ∑ γ ∈ S, φ (g * rat γ * g'⁻¹) := by
  classical
  have c := IsCompact.insert ψ.hasCompactSupport (g * g'⁻¹)
  have f := finite_smul_eq (G := 𝔾 ℓ) c (pt g' x) (pt g y)
  have (u : G ℓ) (m : u ∈ f.toFinset) : ∃ γ, γ • x = y ∧ g * rat γ * g'⁻¹ = u ∧ (u = g * g'⁻¹ ∧ y = x → γ = 1) := by
    by_cases h : u = g * g'⁻¹ ∧ y = x
    exacts [⟨1, by simp [h]⟩, (Tree.smul_pt_eq.1 (f.mem_toFinset.1 m).2).imp fun _ k => ⟨k.1, k.2, h.elim⟩]
  choose! σ a b o using this
  have i : InjOn (rat ∘ σ) f.toFinset := fun u m v n (e : rat _ = rat _) => by rw [← b u m, e, b v n]
  refine ⟨f.toFinset.image σ, Finset.coe_image (f := σ) ▸ i.image_of_comp, Finset.forall_mem_image.2 a, fun e => ?_, fun φ h => ?_⟩
  · have m : g * g'⁻¹ ∈ f.toFinset := by simp [e]
    exact Finset.mem_image.2 ⟨_, m, o _ m ⟨rfl, e⟩⟩
  rw [Divisor.about_eq_sum c (h.trans (subset_insert ..)), Finset.sum_image i.of_comp]
  exact Finset.sum_congr rfl fun u m => by rw [b u m]

def Triangular (u : G ℓ) : Prop := ∃ (g : G ℓ) (γ : RationalGLUnitDet ℓ), g * rat γ * g⁻¹ = u ∧ IsSquare (γ.1.1.trace ^ 2 - 4 * γ.1.1.det)

theorem bounded_fixed {C : Set (G ℓ)} (c : IsCompact C) (h : ∀ u ∈ C, ¬Triangular u) : ∀ᶠ x in far (𝔾 ℓ) Z.Pt, ∀ u ∈ C, u • x ≠ x :=
  (eventually_free c).mono fun _ k u m e => h u m ⟨1, 1, by simp [k u m e], by norm_num⟩

end Maass.Lamination
