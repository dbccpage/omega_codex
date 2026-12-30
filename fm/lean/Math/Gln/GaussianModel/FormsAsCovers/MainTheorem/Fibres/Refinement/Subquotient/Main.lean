import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseChains
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Meets)

variable {L : Lin} [World L] [Arith L]

section
variable {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P₀ P : Type} {d : ℕ} [Meets 1 P₀] [Divisors P] {W : Counted P₀} {H : Marked F W} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G}
  {A : W.Atlas} {X : Summit.Model P d} {π} {f : A.model.Lower X π} {Y : X.Over} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout)
  {K : (convex P).Convex} (dom : ∀ v, π (poles H v) ∈ Deg K)

variable (H) in
theorem poles_whole (i j : ℕ) : poles H (i, j) = zerosOf H (i, j) + (W.val · (i • H.half 0 + j • H.half 1)) := funext fun p => by
  simp [poles, zerosOf]; linear_combination i * max_zero_sub_max_neg_zero_eq_self (W.val p (H.half 0)) + j * max_zero_sub_max_neg_zero_eq_self (W.val p (H.half 1))

include h in
theorem exists_degree {Φ} (c : IsConvex Φ) : ∃ e, Slant A.model Φ (zerosOf H (1, 0)) (zerosOf H (0, 1)) e := by
  obtain ⟨n, m⟩ := h.units
  refine exists_slant rfl ⟨n, -⟨_, m 0⟩, by simp [zerosOf]⟩ ⟨n, -⟨_, m 1⟩, by simp [zerosOf]⟩ (h.big.trans_eq ?_) c
  have := congrArg FormsAsCovers.Graph.cl (poles_whole H 1 1)
  rw [FormsAsCovers.Graph.cl.map_add, FormsAsCovers.Graph.cl_unit ((W.mem_units _).2 ⟨_, rfl⟩), add_zero, Nat.cast_one] at this
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact congrArg (fun x => FormsAsCovers.Graph.deg (x ^ 2) / _) this

theorem isLeg_deg_fst_and_snd : IsLeg X ((h.baseComparison₂ U Λ dom).deg (1, 0)).1 ∧ IsLeg X ((h.baseComparison₂ U Λ dom).deg (0, 1)).1 := by
  obtain ⟨n, m⟩ := h.units
  refine ⟨⟨n, f.exp n ⟨_, m 0⟩, ?_⟩, n, f.exp n ⟨_, m 1⟩, ?_⟩ <;> rw [f.val] <;> ext p <;> change _ = π _ p <;> obtain ⟨_, k⟩ | k := f.isPull.1 p <;> simp [k, poles] <;> rfl

theorem areLegs_of_eq_zerosOf {z z' : Deg K} (e : z.1 = π (zerosOf H (1, 0)) ∧ z'.1 = π (zerosOf H (0, 1))) : AreLegs z z' (h.baseComparison₂ U Λ dom) := fun i j => by
  obtain ⟨n, m⟩ := h.units
  refine ⟨n, f.exp n ⟨_, add_mem (nsmul_mem (m 0) i) (nsmul_mem (m 1) j)⟩, (f.val ..).trans (funext fun p => ?_)⟩
  change π (W.val · (i • H.half 0 + j • H.half 1)) p = π (poles H _) p - (i • z.1 p + j • z'.1 p)
  rw [poles_whole, e.1, e.2]
  obtain ⟨_, k⟩ | k := f.isPull.1 p <;> simp [k, zerosOf]

theorem eventually_isAbsorbedUnit [Closed.IsCover F] (onto : ∀ A : W.Ω.Sub (Unit ⊕ Unit), ∃ X, H.emb X = A) {V : Set (P₀ → ℝ)} (count : V.Countable) (sub : V ⊆ units P₀) :
    ∀ᶠ B in large 𝓣, ∀ᶠ A in W.models, ∀ u ∈ V, IsAbsorbedUnit H B.2 A u := by
  refine ((eventually_countable_ball count).2 fun u m => ?_).mono fun _ => (eventually_countable_ball count).2
  obtain ⟨ψ, e⟩ := (W.mem_units u).1 (sub m)
  obtain ⟨x, unit, mono⟩ := exists_matrices H onto ψ
  exact (eventually_hasMatrices H unit mono).mono fun _ k => (k.and (W.eventually_mem ψ)).mono fun _ k => ⟨ψ, e, k.2.exists, x, k.1⟩

end

open Far.Wild.Base (chained)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Total.Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S} (g : T₀.Hom T) {a : T₀.IsFull} (b : T.IsFull)
  {H : Marked S₀.F (T₀.toBase a).counted} {ρ} (scale : H.Scales a.holds ρ)

include scale

theorem eventually_finer {G} {B : FormsAsCovers.Near.Diagonal.Base S₀.two G} {A} (h : IsBase H B A) : ∀ᶠ A' in (g.link a b).base.counted.aligned,
    (∃ f : A.model.Hom A'.model (g.link a b).pull, f.change = (g.link a b).hom.change) ∧ 0 < A'.model.vol ((g.link a b).pull (poles H 1)) := by
  classical
  refine ((g.link a b).eventually_hom A).and ⟨fun _ => Finset.univ.image b.holds.half, .of_forall fun A' m => ?_⟩
  let H' := marked (W := (g.link a b).base.counted) b.holds
  have big := vol_poles (H := H') (A := A') (fun j => m 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (vol_box b)
  have z (j) : (0 : ℝ) < ρ j := mod_cast scale.pos j
  have val (j p) : (g.link a b).pull ((T₀.toBase a).counted.val · (H.half j)) p = ρ j * (g.link a b).base.counted.val p (H'.half j) := by
    simp only [scale.half, Val.map_rat]
    obtain ⟨q, e, k⟩ | ⟨e, k⟩ := ((isLow_toBase a).follows.comp (follows_pull g)) p.1
    · exact (k _).trans (congrArg _ ((Far.Wild.Base.val_half (full := a) q.1 j).trans ((congrArg (fun c : Chain _ => c.val (Total.legs (Graph.base n) (Pi.single j 1))) e).symm.trans (Far.Wild.Base.val_half (full := b) p.1 j).symm)))
    exact (k _).trans (mul_eq_zero_of_right _ ((Far.Wild.Base.val_half (full := b) p.1 j).trans congr($e _))).symm
  have c : IsConvex (poles H' 1) := by
    have k (j) := Divisors.smul_mem zero_le_one (Divisors.sup_mem (Divisors.unit_mem (((g.link a b).base.counted.mem_units _).2 ⟨H'.half j, rfl⟩)) Grand.Limit.IsConvex.zero)
    exact Divisors.add_mem (k 0) (k 1)
  have pos := lt_min (z 0) (z 1)
  refine ((mul_pos (pow_pos pos _) big).trans_eq (A'.model.vol_smul c pos.le).symm).trans_le
    (Free.vol_mono _ (Divisors.smul_mem pos.le c) ((g.link a b).pulls.convex (h.isConvex zero_le_one)) fun p => ?_)
  have eq : (g.link a b).pull (poles H 1) p = ∑ j, max ((g.link a b).pull ((T₀.toBase a).counted.val · (H.half j)) p) 0 := by
    obtain ⟨_, k⟩ | k := (g.link a b).pulls.1 p <;> simp [k, poles]
  simp only [eq, val, Fin.sum_univ_two, Pi.smul_apply, poles, Prod.fst_one, Prod.snd_one, one_mul, smul_eq_mul, mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) le_sup_right).trans_eq (by rw [mul_max_of_nonneg _ _ (z 0).le, mul_zero]))
    ((mul_le_mul_of_nonneg_right (min_le_right ..) le_sup_right).trans_eq (by rw [mul_max_of_nonneg _ _ (z 1).le, mul_zero]))

local notation "𝐩" => plane (fast (chainOf (chained T₀ a))) (slow (chainOf (chained T₀ a)))

theorem zerosOf_eq (v : ℝ × ℝ) : zerosOf H v = lowering a (𝐩 ((ρ 0 * Real.log 2 * fdeg (Graph.base n), ρ 1 * Real.log 2) * v)) := by
  have l := (isAbove_of (ℓ := .id) a (follows_comp id) fun ψ => ((T₀.toBase a).counted.mem_units _).2 ⟨ψ, rfl⟩).poles
  have z (j) (x : ℝ) : max (-(ρ j * x)) 0 = ρ j * max (-x) 0 := by rw [mul_max_of_nonneg _ _ (Rat.cast_nonneg.2 (scale.pos j).le), mul_zero, mul_neg]
  have := FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base n)
  replace l : lowering a (fast (chainOf _)) = fast (chainOf _) ∧ lowering a (slow (chainOf _)) = slow (chainOf _) := l
  ext p
  obtain ⟨x, y⟩ := zeros_half a p
  simp only [zerosOf, plane_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply,
    map_neg, scale.half, Val.map_rat, z, x, y]
  rw [l.1, l.2]; simp [fast, slow]; field_simp

theorem eventually_jets [Closed.IsCover S₀.F] (onto : ∀ A : (T₀.toBase a).counted.Ω.Sub (Unit ⊕ Unit), ∃ X, H.emb X = A) {𝓤 : Set ((chained T₀ a).Place → ℝ)}
    (count : 𝓤.Countable) (polar : ∀ u ∈ 𝓤, u ∈ units _ ∧ ∃ v, 0 ≤ u + 𝐩 v) : ∀ᶠ B in large S₀.two, ∀ᶠ A in (T₀.toBase a).counted.models,
    ∀ (h : IsBase H B.2 A) {P P' : Type} [Divisors P] [Divisors P'] {d} {X : Summit.Model P d} {X' : Summit.Model P' 2} {π π'} {f : A.model.Lower X π} {f' : A.model.Lower X' π'}
      {Y} (β : Beside f f' Y) {U : ConstantCompositum (toFn H f Y)} (Λ : (thin U.change B.2).Layout) {K K'} (dom : ∀ v, π (poles H v) ∈ Deg K) {dom' : ∀ v, π' (poles H v) ∈ Deg K'}
      (S : Stage (β.finerBaseComparison h Λ dom')) {J : Site ↪ Site}, Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved → ∃ 𝒥 : Jets β.model.Ring Y.flat.Fn Y.all,
        𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
        (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
        ∀ D, ∀ v ≥ 0, D - 𝐩 v ∈ Submodule.span ℚ 𝓤 → 𝒥.Matches β.model.all (π (lowering a D)) (π' (lowering a D)) := by
  let s := lowering a '' 𝓤 ∪ .range fun j => ((T₀.toBase a).counted.val · (H.half j))
  have : Countable s := ((count.image _).union (Set.countable_range _)).to_subtype
  have same (v) : ∃ w, (0 ≤ v → 0 ≤ w) ∧ lowering a (𝐩 v) = zerosOf H w := by
    obtain ⟨_, _, _⟩ : 0 < ρ 0 ∧ 0 < ρ 1 ∧ _ := ⟨scale.pos 0, scale.pos 1, FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base n)⟩
    exact ⟨(v.1 / (ρ 0 * Real.log 2 * fdeg (Graph.base n)), v.2 / (ρ 1 * Real.log 2)), fun p => ⟨div_nonneg p.1 (by positivity), div_nonneg p.2 (by positivity)⟩,
      by rw [zerosOf_eq scale, Prod.mk_mul_mk, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]⟩
  refine (eventually_isAbsorbedUnit (V := Submodule.span ℚ s) onto (by rw [← Subtype.range_coe (s := s)]; exact Set.countable_coe_iff.1 (inferInstanceAs (Countable (Submodule.span ℚ _))))
    ((Submodule.span_le (p := (units _).restrictScalars ℚ)).2 ?_)).mono fun B => (Eventually.mono · fun A held => ?_)
  · rintro _ (⟨u, m, rfl⟩ | ⟨j, rfl⟩); exacts [let ⟨ψ, e⟩ := (polar u m).1; ⟨ψ, (lowering_val a ψ).symm.trans (congrArg _ e)⟩, ⟨_, rfl⟩]
  intro h P P' _ _ d X X' π π' f f' Y β U Λ K K' dom dom' S J off
  refine (Beside.exists_jets S dom off _ held fun j => Submodule.subset_span (.inr ⟨j, rfl⟩)).imp fun 𝒥 k => ⟨k.1, k.2.1, k.2.2.1, fun D v p m => ?_⟩
  obtain ⟨w, pos, e⟩ := same v
  replace k := k.2.2.2 (lowering a (D - 𝐩 v)) (Submodule.span_mono (by
    rintro _ ⟨u, m, rfl⟩
    obtain ⟨v, l⟩ := (polar u m).2
    obtain ⟨w, -, e⟩ := same v
    exact ⟨Submodule.subset_span (.inl ⟨u, m, rfl⟩), w, e ▸
      ((isAbove_of (ℓ := .id) a (follows_comp id) fun ψ => ((T₀.toBase a).counted.mem_units _).2 ⟨ψ, rfl⟩).nonneg l).trans_eq ((lowering a).map_add ..)⟩)
    (Submodule.apply_mem_span_image_of_mem_span ((lowering a).restrictScalars ℚ) m)) w (pos p)
  rwa [← e, ← map_add, sub_add_cancel] at k

end FormsAsCovers.Summit.Fibres.Finer
