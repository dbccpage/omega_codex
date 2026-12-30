import Gln.GaussianModel.Ramanujan.Averaging.ModuleCube
import Gln.GaussianModel.Ramanujan.Averaging.GridLifts
import Gln.GaussianModel.Ramanujan.Averaging.Corner
import Gln.GaussianModel.Ramanujan.Averaging.CornerDescent

namespace RamanujanBound.Average

open CategoryTheory Limits Variety Descent GrMod Lift

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ]
  [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} [π.Small] [π.Smooth] {𝒞 : Colours Ω} [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] {𝔽 : Fld p} [IsHard 𝔽.L]
  (Λ : π.Lamination 𝒞 𝔽) {B : P.Params} [B.Good π.I] (R : Roots B) (F : P.Frames p π.I)

include Λ

open Classical in
theorem nearFibre_of_lifted (β : B.generic.CMBound) (d : P.Point → P.Mod → ℝ) : ∃ b, ∀ δ > 0, ∃ W n, ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K},
    C.Over 𝔽 → ∀ t : Fin R.s → Fin n → K, (∀ i, (t i).Injective) → ∀ c : P.Point → P.Mod → 𝒞 → ℝ,
    (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |c x V A| ≤ d x V * 𝒞.mass A) → (∀ a : Fin R.s → Fin n, ∃ l : Lifted C R π 𝒞,
      (∀ i, l.a i = t i (a i)) ∧ l.E.OnGeneric B β ∧ ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, l.col.cls x V A = c x V A) →
    π.NearFibre (fun i => B.deg (B.block (R.e i))) b δ W fun x V A => if x ∈ π.Z ∧ V.Over x then F.limit c x V A else 0 := by
  have sm := Covering.Smooth.out (C := π)
  obtain ⟨r, H, pol, poles⟩ := have := Params.Good.integral (B := B) π.I; R.exists_poleBound p sm isGeneric (Params.Good.weakLef (B := B))
  obtain ⟨m, ne, ε, pos, b, descent⟩ := (Λ.operators p sm Λ.c_ne).exists_descend p (f := R.toBase r)
    (R.flat.comp (Map.flatOn_of_ring (flat_fst ..)) (Set.mapsTo_univ ..)) Roots.deg_injective (R.lines r) pol (g := fun i => B.deg (B.block (R.e i)))
    (J := fun v => {i | B.block (R.e i) = B.block (R.e v)}) (by simp)
    (fun v => (congrArg (R.Q.fst _).deg ((R.deg_eq _).trans (finsum_cond_eq_sum_of_cond_iff _ (by simp)))).trans (map_sum ..))
    (Z := (R.toBase r).pt ⁻¹' horizontal B π.I) fun w z g => ⟨z, (Roots.generic_lines w).1 g⟩
  obtain ⟨G, poles⟩ := poles ε pos
  have mem (i) : F.s i ∈ P.deg (F.a + F.a) := by simpa only [F.zero 0] using ((F.level 0 0).frame i).s_mem
  obtain ⟨bound, poles⟩ := poles m ne β (fun i => ⟨_, _, mem i⟩) (fun _ => F.a) fun x z => by simpa only [F.zero 0] using (F.level 0 0).covers x z.1
  obtain ⟨S, descent⟩ := descent bound
  choose size small using exists_len_le (π := π) (𝒞 := 𝒞) β d
  obtain ⟨M, big⟩ := (S.finite_toSet.image fun g => Fintype.card F.ι * size (R.δ G (g + (R.toBase r).deg F.a))).bddAbove
  refine ⟨b, fun δ pos => ?_⟩
  obtain ⟨η, W, pos, descent⟩ := descent M δ pos
  let before (ρ : Fin R.s → ℕ) (i : ℕ) := ∑ j : Fin R.s with j.1 < i, (ρ j + ρ j)
  choose θ pos le using fun i => exists_pos_mul_lt (pos i) (Fintype.card F.ι + Fintype.card F.ι ^ 2)
  obtain ⟨Q, ρ, n, edges⟩ := exists_edges_lifted 𝔽 𝒞 R G β d (S.image (· + (R.toBase r).deg F.a) ∪ S.image (· + (R.toBase r).deg (F.a + F.a + F.a)))
    (fun i ρ => θ (before ρ i)) (fun _ _ => pos _) fun i ρ ρ' e => congrArg θ (Finset.sum_congr rfl fun j h => by rw [e j (Finset.mem_filter.1 h).2])
  refine ⟨W (before ρ R.s), n, fun {K _ _ C} hC t inj c dens lifts => ?_⟩
  choose l arc gen cls using lifts
  replace dens (a x z V o A) : |(l a).col.cls x V A| ≤ d x V * 𝒞.mass A := cls a x z V o A ▸ dens x z V o A
  obtain ⟨D, E, hD, near⟩ := edges hC t l arc gen dens
  obtain ⟨N, ⟨faces⟩⟩ := (E.frame fun a => (l a).jet G Q).exists_faces
  obtain ⟨α, natural, top⟩ := E.exists_action faces Λ hD F (fun c => cornerAtlas (E.mean c) G gen) fun c => knows_cornerJet (E.mean c) G gen Q
  have sat (a) := ((l a).onFibre.lies G).saturated.mono (Set.subset_univ _)
  have lies := ((Roots.Lies.mean _ fun a => (l a).onFibre.lies G).of_iso (asIso faces.top)).theta F (Λ.scale hD) (R.toBase r)
  refine descent (N ⋙ F.theta (R.toBase r) (Λ.scale hD)) α (natural _ _) (before ρ) (fun i σ => (E.A i σ).map ⟨t i, inj i⟩)
    ⟨fun v => F.saturated_theta _ _ (E.saturated faces sat v), fun g h => ?_, fun i => (Finset.disjoint_map _).2 (E.disjoint i), fun j i h => ?_,
      fun v i σ e => ?_, fun i u v f step g h => ?_, fun q ne _ _ => lies.isIso_lines q ne⟩
    (poles _ lies fun i => summand_corner F _ gen (Functor.mapIso _ (asIso faces.top)) i _) _ ?_
  · refine (F.len_theta ..).trans (le_trans (mul_le_mul_of_nonneg_left ((len_le_of_mono (faces.top.app _)).trans ?_) (by positivity)) (big ⟨g, h, rfl⟩))
    exact (Mean.len_obj ..).trans_le ((Link.Avg.ofMean _).sum_le fun a => small _ _ (gen a) (dens a))
  · rw [Finset.card_map, Finset.card_map]
    exact (add_le_add (E.card_le ..) (E.card_le ..)).trans (Finset.single_le_sum (f := fun j => ρ j + ρ j) (by simp) (by simpa))
  · rw [Finset.prod_map]
    exact ((E.rooted faces sat (fun a => arc a i ▸ (l a).onFibre.onRoots G i) (fun a => arc a i ▸ ((l a).onFibre_sec Q).onRoots G i) e).theta F _ _).onRoots
  · refine (F.isoError_theta ..).trans (le_trans ?_ (le _).le)
    rw [add_mul]
    gcongr <;> apply near N faces i u v f step
    exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)]
  refine (congrArg _ ?_).mp ((hasClass_corner (E.mean fun _ => true) G gen Λ hD F sm).of_iso _ top)
  ext x V A
  refine ite_congr rfl (fun ⟨z, o⟩ => congrArg (Filter.limUnder _) (funext fun n => ?_)) fun _ => rfl
  have : (V.tensor (F.dual n).G).Over x := have := o.finite; ⟨inferInstance, fun a h (v : TensorProduct P.A V _) => by
    induction v with
    | tmul => rw [TensorProduct.smul_tmul', o.kills a h, TensorProduct.zero_tmul]
    | add _ _ u v => rw [smul_add, u, v, add_zero]⟩
  simp only [Finset.sum_apply, Pi.smul_apply, cls _ x z _ this, ← Finset.sum_smul, Mean.sum_eq, one_smul]

open Classical in
theorem exists_nearFibre [Countable k] (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular) {z : P.Point} (hz : z ∈ π.Z)
    (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) : ∃ std b, IsStandard 𝒞 π std ∧ ∀ δ > 0, ∃ W, ∀ φ, IsSmall φ →
      π.NearFibre (fun i => B.deg (B.block (R.e i))) b δ W fun x V c =>
        if x ∈ π.Z ∧ V.Over x then F.limit (fun x V A => std V * 𝒞.mass A + φ (meet p π z x V A)) x V c else 0 := by
  obtain ⟨β, std, add, lifts⟩ := exists_lifted Λ lef hB R hz lci
  choose d le using fun x V => exists_meet_le (𝒞 := 𝒞) (π := π) p z x V
  obtain ⟨b, H⟩ := nearFibre_of_lifted Λ R F β fun x V => |std V| + d x V
  refine ⟨std, b, add, fun δ pos => ?_⟩
  obtain ⟨W, n, H⟩ := H δ pos
  obtain ⟨t, inj, lifts⟩ := lifts n
  refine ⟨W, fun φ small => ?_⟩
  obtain ⟨D, hD, lifts⟩ := lifts φ small
  refine H hD t inj _ (fun x _ V _ A => ?_) lifts
  grw [abs_add_le, le x V φ small, abs_mul, abs_of_nonneg (a := 𝒞.mass A) MeasureTheory.measureReal_nonneg, add_mul]

end RamanujanBound.Average
