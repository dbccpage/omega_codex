import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ElementaryDivisors
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ScaleInvariantMean
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Powers
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.ColengthLaws
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.ArcCompactness

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge
open scoped ENNReal NNReal

theorem bounded_add {f g : ℝ → ℝ} : (∃ C, ∀ s, |f s| ≤ C) → (∃ C, ∀ s, |g s| ≤ C) → ∃ C, ∀ s, |(f + g) s| ≤ C
  | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, fun s => (abs_add_le ..).trans (add_le_add (a s) (b s))⟩

theorem scaleMean_le {f g : ℝ → ℝ} {c : ℝ} (a : ∃ C, ∀ s, |f s| ≤ C) (b : ∃ C, ∀ s, |g s| ≤ C) (l : ∀ᶠ s in atTop, f s ≤ g s + c) :
    scaleMean f ≤ scaleMean g + c := by
  simpa [add_comm c] using (isScaleMean (f + -g) (bounded_add a (by simpa using b))).1 c (by simpa [add_comm c] using l)

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {B : Fibre V.const} {a : Letters F} {f g h : B.Arc → ℝ≥0∞} {I J : ℝ → B.κ.Sub Unit}
  {K : ℝ → ℝ → B.κ.Sub Unit} {ε d : ℝ}

theorem ideals_unit : B.Ideals a h fun s => B.c (a.power V.const s).1.source :=
  ⟨fun _ => le_rfl, fun _ _ l => tendsto_nhds_of_eventually_eq <| ((eventually_ge_atTop 0).prod_inl _).mono fun p z =>
    p.2.cdf_top (a.power _ _).2.1 (a.power _ _).2.3 (mul_nonneg z (ENNReal.ofReal_pos.1 (pos_of_gt l)).le)⟩

variable (B a h K) in
structure Above : Prop where
  le : ∀ δ > 0, ∀ s, K δ s ≤ B.c (a.power V.const s).1.source
  above (w c) : .ofReal c < h w → Tendsto (fun p : ℝ × ℝ × B.Arc => p.2.2.cdf (a.power V.const p.2.1).1.source (a.power V.const p.2.1).1.kernel
    (K p.1 p.2.1) (p.2.1 * c)) (𝓝[>] 0 ×ˢ atTop ×ˢ w.near) (𝓝 0)

variable (B a h K) in
structure Approach : Prop extends B.Above a h K where
  ideals : ∀ δ > 0, B.Ideals a h (K δ)

theorem eventually_forall_arc {l l' : Filter ℝ} {Q : ℝ → ℝ → B.Arc → Prop} (h : ∀ w : B.Arc, ∀ᶠ p in l ×ˢ l' ×ˢ w.near, Q p.1 p.2.1 p.2.2) :
    ∀ᶠ δ in l, ∀ᶠ s in l', ∀ w, Q δ s w := by
  suffices ∀ᶠ p in l ×ˢ l' ×ˢ (⊤ : Filter B.Arc), Q p.1 p.2.1 p.2.2 from this.curry.mono fun _ h => h.curry.mono fun _ => eventually_top.1
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨w, t⟩ := exists_tendsto_arc 𝒰 (·.2.2)
  replace t : Tendsto (·.2.2) 𝒰.toFilter w.near := by simpa only [Arc.near, tendsto_iInf, tendsto_comap_iff] using! t
  exact (Tendsto.prodMk (tendsto_fst.mono_left le) ((tendsto_snd.fst.mono_left le).prodMk t)).eventually (h w)

theorem Above.potential_le (k : B.Above a h K) (i : B.Ideals a f I) (l : ∀ w, min (f w) 1 ≤ h w + .ofReal d) (p : 0 < d) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ s in atTop, ∀ w : B.Arc, w.potential s (a.power V.const s).1.source (a.power V.const s).1.kernel (I s) ≤
      w.potential s (a.power V.const s).1.source (a.power V.const s).1.kernel (I s ⊔ K δ s) + 4 * d := by
  refine eventually_forall_arc fun w => ?_
  obtain ⟨x, e⟩ : ∃ x : ℝ≥0, (x : ℝ≥0∞) = min (f w) 1 := ⟨_, ENNReal.coe_toNNReal (by simp)⟩
  have lo : x - 2 * d < 0 ∨ .ofReal (x - 2 * d) < h w := (lt_or_ge _ _).imp_right fun z => lt_of_add_lt_add_right <|
    lt_of_lt_of_le (by rw [← e, ← ENNReal.ofReal_add z p.le, ENNReal.ofReal_lt_coe_iff] <;> linarith) (l w)
  have hi : 1 ≤ x + d ∨ f w < .ofReal (x + d) :=
    (min_lt_iff.1 (e ▸ ENNReal.coe_lt_ofReal.2 (lt_add_of_pos_right _ p))).symm.imp_left fun l => (ENNReal.one_lt_ofReal.1 l).le
  filter_upwards [eventually_mem_nhdsWithin.prod_inl _, ((eventually_gt_atTop 0).prod_inl _).prod_inr _,
    eventually_or_distrib_left.2 (lo.imp_right fun l => (k.above w _ l).eventually_le_const p),
    (eventually_or_distrib_left.2 (hi.imp_right fun k => (i.under w _ k).eventually_const_le (sub_lt_self 1 p))).prod_inr _]
  rintro ⟨δ, s, w⟩ q (z : 0 < s) lo hi
  dsimp only at lo hi ⊢
  have n : Sys.Over _ _ _ := (a.power V.const s).2
  have j := k.le δ q s
  refine (w.potential_le_of_cdf (s := s * (x - 2 * d)) (t := s * (x + d)) (d := d) n.source (i.le s) j n.pos z (by nlinarith)
    (lo.elim (fun l => (w.cdf_neg n.source j (mul_neg_of_pos_of_neg z l)).trans_le p.le) id) fun l => hi.resolve_left fun _ => by nlinarith).trans_eq ?_
  congr 1; field_simp; ring

variable [Complete F] (fin : a.Finite V)
include fin

theorem finite_source (s) : V.Finite (sys (a.power V.const s).1.source (a.power V.const s).1.kernel) := by simpa using fin.finite_power s

theorem abs_colength_le (I : B.κ.Sub Unit) (ε s) :
    |B.colength (a.power V.const s).1.source (a.power V.const s).1.kernel I ε / s ^ 2| ≤ a.cls V ⬝ a.cls V := by
  rw [abs_of_nonneg (div_nonneg (colength_nonneg (finite_source fin s)) (sq_nonneg s))]
  exact div_le_of_le_mul₀ (sq_nonneg s) (by simpa using (Variety.cls_dot_nonneg ..).trans (fin.volume_power 1))
    ((colength_le_volume (finite_source fin s)).trans (by simpa using fin.volume_power s))

theorem bounded (I : ℝ → B.κ.Sub Unit) (ε) : ∃ C, ∀ s, |B.colength (a.power V.const s).1.source (a.power V.const s).1.kernel (I s) ε / s ^ 2| ≤ C :=
  ⟨_, fun s => abs_colength_le fin _ ε s⟩

theorem meanColength_le {B' : Fibre V.const} {I' ε'} (h : ∀ᶠ s in atTop, B.colength (a.power V.const s).1.source (a.power V.const s).1.kernel (I s) ε ≤
    B'.colength (a.power V.const s).1.source (a.power V.const s).1.kernel (I' s) ε') : B.meanColength a I ε ≤ B'.meanColength a I' ε' :=
  (scaleMean_le (bounded fin I ε) (bounded fin I' ε') (h.mono fun s l => by rw [add_zero]; gcongr)).trans_eq (add_zero _)

theorem le_meanColength (h : ∀ᶠ s in atTop, d ≤ B.colength (a.power V.const s).1.source (a.power V.const s).1.kernel (I s) ε / s ^ 2) :
    d ≤ B.meanColength a I ε := by
  simpa using! scaleMean_le (f := 0) (c := -d) ⟨0, by simp⟩ (bounded fin I ε) (by simpa using h)

theorem meanColength_le_volume : B.meanColength a I ε ≤ a.cls V ⬝ a.cls V :=
  (isScaleMean _ (bounded fin I ε)).1 _ (.of_forall fun s => le_of_abs_le (abs_colength_le fin _ ε s))

theorem Ideals.le_mult (i : B.Ideals a h I) (e : 0 < ε) : B.meanColength a I ε ≤ B.mult a h := by
  unfold mult; exact le_csSup ⟨_, fun _ ⟨_, _, _, _, e⟩ => e ▸ meanColength_le_volume fin⟩ ⟨I, ε, e, i, rfl⟩

omit fin [Complete F] in
theorem mult_le (l : ∀ I, ∀ ε > 0, B.Ideals a h I → B.meanColength a I ε ≤ d) : B.mult a h ≤ d := by
  unfold mult; exact csSup_le ⟨_, _, 1, one_pos, ideals_unit, rfl⟩ fun _ ⟨I, ε, p, i, e⟩ => e ▸ l I ε p i

end SteinbergRankThree.Gauss.Fibre
