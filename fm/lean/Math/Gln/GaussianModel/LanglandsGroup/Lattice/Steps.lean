import Gln.GaussianModel.LanglandsGroup.Lattice.Basic
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

noncomputable section

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Sheaf Lin.Sub Filter Topology
open GaussianFoundations.Probe (Separate)

variable {L L' : Lin} [World L] [World L'] {ι α : Type} [Finite ι] [Fintype α] {V : L.Div} {X X' : L.Sub ι} {Y : α → L.Sub ι} {J J' : α → L.Div} {a : ℝ}

def latSuper (y : ∀ k, Bdl (Y k)) (s : Separate J) : Super (L.Sub ι) where
  P X := Bdl X
  d := latDeg Y J
  nonempty := ⟨⊥, Bdl.bot⟩
  sup := Bdl.sup
  inf := Bdl.inf
  super {X X'} x x' := by
    have h := height_sup_add_inf (sheaf X ⊓ latSheaf Y J) (sheaf X' ⊓ latSheaf Y J)
    have k : height (sheaf (X ⊔ X') ⊓ latSheaf Y J) ≤ height (sheaf X ⊓ latSheaf Y J ⊔ sheaf X' ⊓ latSheaf Y J) :=
      height_anti (sup_le (inf_le_inf_right _ (sheaf_mono (Bdl.sup x x') le_sup_left)) (inf_le_inf_right _ (sheaf_mono (Bdl.sup x x') le_sup_right)))
        (by simp [sat_sheaf, x, x', sat_sheaf_le])
    rw [← inf_inf_distrib_right, ← sheaf_inf x x'] at h
    rw [latDeg_eq y s x, latDeg_eq y s x', latDeg_eq y s (Bdl.sup x x'), latDeg_eq y s (Bdl.inf x x')]; linarith
  bounded := ⟨0, fun X x => (latDeg_le s.nonneg X).trans (neg_nonpos.2 (Degrees.ht_nonneg x))⟩
  closed c := by
    refine isClosed_iff_frequently.2 fun X h => ?_
    have t : Continuous fun X => ∑ k, excessLength (J k) X (Y k) := by fun_prop
    have key (ε : ℝ) (e : 0 < ε) : Bdl X ∧ ht X ≤ -c - ∑ k, excessLength (J k) X (Y k) + ε :=
      isClosed_iff_frequently.1 (Degrees.closed _) X ((h.and_eventually ((t.tendsto X).eventually_const_lt (sub_lt_self _ e))).mono
        fun _ ⟨⟨b, l⟩, k⟩ => ⟨b, by rw [latDeg] at l; linarith⟩)
    exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε e => by rw [latDeg]; linarith [(key ε e).2]⟩

theorem latSuper_gap_le {y : ∀ k, Bdl (Y k)} {s : Separate J} {η : ℝ} :
    (latSuper y s).gap (-a) X ≤ η ↔ ∀ X', Bdl X' → latDeg Y J X' - a * rk X' ≤ latDeg Y J X - a * rk X + η := by
  simp only [Super.gap, sub_le_iff_le_add', sub_eq_add_neg (latDeg ..), ← neg_mul]
  exact ⟨fun h X' x => ((latSuper y s).le_H x _).trans h, fun h => Super.H_le _ h⟩

theorem latBest_iff (y : ∀ k, Bdl (Y k)) (s : Separate J) : LatBest Y J a X ↔ Bdl X ∧ (latSuper y s).gap (-a) X ≤ 0 := by
  rw [latSuper_gap_le, add_zero]; rfl

theorem latStep_eq (y : ∀ k, Bdl (Y k)) (s : Separate J) (a : ℝ) : latStep Y J a = (latSuper y s).best (-a) := by
  have h : IsGreatest {X | LatBest Y J a X} ((latSuper y s).best (-a)) := by
    simp only [latBest_iff y s]; exact ((latSuper y s).exists_best _).choose_spec
  have k : ∃ X, IsGreatest {X | LatBest Y J a X} X := ⟨_, h⟩
  rw [latStep, dite_eq_left k]; exact k.choose_spec.unique h

theorem latBest_latStep (y : ∀ k, Bdl (Y k)) (s : Separate J) (a : ℝ) : LatBest Y J a (latStep Y J a) := by
  rw [latBest_iff y s, latStep_eq y s]; exact ⟨(latSuper y s).best_mem _, by simp⟩

theorem LatBest.le_latStep (h : LatBest Y J a X) (y : ∀ k, Bdl (Y k)) (s : Separate J) : X ≤ latStep Y J a :=
  latStep_eq y s a ▸ (latSuper y s).le_best h.1 ((latBest_iff y s).1 h).2

theorem latStep_anti (y : ∀ k, Bdl (Y k)) (s : Separate J) : Antitone (latStep Y J) := fun _ _ l => by
  simp only [latStep_eq y s]; exact Super.best_mono _ (neg_le_neg l)

theorem tendsto_latStep (y : ∀ k, Bdl (Y k)) (s : Separate J) (a : ℝ) : Tendsto (latStep Y J) (𝓝[≤] a) (𝓝 (latStep Y J a)) := by
  rw [funext (latStep_eq y s)]; exact ((latSuper y s).tendsto_best _).comp tendsto_neg_nhdsLE

theorem tendsto_of_latBest {X : ℝ → L.Sub ι} (y : ∀ k, Bdl (Y k)) (s : Separate J) (h : ∀ b, LatBest Y J b (X b)) (a : ℝ) :
    Tendsto X (𝓝[<] a) (𝓝 (latStep Y J a)) := by
  have t := (tendsto_latStep y s a).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  rw [tendsto_iff_dist_tendsto_zero] at t ⊢
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_) t
  have g := (latBest_iff y s).1 (latBest_latStep y s a)
  have g' := (latBest_iff y s).1 (h b)
  have le : latStep Y J a ≤ X b := excess_eq_zero₂.1 (le_antisymm (by nlinarith [(latSuper y s).mul_excess_le_gap_add_gap g.1 g'.1 (-a) (-b), g.2, g'.2]) (exc_nonneg ..))
  rw [dist_comm, dist_of_le le, dist_comm, dist_of_le (latStep_anti y s l.le)]
  gcongr; exact (h b).le_latStep y s

theorem latStep_mem_of_near {C : Set (L.Sub ι)} (y : ∀ k, Bdl (Y k)) (s : Separate J) (c : IsClosed C)
    (h : ∀ b, ∀ η > 0, ∃ X ∈ C, Bdl X ∧ ∀ X', Bdl X' → latDeg Y J X' - b * rk X' ≤ latDeg Y J X - b * rk X + η) (a : ℝ) : latStep Y J a ∈ C := by
  refine (Metric.mem_of_closed' c).2 fun ε e => ?_
  obtain ⟨v, -, η, p, k⟩ := (latSuper y s).exists_dist_best (-a) e
  obtain ⟨X, m, x, l⟩ := h (-v) η p
  exact ⟨X, m, by rw [dist_comm, latStep_eq y s]; exact k X x (by simpa using (latSuper_gap_le (y := y) (s := s)).2 l)⟩

theorem eq_latStep {Y' : α → L'.Sub ι} {J' : α → L'.Div} {X : ℝ → L'.Sub ι} {c : ℝ} (y : ∀ k, Bdl (Y k)) (s : Separate J) (y' : ∀ k, Bdl (Y' k))
    (s' : Separate J') (p : 0 < c) (h : ∀ b, LatBest Y' J' (c * b) (X b)) (d : ∀ b, dist (X b) (X a) = dist (latStep Y J b) (latStep Y J a)) :
    X a = latStep Y' J' (c * a) := by
  have t := (tendsto_latStep y s a).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  rw [tendsto_iff_dist_tendsto_zero] at t; simp only [← d] at t; rw [← tendsto_iff_dist_tendsto_zero] at t
  have t' := (tendsto_of_latBest y' s' (X := fun b => X (b / c)) (fun b => by simpa [mul_div_cancel₀ _ p.ne'] using h (b / c)) (c * a)).comp
    (Filter.TendstoNhdsWithinIio.const_mul p (tendsto_id (x := 𝓝[<] a)))
  exact tendsto_nhds_unique t (by simpa [Function.comp_def, p.ne'] using t')

theorem latStep_le_of_le (y : ∀ k, Bdl (Y k)) (s : Separate J) (s' : Separate J') (p : 0 ≤ V) (l : ∀ k, J k ≤ J' k + V) (a : ℝ) :
    latStep Y J' a ≤ latStep Y J (a - ddeg V) := by
  obtain ⟨x, best⟩ := latBest_latStep y s' a
  obtain ⟨b, best'⟩ := latBest_latStep y s (a - ddeg V)
  refine le_sup_left.trans (LatBest.le_latStep ⟨Bdl.sup x b, fun X' x' => (best' X' x').trans ?_⟩ y s)
  generalize latStep Y J' a = X, latStep Y J (a - ddeg V) = S at *
  have i := Bdl.inf x b
  have le : ideal V • latSheaf Y J' ≤ latSheaf Y J := Finset.le_inf fun k m => by
    refine (Sheaf.smul_le_smul_right (by simp) (Finset.inf_le m)).trans ?_
    rw [Apart.smul_sup (by simp) (by simp), smul_pow_eq, ← ideal_add p (s'.nonneg k), add_comm]
    exact sup_le_sup (smul_le_self ..) fun x h => mem_pow.2 fun i => ideal_anti (l k) (mem_pow.1 h i)
  have mono : sheaf (X ⊓ S) ≤ sheaf X := sheaf_mono x inf_le_left
  have twist {X} (x : Bdl X) : height (sheaf X ⊓ ideal V • latSheaf Y J') = rk X * ddeg V - latDeg Y J' X := by
    rw [inf_comm, ← smul_inf_sheaf (by simp) (by simp), height_ideal_smul p, latDeg_eq y s' x, inf_comm]; simp [sat_sheaf x]
  have h := height_sup_add_inf (sheaf X ⊓ ideal V • latSheaf Y J') (sheaf (X ⊓ S) ⊓ latSheaf Y J)
  rw [inf_inf_inf_comm, inf_eq_right.2 mono, inf_eq_left.2 le, twist x, twist i] at h
  have k : height (sheaf X ⊓ latSheaf Y J) ≤ height (sheaf X ⊓ ideal V • latSheaf Y J' ⊔ sheaf (X ⊓ S) ⊓ latSheaf Y J) :=
    height_anti (sup_le (inf_le_inf_left _ le) (inf_le_inf_right _ mono)) (by simp)
  have m : latDeg Y J X + latDeg Y J S ≤ latDeg Y J (X ⊔ S) + latDeg Y J (X ⊓ S) := (latSuper y s).super x b
  linear_combination m + best _ i + k + h - latDeg_eq y s x + latDeg_eq y s i + (a - ddeg V) * rk_sup_add_inf X S

end LanglandsGroupTheory
