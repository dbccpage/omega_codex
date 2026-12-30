import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures
import Gln.GaussianModel.MaassForms.RichFields.ApproximateSequence
import Gln.GaussianModel.MaassForms.RichFields.Mixture

namespace SteinbergRankThree.Surface.Var
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {κ : Type} [Finite κ]
  {S : Surface Ω G P} {v : S.Var} {T : Frame Ω G P} {A B : Ω.Sub κ} {R : Set Site} {c w ε : ℝ} {β : Profile G}

theorem Gauge.IsBoundedOnFrames.exists_dom {F : v.Gauge} (h : F.IsBoundedOnFrames B c) (m : T ∈ F.frames) (o : On T.sitesᶜ A) : ∃ B', v.dom T B' ∧ F.f T B' ≤ c ∧ dist B' A = dist B A := by
  obtain ⟨g, e, b⟩ := exists_perm_off T.countable o B
  exact ⟨_, ⟨(h.copy g).1, b⟩, (h.copy g).2 T m b, by nth_rw 1 [← e]; simp⟩

theorem degreeGauge_of_near (a : v.field A) (h : ∀ ε > 0, ∃ B, (v.degreeGauge w).IsBoundedOnFrames B c ∧ dist B A ≤ ε) : (v.degreeGauge w).IsBoundedOnFrames A c := by
  refine ⟨a, fun T m o => (le_div_iff₀' T.width_pos).1 (le_of_forall_pos_le_add fun ε p => ?_)⟩
  obtain ⟨E, f, z⟩ := ((S.thin_fits (v.subset m.1)).and ((thin_ne_zero (G := G)).mono fun _ => Divisor.area_pos.2)).exists
  have l := isApproxLimit (P := (v.const ·)) (e := (exc · (v.jets T E A))) (Class.bot _) (excess_eq_zero₂.2 bot_le).le
    fun X Y x y => ⟨Class.sup _ x y, excess_sup_le₂ ..⟩
  have s := (v.le_Γ_iff m.1 f (by rintro rfl; simp at z) ⟨a, o⟩ (l.mem v.const.closed fun _ => id)).2 <| excess_eq_zero₂.1 <|
    (l.apply_le (f := (exc · (v.jets T E A))) (b := 0) (by fun_prop) zero_le_one (by simp)).antisymm (exc_nonneg ..)
  have u := mul_pos T.unit_pos z; have r := T.rk_pos
  obtain ⟨δ, d, k⟩ := l.contains (ε / 2 * rk T.space) (by positivity)
  obtain ⟨B, b, n⟩ := h (min (ε / 2) (δ / 2 / (T.unit * E.area))) (by positivity)
  obtain ⟨B, b, e, i⟩ := b.exists_dom m o
  rw [← i, le_min_iff, le_div_iff₀' u] at n
  have k := k _ (v.const_Γ T B) <| (excess_mono₃ (v.Γ_le_jets m.1 f b) le_rfl).trans_lt <| by
    rw [v.excess_jets_jets m.1 f b ⟨a, o⟩]; nlinarith [excess_le_dist₂ B A]
  have t : rk (v.Γ T B) / rk T.space ≤ rk (v.Γ T A) / rk T.space + ε / 2 := by
    rw [div_add' _ _ _ r.ne']; gcongr
    exact (rk_le_rk_add_excess _ _).trans (add_le_add (rk_mono s) k.le)
  have e := (le_div_iff₀' T.width_pos).2 e
  unfold deficit at e ⊢
  linarith [(abs_le.1 (abs_rk_sub_le B A)).1]

theorem Gauge.IsBoundedOnFrames.jets_near (h : (v.jetGauge w β).IsBoundedOnFrames B c) (a : v.field A) (d : dist B A ≤ ε) : (v.jetGauge w β).IsBoundedOnFrames A (c + 2 * ε) := by
  refine ⟨a, fun T m o => ?_⟩
  obtain ⟨B, b, e, i⟩ := h.exists_dom m o
  have u := mul_nonneg T.unit_pos.le β.area_nonneg
  have k : dist (T.mark v.pt β B) (T.mark v.pt β A) = T.unit * β.area * dist B A := by
    have := T.on_space; have := T.on_K v.pt β; have : On T.sitesᶜ B := b.2
    rw [Frame.mark, Frame.mark, dist_layer_pow (by sites) (by sites) (by sites) (by sites) (T.K_le ..), S.rk_K m.2.1, T.rk_space]; ring
  have t := dist_triangle4 (v.jets T β A) (v.jets T β B) (T.mark v.pt β B) (T.mark v.pt β A)
  rw [k, v.dist_jets m.1 m.2.1 ⟨a, o⟩ b, dist_comm A, i] at t
  refine le_trans ?_ (add_le_add e le_rfl)
  dsimp only [jetGauge]
  rw [← sub_le_iff_le_add', ← sub_div]
  exact div_le_of_le_mul₀ u (by linarith [dist_nonneg.trans d]) (by nlinarith)

theorem degreeGauge_mix {n : ℕ} [NeZero n] {Q : Maass.Partition Ω (Fin n)} (k : Q.In v.const.toClass) (r : R.Countable) (q : Q.In (On R))
    (e : ∀ k, rk (Q k) = (n : ℝ)⁻¹) {X : ℕ → Ω.Sub κ} (x : ∀ j, (v.degreeGauge w).IsBoundedOnFrames (X j) c) (o : ∀ j, On Rᶜ (X j)) :
    (v.degreeGauge w).IsBoundedOnFrames (Q.mix fun k => sorted X n (k + 1)) c := by
  have all {C : Class Ω} (h : ∀ j, C (X j)) (k) : C (sorted X n k) := sorted_induction (C ·) C.top C.bot C.sup C.inf (fun j _ => h j) k
  obtain ⟨Z, z, i⟩ := Site.exists_large (eventually_countable_forall.2 fun j => eventually_on (X j))
  refine .of_off (Partition.In.mix (P := v.field.toClass) (fun a => v.const_le (k a)) fun _ => all (fun j => (x j).1) _) (r.union z) fun T m d _ => ?_
  have a (j) : v.dom T (X j) := ⟨(x j).1, have := i j; by sites⟩
  have b (j : Fin n) : v.dom T (sorted X n (j + 1) ⊓ (Q j).pow κ) := Class.inf _ (all a _) (Class.pow _ ⟨v.const_le (k j), have := q j; by sites⟩)
  let f : Ω.Sub κ → ℝ := (v.degreeGauge w).f T
  have sub {A B} (a : v.dom T A) (b : v.dom T B) : f (A ⊔ B) + f (A ⊓ B) ≤ f A + f B := by
    simpa only [mul_add] using! mul_le_mul_of_nonneg_left (v.deficit_sup_inf m.1 a b) T.width_pos.le
  have add (s : Finset (Fin n)) : f (s.sup fun j => sorted X n (j + 1) ⊓ (Q j).pow κ) ≤ ∑ j ∈ s, (n : ℝ)⁻¹ * f (sorted X n (j + 1)) := by
    induction s using cons_induction with
    | empty => exact ((v.degreeGauge w).const m (Class.bot _) (Class.bot _)).le
    | cons j s _ h =>
      have t := (v.dom T).finsetSup (s := s) fun j _ => b j
      rw [sup_cons, sum_cons]
      exact ((le_add_of_nonneg_right (mul_nonneg T.width_pos.le (v.deficit_nonneg m.1 (Class.inf _ (b j) t)))).trans (sub (b j) t)).trans <|
        add_le_add (e j ▸ (v.degreeGauge w).cut m (all a _) (all o _) (k j) (have := q j; by sites)) h
  refine (add _).trans ?_
  rw [← mul_sum, inv_mul_le_iff₀ (Nat.cast_pos.2 n.pos_of_neZero), ← sum_range fun j => f (sorted X n (j + 1))]
  exact (sum_sorted_le (v.dom T ·) f (Class.sup _) (Class.inf _) sub fun j _ => a j).trans <|
    (sum_le_sum fun j _ => (x j).2 T m (a j).2).trans (by simp)

end SteinbergRankThree.Surface.Var
