import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SingleDepthFormulas
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ApproximateIndependence

noncomputable section
namespace SteinbergForms.Filling.Annulus
open GaussianFoundations Maass RankTwoForms ValuedField Finset Filling.Stokes
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (A : Annulus Y) {θ τ η : ℝ} {L : ℕ}

theorem integral_entry (a : A.Matrix) (i u v) : (Y i).Integral (a.target u - a.source v) (A.res i (a.entry u v)) :=
  A.res_mem i (fun l m => by classical exact (mem_union.1 (Finsupp.support_sub m)).elim (a.target_primitive u l) (a.source_primitive v l)) (a.mem u v)

theorem acts_entry (a : A.Matrix) (i u v) : (Y i).Acts (a.source v) (a.target u) (A.res i (a.entry u v)) := ⟨(A.integral_entry a i u v).mem, A.off_res i _⟩

omit [SteinbergRankThree.Datum] in
theorem act_sum_le {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] {s : Finset α} {f : α → K.Map ι κ} {M N}
    (h : ∀ j, (f j).act M ≤ N) : (∑ j ∈ s, f j).act M ≤ N :=
  s.sum_induction f (·.act M ≤ N) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j _ => h j

theorem map_le (a : A.Matrix) (i) : (A.map a i).act (ball 0) ≤ ball 0 := act_sum_le fun u => act_sum_le fun v => by
  simp only [act_comp, act_ofMat]
  exact map_le_ball _ ((act_mono _ (map_ball_le ..)).trans ((Y i).act_le (A.integral_entry a i u v) (A.off_res i _)))

theorem len_zero (a i) : A.len a i 0 = 0 := by simp [Annulus.len, len_of_le (A.map_le a i)]

theorem len_le_size (a i) (p : 0 ≤ θ) : A.len a i θ ≤ θ * a.size := by
  have sum {f : a.κ → (K i).Map (Σ j, Fin ((Y i).dim (a.source j))) (Σ j, Fin ((Y i).dim (a.target j)))} : rk (∑ j, f j).range ≤ ∑ j, rk (f j).range :=
    le_sum_of_subadditive (fun f : Lin.Map .. => rk f.range) (by simp) (fun f g => (rk_mono (show (f + g).range ≤ f.range ⊔ g.range from fun _ h => by
      obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h; exact Lin.Sub.mem_sup.2 ⟨f x, by simp, g x, by simp, by simp⟩)).trans (rk_sup_le ..)) ..
  have : rk (A.map a i).range ≤ ∑ j, (Y i).unit * (a.source j).volume := by
    rw [map, Frames.matrix, sum_comm]
    refine sum.trans (sum_le_sum fun v _ => le_trans (rk_mono fun _ h => ?_) ((Lin.Map.rk_image_le (∑ u, (Lin.Map.ofMat (.extend (Sigma.mk u))).comp
      ((Y i).act (a.source v) (a.target u) (A.res i (a.entry u v)))) _).trans ((Y i).rk_frame _).le))
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
    exact Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨fun k => x ⟨v, k⟩, by simp, rfl⟩, by simp [← Lin.Map.comp_apply ((Y i).act ..) ((Y i).act ..), (A.acts_entry a i _ v).comp_one]⟩
  have u := (Y i).unit_pos
  grw [Annulus.len, len_ball_le_lead (A.map_le a i) p, rk_lead_le, show rk (span ((A.map a i).act (ball 0))) ≤ _ by simpa using this, ← mul_sum, Ring.Matrix.size,
    ← sum_nonneg fun u _ => volume_nonneg (a.target u)]
  field_simp; simp

variable {A}

abbrev Pair.join (a : A.Pair) (t : ℝ) : A.Matrix := ⟨a.thin.ι, a.κ ⊕ a.thin.κ, Sum.elim a.source a.thin.source, a.thin.target,
  fun u => Sum.elim (a.entry u) (A.pw |t| * a.thin.entry u ·), Sum.rec a.source_primitive a.thin.source_primitive, a.thin.target_primitive,
  fun u => Sum.rec (a.mem u) fun v => by simpa using A.mul_mem (A.power_mem_aux (abs_nonneg t)) (a.thin.mem u v)⟩

theorem Pair.size_join (a : A.Pair) (t) : (a.join t).size ≤ a.thin.size + a.deep.size := by
  simp only [Ring.Matrix.size, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; linarith [sum_nonneg (s := univ) fun u _ => volume_nonneg (a.thin.target u)]

theorem Pair.act_join (a : A.Pair) (i) (p : 0 ≤ τ) : (A.map (a.join τ) i).act (ball 0) = (A.map a.deep i).act (ball 0) ⊔ twist τ ((A.map a.thin i).act (ball 0)) := by
  have e (u v) : (Y i).act (a.thin.source v) (a.thin.target u) (A.res i (A.pw |τ| * a.thin.entry u v)) = (scalarMap τ).comp ((Y i).act _ _ (A.res i (a.thin.entry u v))) := by
    have h := A.acts_entry a.thin i u v
    refine ((Y i).gauss.act_congr (A.acts_entry (a.join τ) i u (.inr v)) (h.acts_power_mul τ) ((A.res_mul ..).trans (.mul (by rw [abs_of_nonneg p]; exact A.res_power i τ) .rfl))).trans ?_
    exact h.act_power_mul τ
  have inj {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ) (x) : (Lin.Map.ofMat (.extend f) : (K i).Map ι κ) x = Function.extend f x 0 := by simp [Mat.extend]
  have comm {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ) (x) :
      (Lin.Map.ofMat (.extend f) : (K i).Map ι κ) (scalarMap τ x) = scalarMap τ (Lin.Map.ofMat (.extend f) x) := by
    classical
    ext k; simp only [inj, ← FilledFibreForms.diag_scalarMap (ι := ι), ← FilledFibreForms.diag_scalarMap (ι := κ), Maass.Reduction.ValuationRanks.Valuations.diag_apply, Function.extend_def]; split <;> simp [← Pi.zero_def]
  have col (b : A.Matrix) (M) : (A.map b i).act (ball 0) ≤ M ↔
      ∀ v, (∑ u, (Lin.Map.ofMat (.extend (Sigma.mk u))).comp ((Y i).act (b.source v) (b.target u) (A.res i (b.entry u v)))).act (ball 0) ≤ M := by
    classical
    refine ⟨fun h v => le_trans (le_of_eq ?_) ((act_mono _ (map_ball_le (.extend (Sigma.mk v)) 0)).trans h), fun h => ?_⟩
    · rw [← act_ofMat, ← act_comp, map, Frames.matrix]; congr 1; ext1 x
      simp only [Lin.Map.comp_apply, Lin.Map.sum_apply]
      exact sum_congr rfl fun u _ => by rw [Fintype.sum_eq_single v] <;> simp +contextual [Mat.extend, Function.comp_def, sigma_mk_injective.extend_apply, eq_comm, ← Pi.zero_def, Function.extend_zero]
    rw [map, Frames.matrix, sum_comm]
    refine act_sum_le fun v => le_trans (le_of_eq ?_) ((act_mono _ (map_ball_le (.pull (Sigma.mk (β := fun j => Fin ((Y i).dim (b.source j))) v)) 0)).trans (h v))
    rw [← act_ofMat, ← act_comp]; exact congrArg (Lin.Map.act · _) (by ext1; simp)
  refine eq_of_forall_ge_iff fun M => ?_
  rw [sup_le_iff, twist_le_iff, col (a.join τ), col a.deep, col a.thin, Sum.forall]
  refine and_congr .rfl (forall_congr' fun v => ?_)
  rw [← twist_le_iff, ← act_scalarMap, ← act_comp]
  exact iff_of_eq (congrArg (Lin.Map.act · _ ≤ M) ((sum_congr rfl fun u _ => congrArg _ (e u v)).trans (by
    ext1; erw [Lin.Map.comp_apply, Lin.Map.sum_apply, Lin.Map.sum_apply, map_sum]
    refine sum_congr rfl fun _ _ => ?_
    erw [Lin.Map.comp_apply, Lin.Map.comp_apply, Lin.Map.comp_apply]; exact comm ..)))

variable {a : A.Pair} {i : Fin 2} {X : (K i).Sub (Σ k, Fin ((Y i).dim (a.thin.target k)))} (h : A.Near a.thin i X θ η) (k : A.Near a.deep i X (L * θ) η) (p : 0 < θ)
include h k p

theorem Near.le_len (m : τ ∈ Set.Icc 0 (L * θ)) : τ * (A.len a.thin i θ / θ) ≤ A.len a.deep i τ + 2 * η * (L * θ) := by
  have x := A.map_le a.thin i; have y := A.map_le a.deep i; have u := (Y i).unit_pos
  unfold Near Annulus.len at *
  generalize (A.map a.thin i).act (ball 0) = M at *; generalize (A.map a.deep i).act (ball 0) = N at *
  have a := len_le_add (X := M) (Y := lat X) (θ := θ) (by within) (by within)
  have b := len_le_add (X := lat X) (Y := N) (θ := τ) (by within) (by within)
  have c := len_mono_right (lat X) (sup_le_sup_left (ball_le_ball m.2) N)
  rw [len_lat_ball _ p.le] at a; rw [len_lat_ball _ m.1] at b
  have d := len_nonneg M (lat X ⊔ ball θ); have e := len_nonneg (lat X) (M ⊔ ball θ)
  field_simp
  linarith [mul_le_mul_of_nonneg_left (show ValuedField.len M (ball θ) ≤ θ * rk X + η * θ * (Y i).unit by linarith) m.1,
    mul_le_mul_of_nonneg_left (show τ * rk X ≤ ValuedField.len N (ball τ) + η * (L * θ) * (Y i).unit by linarith [len_nonneg N (lat X ⊔ ball (L * θ))]) p.le,
    mul_le_mul_of_nonneg_left m.2 (show 0 ≤ η * θ * (Y i).unit by linarith)]

theorem Near.sum_le : ∑ j ∈ range L, (A.len (a.join (j * θ)) i (j * θ + θ) - A.len (a.join (j * θ)) i (j * θ)) ≤ L * A.len a.thin i θ + 2 * η * (L * θ) := by
  have x := A.map_le a.thin i; have y := A.map_le a.deep i; have u := (Y i).unit_pos
  have e (j : ℕ) := a.act_join i (τ := j * θ) (by positivity)
  simp only [Annulus.len, e, ← sub_div, ← sum_div]
  unfold Near at h k; clear e
  generalize (A.map a.thin i).act (ball 0) = M at *; generalize (A.map a.deep i).act (ball 0) = N at *
  let f (j : ℕ) := ValuedField.len N (lat X ⊔ ball (j * θ))
  have this (j : ℕ) : ValuedField.len (N ⊔ twist (j * θ) M) (ball (j * θ + θ)) - ValuedField.len (N ⊔ twist (j * θ) M) (ball (j * θ)) ≤
      f (j + 1) - f j + ValuedField.len (M ⊔ lat X) (ball θ) := by
    have t0 : 0 ≤ j * θ := by positivity
    simp only [f, Nat.cast_succ, add_one_mul]; generalize j * θ = t at t0
    have l : twist t M ≤ ball t := by simpa using (twist t).mono x
    have b := ball_le_ball (K := K i) (ι := Σ k, Fin ((Y i).dim (a.thin.target k))) (le_add_of_nonneg_right (a := t) p.le)
    have m := len_mono_left (inf_le_inf_right (ball t) (le_sup_left : N ⊔ twist t M ≤ _ ⊔ lat X)) (ball (t + θ))
    rw [len_inf_ball (by within) p.le, len_inf_ball (by within) p.le, sup_right_comm, len_sup_of_le l (Y := N ⊔ lat X), sup_comm (N ⊔ lat X),
      len_sup_eq (twist t M) (N ⊔ lat X) (ball (t + θ)), len_sup_eq N (lat X) (ball t), len_sup_eq N (lat X) (ball (t + θ)),
      len_lat_ball _ t0, len_lat_ball _ (add_nonneg t0 p.le)] at m
    have n := len_mono_right (twist t M) (show twist t (lat X ⊔ ball θ) ≤ N ⊔ lat X ⊔ ball (t + θ) by
      rw [(twist t).map_sup, twist_ball]; exact sup_le_sup_right (le_sup_of_le_right (twist_le _ t0)) _)
    rw [len_twist t M (lat X ⊔ ball θ)] at n; rw [len_sup_eq M (lat X) (ball θ), len_lat_ball _ p.le]; linarith
  grw [sum_le_sum fun j _ => this j, sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, sup_comm, len_sup_eq (lat X) M (ball θ)]
  field_simp
  linarith [show 0 ≤ f 0 from len_nonneg .., len_nonneg (lat X) (N ⊔ ball (L * θ)),
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (len_nonneg ..)).trans h) L.cast_nonneg]

end SteinbergForms.Filling.Annulus
