import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IdealSeparation
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Theta

variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {ι κ α A : Type} [Finite ι] [Finite κ] [Finite α] {I : Type*} {l : Filter I}
  {X X' : K.Sub ι} {Y Y' : I → K.Sub ι}

variable (l) in
def Under (X : K.Sub ι) (Y : I → K.Sub ι) : Prop := ∀ θ > 0, Tendsto (fun i => excMod θ X (Y i)) l (𝓝 0)

namespace Under

theorem of_le {f : ℝ → I → ℝ} {g : ℝ → ℝ} (a : ∀ θ > 0, Tendsto (f θ) l (𝓝 0)) (b : Tendsto g atTop (𝓝 0))
    (h : ∀ θ > 0, ∀ i, excMod θ X (Y i) ≤ f θ i + g θ) : Under l X Y := fun θ p =>
  tendsto_order.2 ⟨fun _ q => .of_forall fun _ => q.trans_le (excMod_nonneg _ _), fun ε q => by
    obtain ⟨t, u, v⟩ := ((b.eventually_lt_const q).and (eventually_ge_atTop θ)).exists
    filter_upwards [(a t (p.trans_le v)).eventually_lt_const (sub_pos.2 u)] with i e
    linarith [excMod_mono X (Y i) v, h t (p.trans_le v) i]⟩

theorem refl (X : K.Sub ι) : Under l X fun _ => X := by simp [Under, tendsto_const_nhds]

theorem mono (h : Under l X Y) (a : X' ≤ X) (b : Y ≤ Y') : Under l X' Y' := fun θ p =>
  squeeze_zero (fun _ => excMod_nonneg _ _) (fun i => excMod_le_excMod p le_rfl a (b i)) (h θ p)

theorem map (h : Under l X Y) (f : Mat ι κ) : Under l (X.map f) fun i => (Y i).map f :=
  of_le h (by simpa using (tendsto_test_atTop f X).const_sub (rk (X.map f))) fun _ p _ => excMod_map_le f X _ p

theorem prod {Z : K.Sub κ} {W} (h : Under l X Y) (k : Under l Z W) : Under l (X.prod Z) fun i => (Y i).prod (W i) := fun θ p =>
  zero_add (0 : ℝ) ▸ ((h θ p).add (k θ p)).congr fun i => by
    rw [excMod, excMod, excMod, ← add_div, ← len_prod _ _ _ _, ← lat_prod, Lax.map_prod, ← ball_prod θ]
    congr 2; simp only [prod_eq_sup, Lin.Sub.map_sup]; exact sup_sup_sup_comm ..

theorem sup (h : Under l X Y) (k : Under l X' Y') : Under l (X ⊔ X') fun i => Y i ⊔ Y' i := 
  of_le (fun θ p => zero_add (0 : ℝ) ▸ (h θ p).add (k θ p)) (sub_self (exc X X') ▸ (tendsto_excMod_atTop X X').const_sub _) fun θ p i => by
    grw [excMod_sup_le _ _ _ p]; gcongr <;> simp

theorem inf {X Q : K.Sub Unit} {Y} (h : Under l X Y) (o : ∀ i, Indep (Y i) Q) : Under l (X ⊓ Q) (Y · ⊓ Q) := fun θ p =>
  squeeze_zero (fun _ => excMod_nonneg _ _) (fun i => by
    have := red_le_excMod (Y i) Q p
    specialize o i
    rw [excess_eq_rank_sub_rank_inf₂, Indep.rk_inf (by sites), red.rk_eq, red.rk_eq, ← o.rk_inf, ← excess_eq_rank_sub_rank_inf₂] at this
    linarith [excMod_inf_le (X ⊓ Q) (Y i) Q p, excMod_of_le (θ := θ) (inf_le_right (a := X) (b := Q)), excMod_le_excMod p le_rfl (inf_le_left (a := X) (b := Q)) (le_refl (Y i))]) (h θ p)

theorem mix {α : Type} [Fintype α] {X : α → K.Sub Unit} {Y : I → α → K.Sub Unit} (P : Maass.Partition K α) (h : ∀ a, Under l (X a) (Y · a))
    (o : ∀ a i, Indep (Y i a) (P a)) : Under l (P.mix X) fun i => P.mix (Y i) := by
  unfold Maass.Partition.mix
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact .refl _
  | cons k _ _ i => simp only [Finset.sup_cons]; exact .sup (by simpa using (h k).inf (o k)) i

end Under

theorem excMod_comm (x y : SitedFieldEmbedding Ω K) (E : Ω.Sub ι) {θ} (p : 0 < θ) : excMod θ (x E) (y E) = excMod θ (y E) (x E) := by simpa using excMod_swap (y E) (x E) p

theorem under_of_near (h : ∀ ε > 0, ∃ X' Y', Under l X' Y' ∧ dist X X' ≤ ε ∧ ∀ i, dist (Y' i) (Y i) ≤ ε) : Under l X Y := fun θ p =>
  tendsto_order.2 ⟨fun _ q => .of_forall fun _ => q.trans_le (excMod_nonneg _ _), fun ε q => by
    obtain ⟨X', Y', u, a, b⟩ := h (ε / 3) (by positivity)
    filter_upwards [(u θ p).eventually_lt_const (u := ε / 3) (by positivity)] with i e
    linarith [excMod_le_add X (Y i) X' (Y' i) p, excess_le_dist₂ X X', excess_le_dist₂ (Y' i) (Y i), b i]⟩

def converging (l : Filter I) (y : I → SitedFieldEmbedding Ω K) (x : SitedFieldEmbedding Ω K) : SubField Ω :=
  have inf {ι : Type} [Finite ι] {E F : Ω.Sub ι} (a : Under l (x E) (y · E)) (b : Under l (x F) (y · F)) : Under l (x (E ⊓ F)) (y · (E ⊓ F)) :=
    .of_le (fun θ p => zero_add (0 : ℝ) ▸ (a θ p).add (b θ p)) (sub_self (exc (x E) (x F)) ▸ (tendsto_excMod_atTop (x E) (x F)).const_sub _) fun θ p i => by
      simp only [excMod_comm x _ _ p]
      grw [Hom.map_inf x.toHom, excMod_inf_le _ _ _ p]; gcongr <;> simp
  { Mem E := Under l (x E) (y · E)
    top := by simp [Under.refl]
    inf := inf
    map h := by simpa using h.map _
    comap {ι κ _ _ f E} h := by
      have e : E.comap f = ((⊤ : Ω.Sub ι).map (Mat.inl + Mat.inr.comp f) ⊓ Lin.Sub.prod ⊤ E).map .fst := by ext; aesop
      have := (inf (E := (⊤ : Ω.Sub ι).map (Mat.inl + Mat.inr.comp f)) (F := .prod ⊤ E) (by simp [Under.refl]) (by simpa using (Under.refl ⊤).prod h)).map .fst
      simpa only [e, Hom.map_map] using this
    closed _ _ := isClosed_of_closure_subset fun E h => under_of_near fun ε p =>
      let ⟨F, u, d⟩ := Metric.mem_closure_iff.1 h ε p
      ⟨_, _, u, by simpa using d.le, fun _ => by simpa [dist_comm] using d.le⟩
    perm_mem _ _ h := by simpa [Under] using h }

theorem tendsto_of_converging {y : I → SitedFieldEmbedding Ω K} {x} (h : ∀ E : Ω.Sub Unit, converging l y x E) : Tendsto y l (𝓝 x) :=
  tendsto_iff.2 fun E θ p => (h E θ p).congr fun _ => excMod_comm _ _ _ p

variable (l) in
def Approaches (y : I → Config K (Option α)) (x : Config K (Option α)) : Prop := ∀ (Y B) {θ s ε δ : ℝ}, 0 < θ → 0 < δ →
  (∃ᶠ i in l, ∃ Z, s ≤ (y i).countIn Y Z ∧ ε < excMod θ B Z) → ∃ Z, s - δ ≤ x.countIn Y Z ∧ ε ≤ exc B Z

variable [Complete K] {p : Pattern K A} {x : Family K A} {y : I → Family K A} {d d' : ℕ} {c c' : ℝ} (r : p.Regular x d c) (r' : ∀ i, p.Regular (y i) d' c')
  (a : ∀ t > 0, ∀ ν, Approaches l (fun i => p.config (y i) t ν) (p.config x t ν))
  (e : ∀ t : ℚ, (0 : ℝ) < t → ∀ ν : ℚ, ∀ s < (p.config x t ν).countIn p.mark ⊤, ∀ᶠ i in l, s < (p.config (y i) t ν).countIn p.mark ⊤)
include r r' a e

theorem under_step {s t : ℝ} (z : 0 ≤ s) (h : s < t) : Under l (p.step x s) fun i => p.step (y i) t := fun θ θ0 =>
  tendsto_order.2 ⟨fun _ q => .of_forall fun _ => q.trans_le (excMod_nonneg _ _), fun ε q => by
    obtain ⟨u, lo, hi⟩ := exists_rat_btwn h
    have u0 := z.trans_lt lo
    by_contra! f
    obtain ⟨ν, ν0, b⟩ := exists_rat_btwn (lt_min (mul_pos r.pos (sub_pos.2 lo)) (mul_pos (r' f.exists.choose).pos (sub_pos.2 hi)))
    rw [lt_min_iff] at b
    have m := r.mass_pos u0.le ν0 (by nlinarith [r.pos])
    obtain ⟨Z, k, w⟩ := a u u0 ν p.mark (p.step x s) θ0 (mul_pos m (div_pos q three_pos)) (ε := ε / 2) <|
      (f.and_eventually (e u u0 ν _ (sub_lt_self _ (mul_pos m (show 0 < ε / 9 by positivity))))).mono fun i f =>
        ⟨_, f.2.le.trans (Config.span_le.1 ((r' i).span_le_step u0.le ν0 b.2)).ge, (half_lt_self q).trans_le f.1⟩
    nlinarith [(r.fills_step ν0 b.1.le).mass_mul_excess_le_count_sub Z]⟩

theorem under_value : Under l (p.value x) fun i => p.value (y i) := under_of_near fun ε q => by
  obtain ⟨n, b, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const q).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk z
  have := p.slack_pos
  have lt (k : Fin n) : p.slack * (k / n) < p.slack * ((k + 2) / n) := by gcongr; simp
  refine ⟨_, _, ?_, (dist_comm ..).trans_le ((p.dist_mix_of_le (n := n) (fun _ => p.off_step x _) (fun k => p.step_mono x (lt k).le) fun _ => le_rfl).trans b),
    fun i => (p.dist_mix_of_le (n := n) (fun _ => p.off_step (y i) _) (fun _ => le_rfl) fun k => p.step_mono _ (lt k).le).trans b⟩
  obtain ⟨S, T, -, -, d, u, v⟩ := p.apart
  exact .mix _ (fun k => under_step r r' a e (by positivity) (lt k)) fun _ _ => On.indep (Pattern.on_step _ u _) (v _) d

end SteinbergForms.Cover.Points
