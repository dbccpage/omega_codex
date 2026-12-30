import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ApproximateEmbeddingLimit
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Span
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {A E : Bundle Λ} {W ε : ℝ} {N N' Δ Δ' δ : Λ} {Y Z : E.Lat} {R : E.Sub}

namespace Terms

variable (Θ : Terms E W ε)

def lat (N : Λ) (Y : E.Lat) : E.Lat := supOver (N +ᵥ E.o) Θ.s fun j => Term.lat (Θ.tensor j) (Θ.line j) N Y

theorem lat_sup (hY : N +ᵥ E.o ≤ Y) (hZ : N' +ᵥ E.o ≤ Z) : Θ.lat (N ⊔ N') (Y ⊔ Z) = Θ.lat N Y ⊔ Θ.lat N' Z := by
  simp only [lat, Term.lat_sup _ _ hY hZ, Lat.sup_vadd, supOver_sup]

theorem lat_vadd (δ N : Λ) (Y : E.Lat) : Θ.lat (δ + N) (δ +ᵥ Y) = δ +ᵥ Θ.lat N Y := by
  simp only [lat, Term.lat_vadd, add_vadd]
  exact (map_supOver _ (Lat.vadd_sup δ)).symm

theorem lat_red (h : 0 ≤ δ) (S : E.Sub) : Θ.lat (-δ) (S.red δ) = Overlap.redSum δ Θ.s (Θ.term S) :=
  supOver_congr fun _ _ => Term.lat_red _ _ h S

theorem lat_le (h : N +ᵥ E.o ≤ Y) (h' : Y ≤ δ +ᵥ E.o) : Θ.lat N Y ≤ δ +ᵥ E.o :=
  supOver_le_iff.2 ⟨h.trans h', fun _ _ => Term.lat_le _ _ h h'⟩

theorem val_lat_sub_le (h : N +ᵥ E.o ≤ Y) (le : Y ≤ Z) : val (Θ.lat N Z) - val (Θ.lat N Y) ≤ W * (val Z - val Y) := by
  refine (val_supOver_le (X := Θ.lat N Y) base_le_supOver (fun _ => le_supOver)
    fun j _ => Term.lat_mono (Θ.tensor j) (Θ.line j) le N).trans ?_
  simp only [Term.val_lat _ _ h, Term.val_lat _ _ (h.trans le), add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, ← Finset.sum_mul, Θ.weight, le_rfl]

theorem slopeDeficit_le [E.IsNeutral] (fin : R.FinDeg) (h : N +ᵥ E.o ≤ Y) (a : ℝ) :
    slopeDeficit (Θ.lat N Y).deg ⊥ (Θ.sub R) a ≤ W * slopeDeficit Y.deg ⊥ R a := by
  have fins (j) : (Θ.term R j).FinDeg := (Tensor.finDeg_left _ fin).inf (Tensor.finDeg_right _ (Θ.degGE j).1)
  have sum (s : Finset ℕ) : slopeDeficit (Θ.lat N Y).deg ⊥ (s.sup (Θ.term R)) a ≤
      ∑ j ∈ s, slopeDeficit (Θ.lat N Y).deg ⊥ (Θ.term R j) a := by
    induction s using Finset.cons_induction with
    | empty => exact (SlopesGE.refl .bot).slopeDeficit_eq.le
    | cons j s hj ih =>
      rw [Finset.sup_cons, Finset.sum_cons]
      exact (slopeDeficit_sup_le _ (.bot (fins j)) (.bot (Overlap.finDeg fun j _ => fins j)) a).trans (by linarith)
  refine (sum Θ.s).trans ((Finset.sum_le_sum fun j hj => Term.slopeDeficit_le (Θ.tensor j) (Θ.degGE j) fin h
    (le_supOver (Y := fun j => Term.lat (Θ.tensor j) (Θ.line j) N Y) hj) a).trans ?_)
  rw [← Finset.sum_mul, Θ.weight]

end Terms

structure Supported (R : E.Sub) (N Δ : Λ) (Y : E.Lat) : Prop where
  nonneg : 0 ≤ Δ
  neg_le : -Δ ≤ N
  depth_le : N ≤ Δ
  ge : N +ᵥ E.o ≤ Y
  le : Y ≤ R.cut (Δ +ᵥ E.o) (N +ᵥ E.o)

namespace Supported

theorem boundedBy (h : Supported R N Δ Y) : Y.BoundedBy Δ :=
  ⟨h.nonneg, (Lat.vadd_le_vadd h.neg_le le_rfl).trans h.ge, h.le.trans (R.cut_le (Lat.vadd_le_vadd h.depth_le le_rfl))⟩

theorem sup (h : Supported R N Δ Y) (k : Supported R N' Δ' Z) : Supported R (N ⊔ N') (Δ ⊔ Δ') (Y ⊔ Z) := by
  refine ⟨le_sup_of_le_left h.nonneg, le_sup_of_le_left ((neg_le_neg le_sup_left).trans h.neg_le),
    sup_le_sup h.depth_le k.depth_le, ?_, ?_⟩ <;> simp only [Lat.sup_vadd]
  exacts [sup_le_sup h.ge k.ge, sup_le (h.le.trans (Sub.cut_mono le_rfl le_sup_left le_sup_left))
    (k.le.trans (Sub.cut_mono le_rfl le_sup_right le_sup_right))]

theorem vadd (h : Supported R N Δ Y) (δ : Λ) : Supported R (δ + N) (|δ| + Δ) (δ +ᵥ Y) := by
  refine ⟨add_nonneg (abs_nonneg δ) h.nonneg, neg_add |δ| Δ ▸ add_le_add (_root_.neg_le.1 (neg_le_abs δ)) h.neg_le,
    add_le_add (le_abs_self δ) h.depth_le, by simpa [add_vadd] using h.ge, (Lat.vadd_le_vadd le_rfl h.le).trans ?_⟩
  rw [Sub.vadd_cut, add_vadd, add_vadd]
  exact Sub.cut_mono le_rfl (Lat.vadd_le_vadd (le_abs_self δ) le_rfl) le_rfl

variable {e : Subquotient A E}

theorem lat_sup_of_le (h : Supported (e.sub ⊤) N Δ Y) (le : N +ᵥ E.o ≤ Z) : e.lat (Y ⊔ Z) = e.lat Y ⊔ e.lat Z := by
  have self := inf_eq_right.2 h.le
  rw [Sub.cut_inf _ _ h.ge, inf_eq_right.2 h.boundedBy.le] at self
  conv_lhs => rw [← self, Sub.cut_sup, sup_eq_right.2 le, e.lat_cut, Sub.top_cut]

theorem lat_sup (h : Supported (e.sub ⊤) N Δ Y) (k : Supported (e.sub ⊤) N' Δ' Z) :
    e.lat (Y ⊔ Z) = e.lat Y ⊔ e.lat Z := by
  rw [← sup_eq_left.2 (h.sup k).ge, sup_assoc,
    h.lat_sup_of_le (le_sup_of_le_right (Lat.vadd_le_vadd le_sup_left le_rfl)),
    k.lat_sup_of_le (Lat.vadd_le_vadd le_sup_right le_rfl), ← sup_assoc, sup_eq_left, e.lat_vadd, Lat.sup_vadd,
    ← e.lat_vadd, ← e.lat_vadd]
  exact sup_le_sup (e.lat_mono h.ge) (e.lat_mono k.ge)

theorem val_eq (h : Supported (e.sub ⊤) N Δ Y) (bot : e.sub ⊥ = ⊥) :
    val Y - size N * E.dim = e.ratio * (val (e.lat Y) - size N * A.dim) := by
  have := e.relVal_lat_of_window (Lat.vadd_le_vadd h.depth_le le_rfl) (Y := Y) (Z := N +ᵥ E.o)
    ⟨by simpa [bot] using h.ge, h.le⟩ ⟨by simp [bot], h.ge.trans h.le⟩
  rw [relVal_of_ge h.ge, relVal_of_ge (e.lat_mono h.ge)] at this
  simpa using this.symm

theorem val_amplify (h : Supported R N Δ Y) (Θ : Terms E W ε) (dim : E.dim = 1) (le : W * val R ≤ 1) :
    val (Θ.lat N Y) - size N ≤ W * (val Y - size N) ∧
      W * (val Y - size N) - ε * (size Δ - size N) ≤ val (Θ.lat N Y) - size N := by
  have pos := sub_nonneg.2 h.depth_le
  have h₁ := Θ.val_lat_sub_le le_rfl h.ge
  have h₂ := val_mono (Θ.lat_le (N := N) le_rfl le_rfl)
  have h₃ := Θ.val_lat_sub_le h.ge h.le
  have h₄ : _ ≤ Overlap.spanMod _ Θ.s (Θ.term R) := Θ.spans R pos
  have h₅ := Θ.lat_vadd Δ (-(Δ - N)) (R.red (Δ - N))
  rw [Θ.lat_red pos, show Δ + -(Δ - N) = N by abel] at h₅
  rw [show R.cut (Δ +ᵥ E.o) (N +ᵥ E.o) = Δ +ᵥ R.red (Δ - N) by simp [Sub.red, Sub.vadd_cut, vadd_vadd], h₅] at h₃
  simp only [Lat.val_vadd, val_o, Sub.val_red pos, Overlap.spanMod, min_eq_right le, dim, size_sub] at h₁ h₂ h₃ h₄
  constructor <;> linarith

end Supported

theorem Ground.nonempty_nearEmbedding {G : Ground Λ} (e : Subquotient A G.toBundle) (bot : e.sub ⊥ = ⊥)
    (shift : e.shift = 0) (dim : A.dim = 1) (hε : 0 < ε) : Nonempty (NearEmbedding A G.toBundle (4 * ε)) := by
  have pos := e.ratio_pos
  obtain ⟨W, le, ge, ⟨Θ⟩⟩ := G.exists_terms (one_div_pos.2 pos).le hε
  have hval (X) : val (e.sub X) = e.ratio * val X := by simpa [bot] using e.val_sub X
  have hdeg (Y : G.Lat) {X : A.Sub} (h : X.FinDeg) : Y.deg (e.sub X) = e.ratio * (e.lat Y).deg X := by
    simpa [bot, shift] using e.lat_deg_sub Y h
  have top : val (e.sub ⊤) = e.ratio := by rw [hval, A.val_top, dim, mul_one]
  rw [le_div_iff₀ pos] at le
  rw [sub_le_iff_le_add, div_le_iff₀ pos] at ge
  have one : e.ratio ≤ 1 := top ▸ (val_mono le_top).trans G.dim_eq.le
  replace ge : 1 - ε ≤ W * e.ratio := by nlinarith
  have up {x} (h : 0 ≤ x) : W * (e.ratio * x) ≤ x := by nlinarith
  have down {x y} (h : 0 ≤ x) (h' : x ≤ y) : x - ε * y ≤ W * (e.ratio * x) := by nlinarith
  have near (X) : |val (Θ.sub (e.sub X)) - val X| ≤ 4 * ε := by
    have h₀ := CompleteMetricLattice.val_nonneg X
    have h₁ : val X ≤ 1 := (val_mono le_top).trans dim.le
    have h₂ := Θ.le_val (e.sub X)
    rw [hval, min_eq_right ((up h₀).trans h₁)] at h₂
    rw [abs_le]; constructor <;> linarith [up h₀, down h₀ h₁, hval X ▸ Θ.val_le (e.sub X)]
  have low {N Δ U} (h : Supported (e.sub ⊤) N Δ U) : -Δ +ᵥ G.o ≤ Θ.lat N U :=
    (Lat.vadd_le_vadd h.neg_le le_rfl).trans base_le_supOver
  refine ⟨fun X => Θ.sub (e.sub X), fun Δ Y Z => ∃ N U, Supported (e.sub ⊤) N Δ U ∧ e.lat U = Y ∧ Θ.lat N U = Z,
    fun _ _ => by rw [map_sup, Θ.sub_sup], near, fun {X} h => ?_, fun {Δ Y} h => ?_, ?_, ?_, ?_, ?_,
    fun {δ} h X => ?_, ?_⟩
  · have fin := e.finDeg_sub.2 h
    have deg : (e.sub X).deg = e.ratio * X.deg := by simpa using hdeg G.o h
    have k := Θ.degGE_sub ⟨fin, deg.ge⟩
    have neg : 0 ≤ -X.deg := by nlinarith [IsNeutral.deg_nonpos fin]
    exact ⟨k.1, by linarith [k.2, up neg]⟩
  · obtain ⟨U, hU, eq⟩ := e.exists_lat_window (Lat.vadd_le_vadd (neg_le_self h.nonneg) (le_refl G.o)) (Y := Y)
      (by simp [h.ge, h.le])
    exact ⟨_, -Δ, U, ⟨h.nonneg, le_rfl, neg_le_self h.nonneg, (Sub.le_cut ..).trans hU.1, hU.2⟩, eq, rfl⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩
    exact ⟨⟨h.nonneg, by simpa using e.lat_mono h.boundedBy.ge, by simpa using e.lat_mono h.boundedBy.le⟩,
      h.nonneg, low h, Θ.lat_le h.ge h.boundedBy.le⟩
  · rintro Δ _ _ Δ' _ _ ⟨N, U, h, rfl, rfl⟩ ⟨N', U', k, rfl, rfl⟩
    exact ⟨_, _, h.sup k, h.lat_sup k, Θ.lat_sup h.ge k.ge⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩ δ
    exact ⟨_, _, h.vadd δ, e.lat_vadd δ U, Θ.lat_vadd δ N U⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩
    have eq := h.val_eq bot
    have k := h.val_amplify Θ G.dim_eq (by rwa [top])
    rw [dim, G.dim_eq, mul_one] at eq
    rw [eq] at k
    have h₀ : 0 ≤ val (e.lat U) - size N := by simpa [dim] using val_mono (e.lat_mono h.ge)
    have h₁ : val (e.lat U) - size N ≤ size Δ - size N := by simpa [dim] using val_mono (e.lat_mono h.boundedBy.le)
    have h₂ := mul_le_mul_of_nonneg_left (size_mono h.neg_le) hε.le
    rw [size_neg] at h₂
    rw [abs_le]; constructor <;> linarith [k.1, k.2, up h₀, down h₀ h₁]
  · exact ⟨_, ⟨-δ, (e.sub X).red δ, ⟨h, le_rfl, neg_le_self h, Sub.le_red ..,
      Sub.cut_mono (e.sub_le_sub.2 le_top) (Lat.le_vadd h _) le_rfl⟩, e.lat_red δ X, Θ.lat_red h _⟩, Overlap.redSum_le ..⟩
  rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩ X hX
  have fin := e.finDeg_sub.2 .top
  have finF := (Θ.degGE_sub ⟨fin, le_rfl⟩).1
  obtain ⟨X₀, h₀⟩ : ∃ X₀, e.sub X₀ = harderNarasimhanStep U.deg ⊥ (e.sub ⊤) 0 := ⟨_, e.sub_res_of_mem (bot.le.trans bot_le) harderNarasimhanStep_le⟩
  have fin₀ : X₀.FinDeg := e.finDeg_sub.1 (h₀ ▸ finDeg_harderNarasimhanStep)
  have deficit : slopeDeficit U.deg ⊥ (e.sub ⊤) 0 = e.ratio * ((e.lat U).deg X₀ - (e.lat U).deg ⊤) := by
    rw [slopeDeficit_eq_harderNarasimhanStep _ (.bot fin), ← h₀, hdeg U fin₀, hdeg U .top]; ring
  have h₁ := (le_slopeDeficit _ 0 (hX.inf finF) bot_le inf_le_right).trans (Θ.slopeDeficit_le fin h.ge 0)
  have h₂ := up (nonneg_of_mul_nonneg_right (slopeDeficit_nonneg.trans deficit.le) pos)
  have h₃ := (Θ.lat N U).deg_supermodular hX finF
  have h₄ := Lat.le_vol_sub_of_vadd_le (low h) (le_top (a := X ⊔ Θ.sub (e.sub ⊤)))
  have h₅ : 1 - val (X ⊔ Θ.sub (e.sub ⊤)) ≤ 4 * ε := by
    linarith [(abs_le.1 (near ⊤)).1, A.val_top, val_mono (le_sup_right (a := X) (b := Θ.sub (e.sub ⊤)))]
  refine ⟨X₀, fin₀, ?_⟩
  rw [deficit] at h₁
  simp only [Lat.deg, IsNeutral.deg_top, size_neg, val_top, G.dim_eq] at h₁ h₂ h₃ h₄ ⊢
  linarith [IsNeutral.deg_nonpos (hX.sup finF), mul_le_mul_of_nonneg_left h₅ (size_nonneg h.nonneg)]

end FontaineMazurTheory
