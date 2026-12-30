import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Modulus

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand Grand.Descent GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Far 𝔸 Matrix MeasureTheory GaussianFoundations.Lin.Sub
open Maass.Line (Problem)

variable {L Ω : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι κ Λ P : Type} [Finite ι] [Finite κ] {ε : ℝ} [Tensor Ω] [Complete Ω] [IsRich Ω]
  [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} {e : (Sht.line (matrices L) n).Ext C} {v : C.Var}
  [C.IsLine]

theorem eventually_modulus_le_gap (f : Formula (Const L) Pos Λ ι) (B : Λ → ℝ) (p : 0 < ε) : ∀ᶠ θ in shallow, ∀ c : Λ → Divisor (FarGroup n) (Fin n → 𝔸),
    (∀ l, bulk (c l).divisorProfile ≤ B l) → ∀ X, halfModulus₂ θ X ≤ f.gap (Sht.const _ n) (fun w l => (Sht.model (matrices L) n).kernels w (c l)) X + ε := by
  filter_upwards [eventually_mul_lt (∑ s, B (f.label s) / f.kind (f.frame s)) p] with θ l c b X
  refine (halfModulus_le_gap_add X (f.relabel id fun w l => ((c l).divisorProfile, w))).trans (add_le_add ?_ (le_trans ?_ l.le))
  · rw [← (Sht.isGeneric _ n).gap_emb, Sht.emb_model]; rfl
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => div_le_div_of_nonneg_right (b _) (f.kind _).2.le) θ.2.le

theorem tendsto_mul_shallow (c : Pos) : Tendsto (c * ·) shallow shallow := tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_shallow.const_mul c.1)

theorem tendsto_pt : Tendsto e.pt (cocompact _) (far (FarGroup n) P) := by
  convert (farAt_eq_cocompact C (e.pt 0) ▸ tendsto_comap : Tendsto (· • e.pt 0) (cocompact (FarGroup n)) (far (FarGroup n) P)).comp shift.map_cocompact.le
  ext1; simp [← map_smul]

variable (e v) in
def steady (σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)) : SubField Ω where
  Mem A := v.field A ∧ ∀ ε > 0, ∀ᶠ θ in shallow, ∀ᶠ u in cocompact _, ∃ X, dist (v.val (e.pt u) A) (e.emb X) + halfModulus₂ θ (σ X) ≤ ε
  top := ⟨Class.top _, fun ε p => (eventually_modulus_lt₂ ⊤ p).mono fun θ l => .of_forall fun u => ⟨⊤, by simpa [v.val_const _ (Class.top _)] using l.le⟩⟩
  inf {_ _ A B} := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨Class.inf _ a b, fun ε p => by
    have q : 0 < ε / 3 := by positivity
    filter_upwards [h _ q, k _ q] with θ h k
    filter_upwards [h, k, (tendsto_pt (e := e)).eventually ((v.tendsto_val_inf a b).eventually_le_const q)] with u ⟨X, h⟩ ⟨Y, k⟩ (l : dist (v.val (e.pt u) _) _ ≤ _)
    refine ⟨X ⊓ Y, ?_⟩
    grw [Hom.map_inf, Hom.map_inf, dist_triangle _ (v.val (e.pt u) A ⊓ v.val (e.pt u) B), l, dist_inf_inf, modulus_inf_le]; linarith⟩
  map {_ _ _ _ f A} := fun ⟨a, h⟩ => ⟨Class.map _ a, fun ε p => (h _ (half_pos p)).mono fun θ h => by
    filter_upwards [h, (tendsto_pt (e := e)).eventually ((v.tendsto_val_map a f).eventually_le_const (half_pos p))] with u ⟨X, h⟩ l
    refine ⟨X.map f, ?_⟩
    grw [Hom.map_map, Hom.map_map, dist_triangle _ ((v.val (e.pt u) A).map f), l, dist_map_le, modulus_map_le]; linarith⟩
  comap {_ _ _ _ f A} := fun ⟨a, h⟩ => ⟨Class.comap _ a, fun ε p => (h _ (half_pos p)).mono fun θ h => by
    filter_upwards [h, (tendsto_pt (e := e)).eventually ((v.tendsto_val_comap a f).eventually_le_const (half_pos p))] with u ⟨X, h⟩ l
    refine ⟨X.comap f, ?_⟩
    grw [Hom.map_comap, Hom.map_comap, dist_triangle _ ((v.val (e.pt u) A).comap f), l, dist_comap_le, modulus_comap_le]; linarith⟩
  closed ι _ := isClosed_of_closure_subset fun A m => by
    have a : v.field A := (v.field.closed ι).closure_subset (closure_mono (fun _ => And.left) m)
    refine ⟨a, fun ε p => ?_⟩
    obtain ⟨B, ⟨b, h⟩, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
    refine (h _ (half_pos p)).mono fun θ h => h.mono fun u ⟨X, l⟩ => ⟨X, ?_⟩
    linarith [dist_triangle (v.val (e.pt u) A) (v.val (e.pt u) B) (e.emb X), (v.val (e.pt u)).dist_le a b]
  perm_mem g A := fun ⟨a, h⟩ => ⟨v.field.perm_mem g a, fun ε p => (h ε p).mono fun θ h => h.mono fun u ⟨X, l⟩ =>
    ⟨perm g X, by simpa [(v.val _).map_perm g a, SitedFieldEmbedding.map_perm] using l⟩⟩

variable (h : IsOver e v) (f : C.IsFull)
include h f

theorem le_steady {σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)} (comm : ∀ ξ (X : Lin.Sub _ Unit), σ (Sht.flow _ n ξ X) = Sht.flow _ n ξ (σ X))
    {A : Ω.Sub Unit} (a : v.Subbundle₃ A) (ne : ¬v.const A) (m : steady e v σ A) : v.field ≤ steady e v σ := by
  refine h.field_le f a ne (fun ι _ B c => ?_) fun ξ k b B bd val => ⟨bd.1, fun ε p => ?_⟩
  · obtain ⟨X, rfl⟩ := e.emb.range_apply.1 (h.const_eq ▸ c)
    exact ⟨(v.const_iff.1 c).1.1, fun ε p => (eventually_modulus_lt₂ (σ X) p).mono fun θ l => .of_forall fun u => ⟨X, by simpa [v.val_const _ c] using l.le⟩⟩
  have t : Tendsto (fun u : Fin n → 𝔸 => (k : ℚ)⁻¹ • u + b) (cocompact _) (cocompact _) :=
    ((Homeomorph.smulOfNeZero (k : ℚ)⁻¹ (by simp)).trans (.addRight b)).map_cocompact.le
  refine ((tendsto_mul_shallow (Pos.exp ξ)⁻¹).eventually (m.2 ε p)).mono fun θ l => (t.eventually l).mono fun u ⟨X, l⟩ => ⟨Sht.flow _ n ξ X, ?_⟩
  rw [← modulus_flow₂ _ ξ, mul_inv_cancel_left] at l
  rwa [val, h.val_flow ξ a.1, ← h.flow_emb, (h.flow ξ).emb.dist_eq (v.const_iff.1 (v.const_val (h.rational _) a.1)).1.1 (v.const_iff.1 (h.const X)).1.1, comm]

theorem le_steady_id : v.field ≤ steady e v (.id _) := by
  have g := Sht.isGeneric (matrices L) n
  obtain ⟨γ, -, M, _, ne⟩ := g.isModel.exists_moving h (fun _ p => (exists_hasMany (matrices L) n p).imp fun _ m => m g) hasSlabs_unitBox
  have := Fintype.ofFinite M
  have mk := h.isMarking (Prod.map id (Sht.const (matrices L) n ·) '' M)
  have a := v.bdl_stepm_of_field mk (Class.top _) (5 / 8)
  refine le_steady h f (fun _ _ => rfl) a (fun c => ne fun y => by rw [v.val_const _ c, v.val_const _ c]) ⟨a.1, fun ε p => ?_⟩
  obtain ⟨η, q, k⟩ := g.isModel.exists_copies (j := Sht.const (matrices L) n) (I := M) (Λ := Option M) (half_pos p)
  obtain ⟨α, near, mass⟩ := ((gap_step mk (5 / 8) q).and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const (u := 5 / 8) (by norm_num)))).exists
  obtain ⟨N, k⟩ := k ⟨5 / 8, by norm_num⟩ _ mass
  filter_upwards [eventually_modulus_le_gap (n := n) (copies (jetFormula ⟨5 / 8, by norm_num⟩ some (fun m : M => m.1.2) none) N)
    (fun l => bulk (l.elim (α.about 0) (·.1.1)).divisorProfile) (half_pos p)] with θ l
  have far : ∀ᶠ y in far (FarGroup n) P, ∀ m ∈ pushed e (Prod.map id (Sht.const (matrices L) n ·) '' M), Disjoint (α.about y) m.1 :=
    (Set.toFinite _).eventually_all.2 fun m _ => Divisor.eventually_disjoint ..
  filter_upwards [(tendsto_pt (e := e)).eventually far] with u d
  obtain ⟨X, x⟩ := h.exists_val a.1 u
  have near := near _ d
  rw [← x, gap_pushed, Set.image_eq_range] at near
  have k := k (·.elim (α.about u) (·.1.1)) some (·.1.2) none X (by simp) near
  have l := l (·.elim (α.about u) (·.1.1)) (Option.forall.2 ⟨(le_of_eq (congrArg bulk (by ext; simp [sub_eq_add_neg]))).trans (bulk_shift (-u) _).le, fun _ => le_rfl⟩) X
  exact ⟨X, by rw [x, dist_self, zero_add]; exact l.trans (by linarith)⟩

theorem le_steady_mirror : v.field ≤ steady e v (mirror L n) := by
  obtain ⟨m⟩ : Nonempty (Mirror (matrices L) n) := inferInstance
  obtain ⟨t, u, S, R, b, r, no⟩ := Mirror.exists_value (matrices L) n
  obtain ⟨A, a, val⟩ := Mirror.exists_function m e v h.const_eq.ge h.frames b r
  replace val : Tendsto (fun ξ => dist (v.val (e.pt ξ) A) (e.emb (mirror L n (Mirror.value _ u S t ξ)))) (cocompact _) (𝓝 0) :=
    by simpa only [mirror_eq, Mirror.value] using val
  refine le_steady h f (σ := mirror L n) (fun ξ X => mirror_flow X ξ) a (fun c => ?_) ⟨a.1, fun ε p => ?_⟩
  · obtain ⟨X, rfl⟩ := e.emb.range_apply.1 (h.const_eq ▸ c)
    refine no (mirror L n X) (tendsto_iff_dist_tendsto_zero.2 (val.congr fun ξ => ?_))
    rw [v.val_const _ c, Emb.dist_eq, ← (mirror L n).dist_eq, mirror_mirror, dist_comm]
  have q : 0 < ε / 3 := by positivity
  obtain ⟨t', near⟩ := Formula.vote_exists_gap_mixture_lt b r q
  filter_upwards [eventually_modulus_le_gap (n := n) t' (fun E => volume.real (Prod.fst '' tsupport E)) q] with θ l
  filter_upwards [val.eventually_le_const q] with ξ d
  have l := l (·.divisorAtFrequency ((twist n).1 *ᵥ ξ)) (fun E => have c := E.hasCompactSupport_points.image continuous_fst
    measureReal_mono (closure_minimal (fun _ z => ⟨_, subset_tsupport E z, rfl⟩) c.isClosed) c.measure_ne_top) (Mirror.value _ u S t ξ)
  have near := near (Sht.const (matrices L) n) ((Sht.model (matrices L) n).kernelsAtFrequency ((twist n).1 *ᵥ ξ))
  refine ⟨mirror L n (Mirror.value _ u S t ξ), ?_⟩
  rw [mirror_mirror]; unfold Mirror.value at *; linarith

theorem modulus_values {A : Ω.Sub ι} (a : v.field A) {X : _ → _} (val : ∀ u, v.val (e.pt u) A = e.emb (X u)) (p : 0 < ε) :
    ∀ᶠ θ in shallow, ∀ u, modulus θ (X u) ≤ ε := by
  have q : 0 < ε / 8 := by positivity
  have far {σ} (m : steady e v σ A) : ∀ᶠ θ in shallow, ∀ᶠ u in cocompact _, halfModulus₂ θ (σ (X u)) ≤ ε / 8 :=
    (m.2 _ q).mono fun θ l => l.mono fun u ⟨Y, l⟩ => (modulus_le_dist_add _ (σ Y)).trans (by simpa [val] using l)
  obtain ⟨η, l, l'⟩ := ((far (le_steady_id h f a)).and (far (le_steady_mirror h f a))).exists
  obtain ⟨K, k, out⟩ := hasBasis_cocompact.eventually_iff.1 (l.and l')
  have c : Continuous X := e.emb.isometry.comp_continuous_iff.1 <| ((v.continuous_val a (e.pt 0)).comp shift.continuous).congr fun u => by simp [← val, ← map_smul]
  obtain ⟨s, -, fin, cover⟩ := (k.image c).finite_cover_balls q
  filter_upwards [tendsto_shallow.eventually_le_const η.2, fin.eventually_all.2 fun Y _ => eventually_modulus_lt Y q] with θ (le : θ ≤ η) near u
  by_cases m : u ∈ K
  · obtain ⟨Y, y, d⟩ := Set.mem_iUnion₂.1 (cover ⟨u, m, rfl⟩)
    linarith [near Y y, modulus_le_dist (θ := θ) (X u) Y, Metric.mem_ball.1 d]
  · unfold modulus; linarith [show halfModulus₂ η (X u) ≤ _ from (out m).1, (out m).2, modulus_mono₂ (X u) le, modulus_mono₂ (mirror L n (X u)) le]

omit h f in
theorem modulus_frame {U} (m : U ∈ (Sht.line (matrices L) n).frames) (α : Profile (FarGroup n)) (p : 0 < ε) :
    ∀ᶠ θ in shallow, ∀ u, modulus θ (U.K (α.about u)) ≤ ε := by
  obtain ⟨Ω, _, _, _, P, _, _, C, e, v, _, f, h⟩ := exists_over (Sht.line (matrices L) n) (Sht.isGeneric _ n).isFull_line
  exact modulus_values h f (v.subbundle_kernel (h.frames U m) α).1 (fun u => by rw [v.val_K _ (h.frames U m), e.K_about m]) p

end FormsAsCovers.Blur.Contact
