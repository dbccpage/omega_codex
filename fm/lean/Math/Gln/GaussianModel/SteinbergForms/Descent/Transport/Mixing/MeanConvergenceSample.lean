import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.StagePieces
import Gln.GaussianModel.SteinbergForms.Descent.Transport.TypeConvergence
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {k K : Lin} [Tensor k] [Tensor K] {I W ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {P : Set Site}

variable (k I P) in
structure Sample where
  (n R : ℕ)
  y : Fin R → I
  Z : Set Site
  m : Bool → Mean k (Fin R) P Z

def Sample.val (s : Sample k I P) (b : Bool) (x : I → k.Sub ι) : k.Sub ι := (s.m b).of fun a => x (s.y a)

variable (k 𝒰 P) in
def samples : Filter (Sample k I P) where
  sets := {F | ∃ (ι : Type) (_ : Finite ι) (x : I → k.Sub ι) (n : ℕ), (∀ y, On P (x y)) ∧ ∃ η > 0, ∃ U ∈ 𝒰, ∃ E ∈ shared P,
    ∀ s : Sample k I P, n ≤ s.n → (∀ a, s.y a ∈ U) → s.Z ∈ E → dist (s.val true x) (s.val false x) ≤ η → s ∈ F}
  univ_sets := ⟨Unit, inferInstance, ⊤, 0, fun _ => (On P).top, 1, one_pos, _, univ_mem, _, univ_mem, by simp⟩
  sets_of_superset := fun ⟨ι, i, x, n, o, η, p, U, u, E, e, h⟩ l => ⟨ι, i, x, n, o, η, p, U, u, E, e, fun s a b c d => l (h s a b c d)⟩
  inter_sets := fun ⟨_, _, x, n, o, _, p, _, u, _, e, h⟩ ⟨_, _, x', n', o', _, p', _, u', _, e', h'⟩ =>
    ⟨_, inferInstance, fun y => (x y).prod (x' y), n + n', fun y => (On P).prod (o y) (o' y), _, lt_min p p', _, inter_mem u u', _, inter_mem e e',
      fun s a b c d => by
        have k (b) : (s.val b fun y => (x y).prod (x' y)) = (s.val b x).prod (s.val b x') := by simp only [Sample.val, Mean.of, Partition.mix_prod, Lax.map_prod]
        rw [k, k, le_min_iff] at d
        exact ⟨h s (by omega) (fun a => (b a).1) c.1 (by simpa using (dist_map_le .fst ..).trans d.1),
          h' s (by omega) (fun a => (b a).2) c.2 (by simpa using (dist_map_le .snd ..).trans d.2)⟩⟩

theorem tendsto_sample : Tendsto (fun s : Sample k I P => (s.n, s.Z)) (samples k 𝒰 P) (atTop ×ˢ shared P) := .prodMk
  (tendsto_atTop.2 fun n => ⟨Unit, inferInstance, ⊤, n, fun _ => (On P).top, 1, one_pos, _, univ_mem, _, univ_mem, fun _ h _ _ _ => h⟩)
  fun _ e => ⟨Unit, inferInstance, ⊤, 0, fun _ => (On P).top, 1, one_pos, _, univ_mem, _, e, fun _ _ _ h _ => h⟩

theorem eventually_samples_forall {p : I → Prop} (h : ∀ᶠ y in 𝒰, p y) : ∀ᶠ s in samples k 𝒰 P, ∀ a, p (s.y a) :=
  ⟨Unit, inferInstance, ⊤, 0, fun _ => (On P).top, 1, one_pos, _, h, _, univ_mem, fun _ _ h _ _ => h⟩

theorem samples_on (x : I → k.Sub ι) [HasLim x] : ∀ᶠ s in samples k 𝒰 P, ∀ a, On (P ∪ s.Z) (x (s.y a)) := by
  obtain ⟨S, c, o⟩ := HasLim.exists_on x
  exact tendsto_sample.snd.eventually (p := fun Z => ∀ y, On (P ∪ Z) (x y)) ⟨S \ P, fun _ => And.right, c.mono Set.sdiff_subset,
    fun Z l y => On.mono (o y) (Set.sdiff_subset_iff.1 l)⟩ |>.mono fun _ h _ => h _

theorem tendsto_dist_val (b) (x y : I → k.Sub ι) [HasLim x] [HasLim y] :
    Tendsto (fun s => dist (s.val b x) (s.val b y)) (samples k 𝒰 P) (𝓝 (dist (ulim 𝒰 x) (ulim 𝒰 y))) := by
  refine (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε pos => ?_
  filter_upwards [samples_on x, samples_on y, eventually_samples_forall ((nhds_basis_Icc_pos _).tendsto_right_iff.1 (tendsto_dist_ultralimit 𝒰 x y) ε pos)] with s p q h
  simp only [Sample.val, Mean.of]
  rw [Emb.dist_eq, Partition.dist_mix _ (fun a => Mean.off _ (p a)) fun a => Mean.off _ (q a)]
  exact ⟨Partition.le_mean _ fun a _ => (h a).1, Partition.mean_le _ fun a _ => (h a).2⟩

variable {l : Filter W} {f : W → Sample k I P} (t : Tendsto f l (samples k 𝒰 P)) (i : SitedFieldEmbedding k K) (b : Bool)

def track : Tracking K (FieldUltrapower 𝒰 k) l where
  rel X x := ∃ r, HasLim r ∧ ulim 𝒰 r = X ∧ Tendsto (fun w => dist (x w) (i ((f w).val b r))) l (𝓝 0)
  top := ⟨fun _ => ⊤, inferInstance, by simp, by simp only [Sample.val, Mean.of_const _ (On _).top]; simpa using tendsto_const_nhds⟩
  inf := by
    rintro ι _ _ _ x y ⟨r, _, rfl, p⟩ ⟨s, _, rfl, q⟩
    refine ⟨fun n => r n ⊓ s n, inferInstance, by simp, squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) (add_zero (0 : ℝ) ▸ p.add q)⟩
    simp only [Sample.val, Mean.of_inf, Hom.map_inf]; exact dist_inf_inf ..
  map := by
    rintro ι κ _ _ g _ x ⟨r, _, rfl, p⟩
    refine ⟨fun n => (r n).map g, inferInstance, by simp, squeeze_zero' (by simp) ((t.eventually (samples_on r)).mono fun w o => ?_) p⟩
    simp only [Sample.val, Mean.of_map _ o, Hom.map_map]; exact dist_map_le ..
  comap := by
    rintro ι κ _ _ g _ x ⟨r, _, rfl, p⟩
    refine ⟨fun n => (r n).comap g, inferInstance, by simp, squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) p⟩
    simp only [Sample.val, Mean.of_comap, Hom.map_comap]; exact dist_comap_le ..
  rk := by
    rintro ι _ _ x ⟨r, _, rfl, p⟩
    have := (tendsto_dist_val b (fun _ => ⊥) r).comp t
    simp only [Sample.val, Mean.of_const _ (On _).bot, ultralimit_bot, dist_of_le bot_le, rk_bot, sub_zero] at this
    refine this.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) p)
    simpa [Real.dist_eq, abs_sub_comm, Sample.val] using abs_rk_sub_le (x w) (i ((f w).val b r))
  near {ι _ X x} h := by
    obtain ⟨r, _, rfl⟩ := exists_ultralimit_eq X
    refine ⟨r, ‹_›, rfl, Metric.tendsto_nhds.2 fun ε pos => ?_⟩
    obtain ⟨_, y, ⟨s, _, rfl, q⟩, d, e⟩ := h (ε / 3) (by positivity)
    filter_upwards [e, (q.add ((tendsto_dist_val b s r).comp t)).eventually_lt_const (u := 2 * ε / 3) (by rw [dist_comm]; linarith)] with w a c
    have := dist_triangle4 (x w) (y w) (i ((f w).val b s)) (i ((f w).val b r))
    simp at this c ⊢; linarith
  unbounded := ⟨_, tendsto_sample.fst.comp t⟩

theorem track_val (r : I → k.Sub ι) [HasLim r] : (track t i b).rel (ulim 𝒰 r) fun w => i ((f w).val b r) := ⟨r, ‹_›, rfl, by simpa using tendsto_const_nhds⟩

theorem track_const {X : k.Sub ι} (o : On Pᶜ X) : (track t i b).rel (ulim 𝒰 fun _ => X) fun _ => i X :=
  ⟨_, inferInstance, rfl, tendsto_const_nhds.congr' (((tendsto_sample.snd.comp t).eventually (shared_on o)).mono fun _ o => by
    simp only [Sample.val, Mean.of_const _ o, dist_self])⟩

theorem tendsto_agree [Complete k] {j : SitedFieldEmbedding k (FieldUltrapower 𝒰 k)} (diag : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), j X = ulim 𝒰 fun _ => X) (r : I → k.Sub ι) [HasLim r]
    (h : plain j (On Pᶜ) P (ulim 𝒰 r)) : Tendsto (fun s => dist (s.val true r) (s.val false r)) (samples k 𝒰 P) (𝓝 0) := by
  let T := track (tendsto_id (x := samples k 𝒰 P)) (.id k)
  let C : Class (FieldUltrapower 𝒰 k) := ⟨fun X => ∃ x, ∀ b, (T b).rel X x, ⟨_, fun b => (T b).top⟩, fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, fun b => (T b).inf (p b) (q b)⟩,
    fun ⟨_, p⟩ => ⟨_, fun b => (T b).map _ (p b)⟩, fun ⟨_, p⟩ => ⟨_, fun b => (T b).comap _ (p b)⟩⟩
  obtain ⟨x, p⟩ : C (ulim 𝒰 r) := by
    refine plain_le (R := C) (fun _ _ => closure_subset_iff_isClosed.1 fun X h => ?_) (fun _ _ X o => ?_) (fun _ _ X o => by rw [diag]; exact ⟨_, fun b => track_const _ (.id k) b o⟩) h
    · obtain ⟨r, _, rfl⟩ := exists_ultralimit_eq X
      refine ⟨fun s => s.val true r, fun b => (T b).near fun ε pos => ?_⟩
      obtain ⟨Y, ⟨y, p⟩, d⟩ := Metric.mem_closure_iff.1 h ε pos
      exact ⟨Y, y, p b, d.le, ((T true).dist (track_val _ _ _ r) (p true)).eventually_le_const d⟩
    obtain ⟨r, _, o', rfl⟩ := exists_ultralimit_on o
    refine ⟨_, Bool.rec ⟨r, ‹_›, rfl, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η pos => ?_⟩ (track_val _ _ _ r)⟩
    exact ⟨_, ‹_›, r, 0, o', η, pos, _, univ_mem, _, univ_mem, fun _ _ _ _ h => by simpa⟩
  have := ((T true).dist (track_val _ _ _ r) (p _)).add ((T false).dist (p _) (track_val _ _ _ r))
  rw [dist_self, add_zero] at this; exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) this

end SteinbergForms.Descent.Transport
