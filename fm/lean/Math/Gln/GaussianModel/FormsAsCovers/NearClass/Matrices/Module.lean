import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Swap
import Gln.GaussianModel.AllRanks.LefschetzLift.AmbientSpaces
import Gln.GaussianModel.AllRanks.Variety.Mixture

noncomputable section
namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R G : Type} [OpField K] [OpField F] [OpField R] [Consts K F] (C : Cells K F G) (σ : F →+* R) {j : K →ₒ R} {O T : Set Site} {η r : ℝ}

abbrev cst : K →+* R := σ.comp (emb K F).toRingHom

structure IsSeed (M : R) (r : ℝ) (k : C.ι) (Q : R) : Prop where
  idem : Q * Q = Q
  lies : Lies (Set.range odd) Q
  sub : M * Q = Q
  le : ‖Q‖ ≤ r * ‖C.p k‖

def pad (i : C.ι) (v : G) : F := C.e i * emb K F (C.V v)

def link (x : (C.ι × K × K) × C.ι) : F := emb K F (C.p x.1.1) * C.g • C.e x.2 * emb K F (x.1.2.2 * C.g • C.p x.1.1)

theorem lies_pad (i v) : Lies C.S (C.pad i v) := on_mul (C.lies_e i) (on_emb (C.lies_V v))

variable {C σ}

theorem odd_off : Set.range odd ⊆ (even '' T)ᶜ := (disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left

section
variable (A : IsAmbient j σ O)
include A

theorem lies_cst {a : K} (h : Lies T a) : Lies (even '' T) (cst σ a) :=
  ((A.lies (on_emb h)).inter (A.const a ▸ lies_ev _)).mono fun _ k => k.1.resolve_left fun m => Set.disjoint_left.1 disjoint_halves k.2 (A.subset m)

theorem lies_off {s : F} (h : Lies Tᶜ s) : Lies (even '' T)ᶜ (σ s) :=
  (A.lies h).mono (Set.union_subset (A.subset.trans odd_off) (Set.image_compl_subset even.injective))

namespace IsSeed
variable {M Q : R} {k : C.ι} (h : C.IsSeed M r k Q)
include h

theorem apart (a : K) : cst σ a ⫫ Q := (lies_cst A (Nominal.lies a)).apart (h.lies.mono odd_off) disjoint_compl_right

theorem mul_cst (s : F) (a : K) : σ s * Q * cst σ a = σ (s * emb K F a) * Q := by rw [mul_assoc, ← (h.apart A a).commute, map_mul, mul_assoc]; rfl

theorem rank_cst (a : K) : ‖cst σ a * Q‖ ≤ ‖a‖ * (r * ‖C.p k‖) := by grw [(h.apart A a).rank_mul, norm_hom, h.le]

theorem near (y : R) (a b : K) : ‖y * Q * cst σ a‖ ≤ ‖y * Q * cst σ b‖ + ‖a - b‖ * (r * ‖C.p k‖) := by
  grw [← h.rank_cst A, (h.apart A _).commute.eq, ← rank_mul_le_right y (Q * _), ← mul_assoc, map_sub, mul_sub]
  exact norm_le_insert' ..

end IsSeed

theorem Small.seed {x : C.ι → F} (h : C.Small η x) (M : R) (r : ℝ) :
    ∀ᶠ k in C.thin, ∀ ⦃Q⦄, C.IsSeed M r k Q → ‖σ (x k) * Q‖ ≤ (r + 1) * η * ‖C.p k‖ := by
  obtain ⟨z, l, b⟩ := h
  filter_upwards [b] with k ⟨y, b⟩ Q s
  have := (norm_nonneg _).trans s.le
  rw [show σ (x k) * Q = σ (x k - y * emb K F z) * Q + σ y * (cst σ z * Q) by simp [sub_mul, mul_assoc]]
  grw [norm_add_le, rank_mul_le_right (σ y), s.rank_cst A, rank_mul_le_left _ Q, norm_hom, b, l]; linarith

end

variable [AddCommGroup G] [PartialOrder G] {M N : G → R} {t u v w d : G}

variable (C σ) in
structure IsModule (T : Set Site) (M : G → R) : Prop where
  idem (v : G) : M v * M v = M v
  lies (v : G) : Lies (Set.range odd ∪ even '' T) (M v)
  keeps {v w : G} {η : ℝ} : 0 ≤ v → 0 ≤ w → v + w ≤ C.top → 0 < η → ∀ᶠ i in C.thin, ‖(1 - M (v + w)) * σ (C.pad i w) * M v‖ ≤ η * ‖C.p i‖

theorem IsModule.off (h : C.IsModule σ T N) {U} (d : Disjoint U T) (v) : Lies (even '' U)ᶜ (N v) :=
  (h.lies v).mono (Set.union_subset odd_off ((Set.disjoint_image_iff even.injective).2 d).subset_compl_left)

variable (A : IsAmbient j σ O)
include A

theorem IsModule.seed (h : C.IsModule σ ∅ M) (a : 0 ≤ v) (l : v ≤ C.top) (p : 0 < η) (r : ℝ) :
    ∀ᶠ k in C.thin, ∀ ⦃Q⦄, C.IsSeed (M 0) r k Q → ‖(1 - M v) * (σ (C.g • C.pad k v) * Q)‖ ≤ η * ‖C.p k‖ := by
  obtain ⟨g, e, f⟩ := Lift.exists_even C.g
  filter_upwards [h.keeps le_rfl a (by simpa) p] with k b Q s
  have fix v : g • M v = M v := (h.lies v).fixed fun t m => f t (by simpa using m)
  rw [← Laurent.rank_smul g] at b
  simp only [smul_mul', smul_sub, smul_one, fix, A.smul e fun t m => f t (A.subset m), zero_add] at b
  rw [← s.sub, ← mul_assoc, ← mul_assoc]; exact (rank_mul_le_left ..).trans b

namespace Symmetric
variable (h : C.Symmetric)
include h

theorem rank_mul_pad {y : R} (o : Lies (even '' (C.g '' C.S))ᶜ y) (k v) (Q : R) : ‖y * (σ (C.g • C.pad k v) * Q)‖ ≤ ‖y‖ * ‖C.p k‖ := by
  have e : σ (C.g • C.pad k v) = cst σ (C.g • C.p k) * σ (C.g • C.pad k v) := by
    refine .trans ?_ (map_mul σ (emb K F _) _)
    rw [map_smul (emb K F), ← smul_mul', pad, ← mul_assoc, h.target]
  rw [e, mul_assoc, ← mul_assoc]
  exact (rank_mul_le_left ..).trans (by rw [(o.apart (lies_cst A ((C.lies_p k).image _)) disjoint_compl_left).rank_mul, norm_hom, Laurent.rank_smul])

theorem value (a : 0 ≤ v) (b : 0 ≤ w) (l : v + w ≤ C.top) (p : 0 < η) (M : R) (r : ℝ) : ∀ᶠ x in (C.jets T).curry C.thin, ∀ ⦃Q⦄, C.IsSeed M r x.2 Q →
    ‖σ (C.link x) * Q * cst σ (x.1.2.1 * C.pairs v w) - σ (C.pad x.1.1 w) * (σ (C.g • C.pad x.2 v) * Q)‖ ≤ 2 * (r + 1) * η * (‖C.p x.1.1‖ * ‖C.p x.2‖) := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_jets, eventually_swaps a b l p] with ⟨i, m, θ⟩ ⟨e, _⟩ ⟨s, s'⟩
  filter_upwards [((s.value s').left fun _ => emb K F (C.p i)).seed A M r] with k n Q q
  dsimp only at *
  rw [q.mul_cst A, ← mul_assoc (σ _), ← map_mul, ← sub_mul, ← map_sub]
  refine le_trans (le_of_eq ?_) ((n q).trans (by linarith))
  have c := (C.apart (on_emb (F := F) (C.lies_V w)) (C.lies_pad k v)).commute
  rw [link, mul_assoc _ (emb K F _), ← map_mul, mul_assoc θ, ← mul_assoc _ m, e, pad, mul_assoc (C.e i), c.eq]
  simp only [pad, pairs, map_mul (emb K F), map_smul (emb K F), smul_mul', mul_sub, sub_mul, ← mul_assoc, h.target]

theorem keeps (k : C.IsModule σ T N) (d : Disjoint (C.g '' C.S) T) (a : 0 ≤ v) (b : 0 ≤ w) (l : v + w ≤ C.top) (p : 0 < η) (M : R) (r : ℝ) (T' : Set Site) :
    ∀ᶠ x in (C.jets T').curry C.thin, ∀ ⦃Q⦄, C.IsSeed M r x.2 Q → ∀ X, ‖(1 - N (v + w)) * (σ (C.link x) * Q) * (cst σ (x.1.2.1 * C.pairs v w) * X)‖ ≤
      (2 * r + 3) * η * (‖C.p x.1.1‖ * ‖C.p x.2‖) + ‖(1 - N v) * (σ (C.g • C.pad x.2 v) * Q) * X‖ := by
  filter_upwards [h.value A a b l p M r, (tendsto_jets.comp (tendsto_fst.mono_left curry_le_prod)).eventually (k.keeps a b l p)] with x n m Q q X
  have t := h.rank_mul_pad A (on_mul (on_mul (on_sub on_one (k.off d (v + w))) (lies_off A ((C.lies_pad x.1.1 w).mono C.disjoint.subset_compl_right))) (k.off d v)) x.2 v Q
  dsimp only [Function.comp] at m
  grw [m] at t
  have := norm_add_le_of_le (norm_add_le_of_le ((rank_mul_le_mid (1 - N (v + w)) _ X).trans (n q)) ((rank_mul_le_left _ X).trans t))
    (rank_mul_le_right ((1 - N (v + w)) * σ (C.pad x.1.1 w)) ((1 - N v) * (σ (C.g • C.pad x.2 v) * Q) * X))
  exact le_trans (le_of_eq (congrArg _ (by noncomm_ring))) (this.trans (by linarith))

theorem onto (n : C.V t ≠ 0) (l : t + t ≤ C.top) (p : 0 < η) (M : R) (r0 : 0 ≤ r) : ∀ᶠ x in (C.jets T).curry C.thin, ∀ ⦃Q⦄, C.IsSeed M r x.2 Q →
    ‖C.p x.1.1‖ * ‖σ (C.pad x.2 t) * Q‖ ≤ ‖σ (C.link x) * Q * cst σ (C.V (t + t))‖ + 3 * (r + 1) * η * (‖C.p x.1.1‖ * ‖C.p x.2‖) := by
  have t0 := h.nonneg n
  filter_upwards [h.value A t0 t0 l p M r, (tendsto_fst.mono_left curry_le_prod).eventually
    ((eventually_swaps t0 t0 l p).and (tendsto_jets.eventually (h.exists_sample n p)))] with x val ⟨⟨s, _⟩, sample⟩ Q q
  obtain ⟨c, sc, -⟩ := sample Set.countable_empty (by simp)
  obtain ⟨a, o, inv⟩ := sc.exists_left
  obtain ⟨g, e, f⟩ := Lift.exists_even C.g
  rw [← Laurent.rank_smul g (_ * Q), smul_mul', q.lies.fixed f, A.smul e fun t m => f t (A.subset m)]
  have oc : Lies (C.g '' C.S)ᶜ (C.g • c) := C.g.image_compl _ ▸ sc.lies.image C.g
  have k₁ := h.rank_mul_pad A (lies_off A (C.g.image_compl _ ▸ o.image C.g)) x.2 t Q
  grw [norm_hom, Laurent.rank_smul, inv] at k₁
  have k₂ := ((lies_cst A (C.lies_p x.1.1)).apart (on_mul (lies_off A (((C.lies_pad x.2 t).image C.g).mono C.disjoint.subset_compl_left)) (q.lies.mono odd_off))
    disjoint_compl_right).rank_mul
  have k₃ := q.near A (σ (C.link x)) (x.1.2.1 * C.pairs t t) (C.V (t + t) * (x.1.2.1 * C.pairs t t))
  grw [← one_sub_mul, ← mul_assoc (1 - _), s.deg, map_mul _ (C.V _), ← mul_assoc, rank_mul_le_left (_ * cst σ (C.V _))] at k₃
  have k₄ := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (val q))
  have k₅ := rank_mul_le_mid (σ (C.g • a)) (σ (C.pad x.1.1 t) * (σ (C.g • C.pad x.2 t) * Q)) (cst σ (C.g • c))
  have eq : σ (C.g • a) * (σ (C.pad x.1.1 t) * (σ (C.g • C.pad x.2 t) * Q)) * cst σ (C.g • c) =
      σ (C.g • (a * (C.g • C.e x.1.1 * emb K F c))) * (σ (C.g • C.pad x.2 t) * Q) := by
    rw [mul_assoc, mul_assoc, q.mul_cst A, (((C.lies_pad ..).image _).apart (on_emb oc) disjoint_compl_right).commute.eq]
    conv_rhs => rw [← sc.deg]
    simp only [pad, smul_mul', map_mul, map_smul (emb K F), smul_smul, mul_assoc]
  rw [smul_sub, map_sub, sub_mul, map_smul (emb K F), smul_smul, norm_sub_rev] at k₁
  rw [eq] at k₅
  rw [norm_hom] at k₂
  have := (norm_sub_norm_le (cst σ (C.p x.1.1) * _) _).trans k₁
  linarith

theorem relations (m : C.IsModule σ ∅ M) (k : C.IsModule σ T N) (d : Disjoint (C.S ∪ C.g '' C.S) T) (a : 0 ≤ v) (l : v ≤ C.top) (p : 0 < η) (r : ℝ) :
    ∀ᶠ k in C.thin, ∀ ⦃Q⦄, C.IsSeed (M 0) r k Q → ∃ X, Lies (even '' C.S)ᶜ X ∧ Q * X = X ∧ cst σ (C.g • C.V v) * X = X ∧
      (1 - N v) * (σ (C.g • C.pad k v) * Q) * X = 0 ∧ ‖C.V v‖ * ‖Q‖ ≤ ‖X‖ + (‖(1 - N v) * M v‖ + η) * ‖C.p k‖ := by
  filter_upwards [m.seed A a l p r] with i n Q q
  rw [Set.disjoint_union_left] at d
  have oQ := q.lies.mono (odd_off (T := C.S))
  obtain ⟨y, o, e⟩ := exists_quasi (C.countable.image _)
    (on_mul (on_sub on_one (k.off d.1 v)) (on_mul (lies_off A (((C.lies_pad i v).image C.g).mono C.disjoint.subset_compl_left)) oQ))
  have ap := q.apart A (C.g • C.V v)
  have iV : C.g • C.V v * C.g • C.V v = C.g • C.V v := by rw [← smul_mul', C.idem_V]
  have src : (1 - N v) * (σ (C.g • C.pad i v) * Q) * (cst σ (C.g • C.V v) * Q) = (1 - N v) * (σ (C.g • C.pad i v) * Q) := by
    rw [mul_assoc, ← mul_assoc (_ * Q), q.mul_cst A, mul_assoc _ Q, q.idem, pad, smul_mul', ← map_smul, mul_assoc (C.g • _), ← map_mul, iV]
  have b := norm_add_le_of_le (h.rank_mul_pad A (on_mul (on_sub on_one (k.off d.2 v)) (m.off (by simp) v)) i v Q) ((rank_mul_le_right (1 - N v) _).trans (n q))
  rw [mul_assoc, ← mul_add, ← add_mul, add_sub_cancel, one_mul] at b
  refine ⟨cst σ (C.g • C.V v) * Q * (1 - y * ((1 - N v) * (σ (C.g • C.pad i v) * Q))), ?_, ?_, ?_, ?_, ?_⟩
  · have p {s : F} (l : Lies C.S s) := lies_off A ((l.image C.g).mono C.disjoint.subset_compl_left)
    exact on_mul (on_mul (by simpa using p (on_emb (C.lies_V v))) oQ) (on_sub on_one (on_mul o (on_mul (on_sub on_one (k.off d.1 v)) (on_mul (p (C.lies_pad ..)) oQ))))
  · rw [← mul_assoc, ← ap.commute.left_comm, q.idem]
  · rw [← mul_assoc, ← mul_assoc (cst σ _), ← map_mul, iV]
  all_goals generalize (1 - N v) * (σ (C.g • C.pad i v) * Q) = x at *
  · rw [← mul_assoc, src, mul_one_sub, ← mul_assoc, e, sub_self]
  have r := ap.rank_mul
  rw [norm_hom, Laurent.rank_smul] at r
  rw [mul_one_sub, ← mul_assoc]
  linarith [norm_sub_norm_le (cst σ (C.g • C.V v) * Q) (cst σ (C.g • C.V v) * Q * y * x), rank_mul_le_right (cst σ (C.g • C.V v) * Q * y) x]

theorem large (a : 0 ≤ v) (n : C.V w ≠ 0) (l : v + w ≤ C.top) (p : 0 < η) : ∀ᶠ x in C.jets T, ∀ ⦃M r k Q X⦄, C.IsSeed M r k Q → Lies (even '' C.S)ᶜ X → Q * X = X →
    cst σ (C.g • C.V v) * X = X → ‖C.p x.1‖ * ‖X‖ ≤ ‖cst σ (x.2.1 * C.pairs v w) * X‖ + 5 * η * ‖C.p x.1‖ * (r * ‖C.p k‖) := by
  filter_upwards [eventually_swaps a (h.nonneg n) l p, tendsto_jets.eventually (h.exists_sample n p)] with ⟨i, m, θ⟩ ⟨s, s'⟩ sample M r k Q X q o e e'
  dsimp only at *
  obtain ⟨Z, sub, cZ, oZ⟩ := o.exists_countable
  obtain ⟨c, sc, oc⟩ := sample ((cZ.preimage even.injective).image C.g)
    ((Set.disjoint_image_iff C.g.injective).2 (Set.disjoint_left.2 fun t a b => sub b ⟨t, a, rfl⟩))
  have comm : Commute (cst σ (C.g • c)) X := ((lies_cst A (oc.image C.g)).apart oZ (Set.disjoint_left.2 (by
    rintro _ ⟨_, ⟨t, n, rfl⟩, rfl⟩ m; exact n ⟨_, m, C.smul_smul t⟩))).commute
  obtain ⟨b, inj⟩ := h.injective s' sc
  rw [← Laurent.rank_smul C.g, ← sc.pairs] at inj
  simp only [smul_sub, smul_mul', smul_pairs, smul_smul] at inj
  have near : ‖C.p i * C.g • C.V v - C.g • b * θ * (m * C.pairs v w) * C.g • c‖ ≤ 5 * η * ‖C.p i‖ := by
    rw [norm_sub_rev]
    exact le_trans (le_of_eq (congrArg _ (by simp only [mul_sub, sub_mul, mul_assoc]; abel)))
      ((norm_add_le_of_le inj ((rank_mul_le_mid (C.g • b) _ (C.g • c)).trans s.symm)).trans (by linarith))
  have := (rank_mul_le_left _ X).trans ((q.rank_cst A _).trans (mul_le_mul_of_nonneg_right near ((norm_nonneg _).trans q.le)))
  rw [mul_assoc _ Q, e, map_sub, sub_mul, map_mul, map_mul _ _ (C.g • c), mul_assoc (cst σ _), e', mul_assoc (cst σ _), comm.eq, map_mul, ← mul_assoc _ X,
    mul_assoc (cst σ _)] at this
  grw [← norm_sub_norm_le, rank_mul_le_mid, ((lies_cst A (C.lies_p i)).apart o disjoint_compl_right).rank_mul, norm_hom] at this
  linarith

variable [IsOrderedAddMonoid G]

theorem degree (m : C.IsModule σ ∅ M) (l : u ≤ C.top) (p : 0 < η) (r0 : 0 ≤ r) : ∀ᶠ x in (C.jets T).curry C.thin, ∀ ⦃Q⦄, C.IsSeed (M 0) r x.2 Q →
    ‖(1 - M u) * (σ (C.link x) * Q) * cst σ (C.V u)‖ ≤ 9 * (r + 1) * η * (‖C.p x.1.1‖ * ‖C.p x.2‖) := by
  by_cases n : C.V u = 0
  · exact .of_forall fun x Q _ => by simp only [n, map_zero, mul_zero, norm_zero]; positivity
  obtain ⟨t, w, rfl, nt, w0, near⟩ := h.narrow n p
  have t0 := h.nonneg nt
  rw [eventually_curry_iff]
  filter_upwards [eventually_curry_iff.1 (h.keeps A m (by simp) t0 w0 l p (M 0) r T), eventually_jets, eventually_swaps t0 w0 l p,
    tendsto_jets.eventually ((h.exists_sample nt p).and h.pos)] with y k ⟨e, _⟩ ⟨s, _⟩ ⟨sample, pos⟩
  filter_upwards [k, m.seed A t0 ((le_add_of_nonneg_right w0).trans l) (mul_pos p pos) r] with i k k' Q q
  obtain ⟨x, rfl, rfl⟩ : ∃ x : _ × C.ι, x.1 = y ∧ x.2 = i := ⟨(y, i), rfl, rfl⟩
  simp only [Prod.mk.eta] at k q ⊢
  obtain ⟨c, sc, -⟩ := sample Set.countable_empty (by simp)
  obtain ⟨a, onto⟩ := h.surjective s sc e near
  rw [← sc.pairs, ← mul_assoc, mul_assoc _ c, norm_sub_rev] at onto
  have b := q.near A ((1 - M (t + w)) * σ (C.link x)) (C.g • C.p x.1.1 * C.V (t + w)) (x.1.2.1 * C.pairs t w * (c * a))
  have src : σ (C.link x) * Q * cst σ (C.g • C.p x.1.1) = σ (C.link x) * Q := by
    rw [q.mul_cst A, link, mul_assoc _ (emb K F _), ← map_mul, mul_assoc x.1.2.2, ← smul_mul', C.idem_p]
  rw [map_mul, map_mul _ _ (c * a), mul_assoc _ _ Q, ← mul_assoc _ (cst σ _), ← mul_assoc _ (cst σ _), mul_assoc _ (_ * Q), src] at b
  grw [onto, rank_mul_le_left _ (cst σ (c * a))] at b
  have := k q 1
  simp only [mul_one] at this
  linarith [show 0 ≤ η * (‖C.p x.1.1‖ * ‖C.p x.2‖) by positivity, k' q]

theorem commutes {s γ} (k : C.Acts η s γ d) (p : 0 < η) (l : u + d ≤ C.top) (M : R) (r : ℝ) : ∀ᶠ x in (C.jets T).curry C.thin, ∀ ⦃Q⦄, C.IsSeed M r x.2 Q →
    ‖(σ (C.link x) * Q * cst σ γ - σ s * (σ (C.link x) * Q)) * cst σ (C.V u)‖ ≤ 26 * (r + 1) * η * (‖C.p x.1.1‖ * ‖C.p x.2‖) := by
  rw [eventually_curry_iff]
  filter_upwards [h.intertwines k p l] with ⟨i, m, θ⟩ b
  filter_upwards [(b.left fun _ => emb K F (C.p i)).seed A M r] with n b Q q
  rw [q.mul_cst A, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub, q.mul_cst A]
  refine le_trans (le_of_eq ?_) ((b q).trans (by linarith))
  have c := (k.lies.apart (on_emb (C.lies_p i)) (disjoint_compl_left.mono_right Set.subset_union_left)).commute
  have c' := (k.lies'.apart ((C.lies_p i).image _) disjoint_compl_left).commute.map (emb K F)
  simp only [link, map_mul (emb K F), mul_sub, sub_mul, mul_assoc, c.left_comm, c'.left_comm]

end Symmetric
end FormsAsCovers.Near.Cells
