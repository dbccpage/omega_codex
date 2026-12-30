import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameMatrix

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
variable {K E F F' ι ι' : Type} [OpField K] [OpField E] [OpField F] [OpField F'] [Consts K F] [Consts K F'] {δ δ' r r' : ℝ} {ω ω' : ℕ → ℝ}

theorem rank_constantOfNorm (p : 0 ≤ r) (l : r ≤ 1) : ‖constantOfNorm K r‖ = r := Classical.epsilon_spec (p := fun q : K => ‖q‖ = r) ((exists_idempotent K p l).imp fun _ => And.right)

section
variable {z : F} {A B V : Set F}

theorem Small.close : Small (emb K F) δ r z → Close K δ r {z} ∅
  | ⟨c, a, b⟩ => ⟨(norm_nonneg _).trans a, _, b, (Rk_span_le_norm (Submodule.mem_sup_right (mem_ideal.2 dvd_rfl))).trans (ENNReal.ofReal_le_ofReal a)⟩

theorem exists_sum [Fintype ι] {w : ι → F} (h : Close K δ r {z} (range w)) (l : r < r') :
    ∃ (a : K) (c : ι → K), ‖a‖ ≤ r' ∧ ‖z - z * emb K F a - ∑ i, w i * emb K F (c i)‖ ≤ δ := by
  obtain ⟨p, y, n, h⟩ := h
  obtain ⟨a, small, m⟩ := exists_of_Rk_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l))
  obtain ⟨u, m, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  exact ⟨a, (c · |>.unop), small.le, (congrArg _ (eq_sub_of_add_eq' e)).ge.trans ((rank_mul_le_left ..).trans n)⟩

theorem close_tens {a b : F} (h : Close K δ r A B) (k : Close K δ' r' V ∅) (x : ∀ z ∈ A, a ∣ z) (y : ∀ z ∈ V, b ∣ z) :
    Close K (δ * ‖b‖ + ‖a‖ * δ') (r' * r) (tens A V) (tens B V) := by
  obtain ⟨p, w, n, l⟩ := h; obtain ⟨p', w', n', l'⟩ := k
  obtain ⟨u, i, j, k⟩ := exists_ideal_sup K (ev w * od b) (ev a * od w')
  rw [norm_even_mul_odd, norm_even_mul_odd] at k; rw [Submodule.span_empty, bot_sup_eq] at l'
  have dvd {a b c d : F} : a ∣ c → b ∣ d → ev a * od b ∣ ev c * od d := by
    rintro ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨ev s * od t, by rw [map_mul, map_mul, (commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm]⟩
  refine ⟨by positivity, u, by grw [k, n, n'], (Rk_tens_le_of_span (fun z m v o => ?_)
    (fun z m v o => Submodule.mem_sup_right (j (dvd ((span_le (p := ideal K a)).2 x m) o))) l').trans ((mul_le_mul_right l _).trans (ENNReal.ofReal_mul p').ge)⟩
  obtain ⟨c, m', d, e, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, add_mul]; exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m o)) m') (i (dvd e (y v o)))

theorem close_single (z : F) : Close K 0 1 {z} ∅ := by simpa using Close.mul_const z (1 : K)

theorem exists_generator (h : Close K δ r A ∅) (f : A.Finite) (l : r ≤ 1) : ∃ P, {P} ⊆ (span Kᵐᵒᵖ A : Set F) ∧ Close K δ 0 A {P} := by
  obtain ⟨z, y, small, k⟩ := h
  rw [Submodule.span_empty, bot_sup_eq] at k
  obtain ⟨P, m, gen⟩ := Variety.exists_generators (n := 1) (Submodule.fg_span f) one_pos (k.trans (by simpa))
  exact ⟨P default, singleton_subset_iff.2 (m _), le_rfl, y, small, by rw [← range_unique, gen]; exact zero_le⟩

theorem dvd_of_span {q : F} (m : z ∈ span Kᵐᵒᵖ (tens A {q})) : od q ∣ z :=
  (span_le (p := ideal K (od q))).2 (tens_subset.2 fun a _ _ e => ⟨ev a, by rw [mem_singleton_iff.1 e, commute_evenEmbedding_oddEmbedding]⟩) m

theorem rank_of_span {q : F} (m : z ∈ span Kᵐᵒᵖ (tens A {q})) : ‖z‖ ≤ ‖q‖ := by
  obtain ⟨a, rfl⟩ := dvd_of_span m; exact (rank_mul_le_left ..).trans_eq (norm_hom ..)

end
variable {A A' B B' : ℕ → Set F} {P P' z : ℕ → F} {e e' : ℕ → K}

namespace Near

theorem nonneg (h : Near K ω r A B) : ∀ᶠ m in late, 0 ≤ ω m := (h 1 one_pos).mono fun _ h => by simpa using h.nonneg

theorem trans (h : Near K ω r A B) (k : Near K ω r' B B') : Near K ω (r + r') A B' := fun _ p =>
  (h _ (half_pos p)).mp <| (k _ (half_pos p)).mono fun _ b a => (a.trans b).weaken (by linarith) (by linarith)

theorem imp [Consts E F'] {A' B' : ℕ → Set F'} (h : Near K ω r A B) (k : ∀ m δ r, Close K δ r (A m) (B m) → Close E δ r (A' m) (B' m)) : Near E ω r A' B' :=
  fun η p => (h η p).mono fun m => k m _ _

theorem iUnion [Fintype ι] {A B : ι → ℕ → Set F} (pos : ∀ᶠ m in late, 0 ≤ ω m) (h : ∀ i, Near K ω 0 (A i) (B i)) : Near K ω 0 (⋃ i, A i ·) (⋃ i, B i ·) := fun η p => by
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [pos, eventually_all.2 (h · ε q)] with m pos h
  exact (Close.iUnion fun i => (h i).subset le_rfl (subset_iUnion (B · m) i)).weaken (by nlinarith) (by linarith)

theorem left (h : Near K ω r A B) (z : ℕ → F) : Near K ω r (fun m => tens {z m} (A m)) fun m => tens {z m} (B m) :=
  h.imp fun m _ _ h => by simpa using (h.tens (close_single (z m))).comm

theorem exists_sum [Fintype ι] {w : ι → ℕ → F} (h : Near K ω r ({z ·}) fun m => range (w · m)) : ∃ (a : ℕ → K) (c : ι → ℕ → K), ‖UltraPower.mk late a‖ ≤ r ∧
    Null (emb K F) ω fun m => z m - z m * emb K F (a m) - ∑ i, w i m * emb K F (c i m) := by
  obtain ⟨c, k⟩ := exists_diagonal (p := fun η m (c : K × (ι → K)) => 0 ≤ ω m ∧ ‖c.1‖ ≤ r + η ∧ ‖z m - z m * emb K F c.1 - ∑ i, w i m * emb K F (c.2 i)‖ ≤ η * ω m)
    (fun η p => h.nonneg.mp <| (h _ (half_pos p)).mono fun _ h q => let ⟨a, c, k, l⟩ := Models.exists_sum h (r' := r + η) (by linarith); ⟨(a, c), q, k, l.trans (by nlinarith)⟩)
    fun _ _ _ _ l ⟨p, a, b⟩ => ⟨p, by linarith, b.trans (by gcongr)⟩
  exact ⟨(c · |>.1), fun i m => (c m).2 i, le_of_forall_pos_le_add fun η p => le_of_tendsto (UltraPower.tendsto_rank late _) ((k η p).mono fun _ h => h.2.1),
    fun η p => (k η p).mono fun _ h => Small.of_rank h.2.2 p.le⟩

theorem exists_null (h : Near K ω 0 ({z ·}) ({P ·})) : ∃ c : ℕ → K, Null (emb K F) ω fun m => z m - P m * emb K F (c m) := by
  obtain ⟨a, c, l, k⟩ := exists_sum (K := K) (ω := ω) (r := 0) (z := z) (w := fun _ : Unit => P) (by simpa)
  exact ⟨c (), (k.add (.of_right h.nonneg (norm_le_zero_iff.1 l) z)).congr fun m => by simp; abel⟩

end Near

variable (K) in
def IsDimensionOne (ω : ℕ → ℝ) (A : ℕ → Set F) : Prop := Near K ω 1 A (fun _ => ∅) ∧ ∀ᶠ m in late, ∃ b : F, ‖b‖ ≤ ω m ∧ ∀ z ∈ A m, b ∣ z

theorem Near.tens (h : Near K ω 0 A B) (a : IsDimensionOne K ω A) (b : IsDimensionOne K ω' A') : Near K (fun m => ω m * ω' m) 0 (fun m => tens (A m) (A' m)) fun m => tens (B m) (A' m) := fun η p => by
  have q := lt_min one_pos (half_pos p)
  filter_upwards [h _ q, b.1 _ q, a.2, b.2] with m h k ⟨a, x, i⟩ ⟨b, y, j⟩
  have := (norm_nonneg _).trans x; have := (norm_nonneg _).trans y
  exact (close_tens h k i j).weaken (by grw [x, y, min_le_right]; linarith) (by nlinarith [min_le_left 1 (η / 2), min_le_right 1 (η / 2)])

theorem Near.tens₂ (h : Near K ω 0 A B) (k : Near K ω' 0 A' B') (a : IsDimensionOne K ω A) (b : IsDimensionOne K ω B) (c : IsDimensionOne K ω' A') :
    Near K (fun m => ω m * ω' m) 0 (fun m => Variety.tens (A m) (A' m)) fun m => Variety.tens (B m) (B' m) := by
  have := (k.tens c b).imp fun _ _ _ => Close.comm
  simp only [mul_comm (ω' _)] at this
  simpa using (h.tens a c).trans this

namespace IsFrame
variable (h : IsFrame ω r A P e)
include h

theorem hom (y : F →ₒ F') (c : ∀ a, y (emb K F a) = emb K F' a) : IsFrame ω r (y '' A ·) (y <| P ·) e :=
  ⟨h.idem, fun m => by rw [← c, ← map_mul, h.fix], h.rank, by simpa using h.share, h.le.imp fun _ _ _ h => by simpa using h.hom y c,
    h.ge.imp fun _ _ _ h => by simpa using h.hom y c⟩

theorem isDimensionOne_singleton : IsDimensionOne K ω ({P ·}) :=
  ⟨fun _ _ => h.le.nonneg.mono fun _ _ => (close_single _).weaken (by positivity) (by linarith), h.share.mono fun _ l => ⟨_, l, by simp⟩⟩

theorem exists_change (k : IsFrame ω r A P' e') : ∃ c, Carries (emb K F) ω P P' e' 1 (od c) := by
  obtain ⟨c, n⟩ := Near.exists_null (add_zero (0 : ℝ) ▸ h.le.trans k.ge)
  exact ⟨.mk late e' * .mk late c, by
    simpa only [map_one, map_mul, oddEmbedding_mk] using Carries.of_null (P := P) (z := 1) (c := (od <| c ·)) k.idem k.fix (n.od.congr fun m => by simp)⟩

end IsFrame

def Fine (ω : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ m in late, 0 < ω m ∧ ω m ≤ ε

theorem Fine.mul (h : Fine ω) (k : Fine ω') : Fine fun m => ω m * ω' m := fun ε p =>
  (h ε p).mp <| (k 1 one_pos).mono fun _ a b => ⟨mul_pos b.1 a.1, by nlinarith⟩

theorem IsFrame.slim_cut_of_isFrame (h : IsFrame ω r (fun m => cut K (ω m) (A m)) P e) (fine : Fine ω) : IsDimensionOne K ω fun m => cut K (ω m) (A m) :=
  ⟨by simpa using h.ge.trans h.isDimensionOne_singleton.1, (fine 1 one_pos).mono fun m l => ⟨_, by rw [norm_hom, OpHom.rank_map, rank_constantOfNorm (K := K) l.1.le l.2], fun _ i => dvd_of_span (K := K) (subset_span i)⟩⟩

theorem IsFrame.tens (h : IsFrame ω r A P e) (k : IsFrame ω' r' A' P' e') (a : IsDimensionOne K ω A) (b : IsDimensionOne K ω' A') :
    IsFrame (fun m => ω m * ω' m) (r * r') (fun m => tens (A m) (A' m)) (fun m => ev (P m) * od (P' m)) fun m => ev (e m) * od (e' m) where
  idem m := by rw [(commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, h.idem, k.idem]
  fix m := by rw [map_mul, map_ev, map_oddEmbedding, (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, h.fix, k.fix]
  rank := by rw [mk_mul, ← ev_mk, ← oddEmbedding_mk, norm_even_mul_odd, h.rank, k.rank]
  share := h.share.mp <| k.share.mono fun m x y => by rw [norm_even_mul_odd]; exact mul_le_mul y x (norm_nonneg _) ((norm_nonneg _).trans y)
  le := by simpa only [tens_pair] using h.le.tens₂ k.le h.isDimensionOne_singleton a k.isDimensionOne_singleton
  ge := by simpa only [tens_pair] using h.ge.tens₂ k.ge a h.isDimensionOne_singleton b

variable (K) in
def Wide (ω : ℕ → ℝ) (r : ℝ) (A B : ℕ → Set F) : Prop := ∀ η > 0, ∀ᶠ m in late, Close K η ((r + η) / ω m) (A m) (B m)

theorem close_uncut {A B : Set F} {n : ℕ} {c : K} {u v : Fin n → K} (h : Close K δ r (tens A {emb K F c}) (tens B {emb K F c})) (e : ∑ i, u i * c * v i = 1)
    (f : (A ∪ B).Finite) : Close K (n * δ) (n * r) A B := by
  have := Close.iUnion fun i => (h.lmul (od (emb K F (u i)))).mono (B' := ev '' B) subset_span <| image_subset_iff.2 <| tens_subset.2 fun s m _ e =>
    mem_preimage.2 <| mem_of_eq_of_mem (by simp [mem_singleton_iff.1 e, map_oddEmbedding, (commute_evenEmbedding_oddEmbedding s _).left_comm]) (Submodule.smul_mem _ (MulOpposite.op (od (u i * c))) (subset_span ⟨s, m, rfl⟩))
  obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even f.countable
  have back {C} (l : C ⊆ A ∪ B) : (g⁻¹ • ·) '' (ev '' C) = C := (image_image ..).trans ((image_congr fun s m => inv_smul_eq_iff.2 (eq s (l m))).trans (image_id' C))
  rw [Fintype.card_fin] at this
  rw [← back subset_union_left, ← back (C := B) subset_union_right]
  refine (this.mono (image_subset_iff.2 fun s m => ?_) subset_span).copy _
  change ev s ∈ span _ _
  rw [← mul_one (ev s), ← map_one od, ← map_one (emb K F), ← e, map_sum, map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  convert Submodule.smul_mem _ (MulOpposite.op (od (v i))) (subset_span
    ((mem_iUnion (s := fun i => (od (emb K F (u i)) * ·) '' tens A {emb K F c})).2 ⟨i, _, mul_mem_tens m rfl, rfl⟩)) using 1
  simp only [smul_eq, MulOpposite.unop_op, map_mul, map_oddEmbedding, mul_assoc]; exact (commute_evenEmbedding_oddEmbedding ..).left_comm _

theorem Near.wide_of_tens {q : ℕ → K} (h : Near K ω r (fun m => Variety.tens (A m) {emb K F (q m)}) fun m => Variety.tens (B m) {emb K F (q m)}) (fine : Fine ω)
    (rank : ∀ᶠ m in late, ‖q m‖ = ω m) (fin : ∀ m, (A m ∪ B m).Finite) : Wide K ω r A B := fun η p => by
  obtain ⟨ε, z, l₁, l₂⟩ : ∃ ε > 0, (1 + ε) * ε < η ∧ (1 + ε) * (r + ε) < r + η :=
    (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  filter_upwards [h ε z, fine ε z, rank] with m h ⟨pos, l⟩ rank
  obtain ⟨u, v, e⟩ := exists_compression (x := q m) (n := ⌈1 / ω m⌉₊) (by rw [rank]; exact (div_le_iff₀ pos).1 (Nat.le_ceil _))
  have : ⌈1 / ω m⌉₊ * ω m ≤ 1 + ε := by grw [Nat.ceil_lt_add_one (by positivity), ← l]; exact le_of_eq (by field_simp)
  exact (close_uncut h e (fin m)).weaken (by nlinarith) ((le_div_iff₀ pos).2 (by nlinarith [h.1]))

theorem Near.wide {q : ℕ → K} (h : Near K ω r (fun m => Variety.tens (A m) {emb K F (q m)}) fun _ => ∅) (fine : Fine ω) (rank : ∀ᶠ m in late, ‖q m‖ = ω m)
    (fin : ∀ m, (A m).Finite) : Wide K ω r A fun _ => ∅ := wide_of_tens (by simpa only [empty_tens]) fine rank (by simpa)

theorem Fine.rank (h : Fine ω) : ∀ᶠ m in late, ‖constantOfNorm K (ω m)‖ = ω m := (h 1 one_pos).mono fun _ l => rank_constantOfNorm l.1.le l.2

theorem exists_isFrame (fine : Fine ω) (fin : ∀ m, (A m).Finite) (lt : r < 1) (h : IsLeast {r | Wide K ω r A fun _ => ∅} r) :
    ∃ (P : ℕ → F) (e : ℕ → K), IsFrame ω r (fun m => cut K (ω m) (A m)) P e := by
  have : Nonempty {p : F × K // p.2 * p.2 = p.2 ∧ p.1 * emb K F p.2 = p.1} := ⟨0, by simp⟩
  obtain ⟨p, k⟩ := exists_diagonal (p := fun η m (p : {p : F × K // p.2 * p.2 = p.2 ∧ p.1 * emb K F p.2 = p.1}) =>
    0 < ω m ∧ p.1.1 ∈ span Kᵐᵒᵖ (cut K (ω m) (A m)) ∧ ‖p.1.2‖ ≤ r + η ∧ Close K (η * ω m) 0 (cut K (ω m) (A m)) {p.1.1}) (fun η p => by
      obtain ⟨ε, z, l⟩ := exists_between (lt_min (half_pos p) (sub_pos.2 lt))
      rw [lt_min_iff] at l
      filter_upwards [h.1 ε z, fine 1 one_pos] with m h ⟨pos, one⟩
      replace h := h.const (constantOfNorm K (ω m))
      rw [rank_constantOfNorm pos.le one, mul_div_cancel₀ _ pos.ne', empty_tens] at h
      obtain ⟨P, mem, gen⟩ := exists_generator h (finite_tens (fin m) (finite_singleton _)) (by linarith)
      obtain ⟨a, c, n, small⟩ := exists_sum (w := Empty.elim) (h.mono mem (empty_subset _)) (r' := r + η) (by linarith)
      obtain ⟨q, reg⟩ := OpField.regular a
      refine ⟨⟨(P * emb K F a, q * a), by dsimp only; rw [mul_assoc, ← mul_assoc a, reg], by dsimp only; rw [mul_assoc, ← map_mul, ← mul_assoc, reg]⟩, pos,
        Submodule.smul_mem _ (.op a) (mem rfl), (rank_mul_le_right ..).trans n, (gen.trans (δ' := ω m * ε) (r' := 0) ⟨le_rfl, _, small, (Rk.eq_zero ?_).trans_le zero_le⟩).weaken
          (by nlinarith) (by simp)⟩
      exact (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_sup.2 ⟨_, subset_span rfl, _, mem_ideal.2 dvd_rfl, by simp⟩))
    fun _ _ _ _ l ⟨p, a, b, c⟩ => ⟨p, a, by linarith, c.weaken (by gcongr) le_rfl⟩
  have ge : Near K ω 0 (fun m => cut K (ω m) (A m)) fun m => {(p m).1.1} := fun η z => (k η z).mono fun _ h => h.2.2.2.weaken le_rfl (by linarith)
  refine ⟨(p · |>.1.1), (p · |>.1.2), (p · |>.2.1), (p · |>.2.2), le_antisymm ?_ (h.2 (Near.wide ?_ fine fine.rank fin)), ?_, fun η z => ?_, ge⟩
  · exact le_of_forall_pos_le_add fun η z => le_of_tendsto (UltraPower.tendsto_rank late _) ((k η z).mono fun _ h => h.2.2.1)
  · rw [← zero_add ‖_‖]
    refine ge.trans fun η z => ge.nonneg.mp <| ((UltraPower.tendsto_rank late (p · |>.1.2)).eventually_le_const (lt_add_of_pos_right _ z)).mono fun m l _ => ?_
    simpa only [(p m).2.2] using (Close.mul_const (p m).1.1 (p m).1.2).weaken (δ' := η * ω m) (by positivity) l
  · exact (fine.rank (K := K)).mp <| (k 1 one_pos).mono fun m h e => (rank_of_span h.2.1).trans (by simp [e])
  · exact (k η z).mono fun m ⟨_, i, _⟩ => ((Close.refl _).mono (singleton_subset_iff.2 i) subset_span).weaken (by positivity) (by linarith)

variable [Consts E F] [Consts K E] (tower : ∀ a, emb E F (emb K E a) = emb K F a) (fine : Fine ω)
include tower fine

theorem IsFrame.embeds (h : IsFrame ω r (fun m => cut K (ω m) (A m)) P e) (fin : ∀ m, (A m).Finite) (long : ∀ r', Wide E ω r' A (fun _ => ∅) → r ≤ r') :
    Embeds (emb E F) ω P (emb K E <| e ·) where
  idem m := by rw [← map_mul, h.idem]
  fix m := by rw [tower, h.fix]
  share := h.share
  long {r'} k := by
    rw [← UltraPower.map_mk, OpHom.rank_map, h.rank]
    refine long _ (Near.wide (q := fun m => emb K E (constantOfNorm K (ω m))) ?_ fine (by simpa using fine.rank) fin)
    simpa only [zero_add, tower] using! (h.ge.imp fun _ _ _ h => h.extend tower).trans (r' := r') (B' := fun _ => ∅) fun η p => (k η p).mono fun _ => Small.close

theorem Wide.inherit [Fintype ι] {B : ι → ℕ → Set F} {Q w : ι → ℕ → F} {s : ι → ℝ} {c : ι → ℕ → K}
    (l : Wide E ω r' (fun m => tens {z m} (A m)) fun m => ⋃ i, tens {w i m} (B i m)) (h : IsFrame ω r (fun m => cut K (ω m) (A m)) P e)
    (k : ∀ i, IsFrame ω (s i) (fun m => cut K (ω m) (B i m)) (Q i) (c i)) :
    Near E ω r' (fun m => {ev (z m) * od (P m)}) fun m => range fun i => ev (w i m) * od (Q i m) := by
  obtain ⟨g, eq⟩ := exists_assoc
  have assoc (A B C : Set F) : (g • ·) '' tens (tens A B) C = tens A (tens B C) := by
    simp only [tens_eq, image_image2]; exact image2_assoc fun a b c => by simp only [map_mul, smul_mul', (eq _).1, (eq _).2.1, (eq _).2.2, mul_assoc]
  have mid : Near E ω r' (fun m => tens {z m} (cut K (ω m) (A m))) fun m => ⋃ i, tens {w i m} (cut K (ω m) (B i m)) := fun η p => by
    filter_upwards [l η p, fine 1 one_pos] with m l ⟨pos, one⟩
    have := (l.const (emb K E (constantOfNorm K (ω m)))).copy g
    rw [OpHom.rank_map, rank_constantOfNorm pos.le one, mul_div_cancel₀ _ pos.ne', mul_comm] at this
    simpa only [iUnion_tens, image_iUnion, assoc, tower, cut] using this
  simpa only [tens_pair, zero_add, add_zero, iUnion_singleton_eq_range] using (((h.le.left z).imp fun _ _ _ h => h.extend tower).trans mid).trans
    ((Near.iUnion h.le.nonneg fun i => (k i).ge.left (w i)).imp fun _ _ _ h => h.extend tower)

theorem Wide.exists_carries (l : Wide E ω 0 (fun m => tens {z m} (A m)) (od '' A' ·)) (h : IsFrame ω r (fun m => cut K (ω m) (A m)) P e)
    (k : IsFrame ω r' (fun m => cut K (ω m) (A' m)) P' e') : ∃ ζ, Carries (emb E F) ω P P' (emb K E <| e' ·) (.mk late z) ζ := by
  have := Wide.inherit (ι := Unit) (w := fun _ _ => 1) (z := z) (r' := 0) tower fine (by simpa only [iUnion_const, singleton_one, one_tens]) h fun _ => k
  simp only [range_const, map_one, one_mul] at this
  exact this.exists_null.elim fun c n => ⟨_, .of_null (fun m => by rw [← map_mul, k.idem]) (fun m => by rw [tower, k.fix]) n⟩

omit tower fine [Consts K E] [Consts K F] in
theorem Near.exists_eq [Fintype ι] {Q w : ι → ℕ → F} {e : ℕ → E} {ζ} {ξ : ι → _}
    (h : Near E ω r (fun m => {ev (z m) * od (P m)}) fun m => range fun i => ev (w i m) * od (Q i m)) 
    (inj : ∀ {c : ℕ → E}, Null (emb E F) ω (fun m => od (P' m) * emb E F (c m)) → UltraPower.mk late (od <| e ·) * .mk late c = 0)
    (a : Carries (emb E F) ω P P' e (.mk late z) ζ) (b : ∀ i, Carries (emb E F) ω (Q i) P' e (.mk late (w i)) (ξ i)) (x : ∀ᶠ m in late, ‖P m‖ ≤ ω m)
    (y : ∀ i, ∀ᶠ m in late, ‖Q i m‖ ≤ ω m) : ∃ (a : _) (c : ι → _), ‖a‖ ≤ r ∧ ζ = ζ * a + ∑ i, ξ i * c i := by
  obtain ⟨u, c, l, n⟩ := h.exists_sum
  obtain ⟨ζ, rfl⟩ := UltraPower.mk_surjective late ζ
  obtain ⟨ξ, rfl⟩ := (UltraPower.mk_surjective late).comp_left ξ
  have sum (S : Finset ι) : Null (emb E F) ω fun m => ∑ i ∈ S, (ev (w i m) * od (Q i m) - od (P' m) * emb E F (ξ i m)) * emb E F (c i m) := by
    induction S using Finset.cons_induction with
    | empty => exact (n.mul_left 0).congr (by simp)
    | cons i S _ k => exact ((((b i).null (y i)).mul_right (c i)).add k).congr fun _ => Finset.sum_cons _
  have := inj (c := ζ - (ζ * u + ∑ i, ξ i * c i)) (((n.add ((a.null x).mul_right (u - 1))).add (sum .univ)).congr fun m => by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply, Finset.sum_apply, map_sub, map_add, map_mul, map_sum, map_one, sub_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, mul_one]; abel)
  refine ⟨_, (.mk late <| c ·), l, sub_eq_zero.1 ?_⟩
  replace b (i) : od (UltraPower.mk late e) * .mk late (ξ i) = .mk late (ξ i) := (b i).1
  simpa only [← oddEmbedding_mk, map_sub, map_add, map_mul, map_sum, mul_sub, mul_add, Finset.mul_sum, ← mul_assoc, a.1, b, Function.comp] using this

end FormsAsCovers.Blur.ModuleRanks.Models
