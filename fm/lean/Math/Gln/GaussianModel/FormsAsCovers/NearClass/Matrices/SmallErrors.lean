import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Defs
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety

section
variable {R : Type} [OpField R] {T U : Set Site} {x y P : R}

theorem on_mul (a : Lies T x) (b : Lies T y) : Lies T (x * y) := (lying R T).mul_mem a b
theorem on_sub (a : Lies T x) (b : Lies T y) : Lies T (x - y) := (lying R T).sub_mem a b
theorem on_one : Lies T (1 : R) := (lying R T).one_mem

theorem exists_fix {α : Type*} [MulAction 𝔖 α] [Nominal α] (t : T.Countable) (u : U.Countable) (d : Disjoint T U) (y : α) :
    ∃ g : 𝔖, (∀ s ∈ T, g s = s) ∧ Lies Uᶜ (g • y) := by
  have l : Lies Uᶜ fun s : T => (s : Site) := ⟨T, d.subset_compl_right, t, fun g h => funext fun s => h s s.2⟩
  obtain ⟨g, e, o⟩ := l.exists_copy u (Nominal.lies y)
  exact ⟨g, fun s m => congrFun e ⟨s, m⟩, o⟩

theorem exists_quasi (u : U.Countable) (o : Lies Uᶜ x) : ∃ y, Lies Uᶜ y ∧ x * y * x = x := by
  obtain ⟨y, e⟩ := OpField.regular x
  obtain ⟨g, f, l⟩ := o.exists_copy u (Nominal.lies y)
  exact ⟨_, l, by simpa [f] using congr(g • $e)⟩

theorem rank_idem_sub (i : P * P = P) (j : y * y = y) (a : P * y = y) (b : y * P = y) : ‖y - P‖ = ‖P‖ - ‖y‖ := by
  have := rank_add (f := P - y) j (by simp [mul_sub, sub_mul, *]) (by simp [mul_sub, *]) (by simp [sub_mul, *])
  rw [add_sub_cancel, norm_sub_rev] at this; linarith

theorem exists_left (u : U.Countable) (o : Lies Uᶜ x) (o' : Lies Uᶜ P) (i : P * P = P) (h : x * P = x) : ∃ a, Lies Uᶜ a ∧ ‖a * x - P‖ = ‖P‖ - ‖x‖ := by
  obtain ⟨y, l, e⟩ := exists_quasi u o
  have k : x * (P * y) * x = x := by rw [← mul_assoc, h, e]
  refine ⟨P * y, on_mul o' l, ?_⟩
  rw [rank_idem_sub i (by rw [mul_assoc _ x, ← mul_assoc x, k]) (by simp [← mul_assoc, i]) (by rw [mul_assoc, h]), rank_quasi_mul k]

theorem exists_right (i : P * P = P) (h : P * x = x) : ∃ a, ‖x * a - P‖ = ‖P‖ - ‖x‖ := by
  obtain ⟨y, e⟩ := OpField.regular x
  have k : x * (y * P) * x = x := by rw [← mul_assoc, mul_assoc _ P, h, e]
  refine ⟨y * P, ?_⟩
  rw [rank_idem_sub i (by rw [← mul_assoc _ x, k]) (by rw [← mul_assoc, h]) (by simp [mul_assoc, i]), rank_mul_quasi k]

end

variable {K F G : Type} [OpField K] [OpField F] (C : Cells K F G) {T U : Set Site} {η η' : ℝ} {x y : C.ι → F} {z : K}

@[simp] theorem smul_smul {α : Type*} [MulAction 𝔖 α] (a : α) : C.g • C.g • a = a := by rw [← mul_smul, C.mul_self, one_smul]

theorem apart {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {a : α} {b : β} (h : Lies C.S a) (k : Lies C.S b) : a ⫫ C.g • b :=
  h.apart (k.image _) C.disjoint

theorem smul_pairs (v w) : C.g • C.pairs w v = C.pairs v w := by
  simpa [pairs] using (C.apart (C.lies_V w) (C.lies_V v)).commute.eq

variable [Consts K F] {C}

theorem on_emb (h : Lies T z) : Lies T (emb K F z) := (emb K F).lies_iff.2 h

namespace Small

theorem nonneg (h : C.Small η x) : 0 ≤ η := let ⟨_, l, _⟩ := h; (norm_nonneg _).trans l

theorem congr (h : C.Small η x) (e : ∀ k, y k = x k) (l : η ≤ η' := by linarith) : C.Small η' y :=
  let ⟨z, a, b⟩ := h; ⟨z, a.trans l, b.mono fun k ⟨w, b⟩ => ⟨w, by rw [e]; exact b.trans (by gcongr)⟩⟩

theorem of_const (y : C.ι → F) (l : ‖z‖ ≤ η) : C.Small η fun k => y k * emb K F z :=
  ⟨z, l, .of_forall fun k => ⟨y k, by simpa using mul_nonneg ((norm_nonneg _).trans l) (norm_nonneg _)⟩⟩

theorem of_share (p : 0 ≤ η) (h : ∀ k, ‖x k‖ ≤ η * ‖C.p k‖) : C.Small η x := ⟨0, by simpa, .of_forall fun k => ⟨0, by simpa using h k⟩⟩

theorem add (h : C.Small η x) (k : C.Small η' y) : C.Small (η + η') fun i => x i + y i := by
  obtain ⟨z, l, h⟩ := h
  obtain ⟨z', l', k⟩ := k
  obtain ⟨w, e, n⟩ := exists_fix_all .univ ![z, z']
  simp only [Finset.mem_univ, forall_const, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e n
  refine ⟨w, by linarith, ?_⟩
  filter_upwards [h, k] with i ⟨a, h⟩ ⟨b, k⟩
  refine ⟨a * emb K F z + b * emb K F z', ?_⟩
  simp only [add_mul, mul_assoc, ← map_mul, e]
  rw [add_sub_add_comm]; exact norm_add_le_of_le h k

theorem left (h : C.Small η x) (a : C.ι → F) : C.Small η fun k => a k * x k :=
  let ⟨z, l, b⟩ := h; ⟨z, l, b.mono fun k ⟨w, b⟩ => ⟨a k * w, by rw [mul_assoc, ← mul_sub]; exact (rank_mul_le_right ..).trans b⟩⟩

theorem right (h : C.Small η x) (c : K) : C.Small η fun k => x k * emb K F c :=
  let ⟨z, l, b⟩ := h
  ⟨z * c, (rank_mul_le_left ..).trans l, b.mono fun k ⟨w, b⟩ => ⟨w, by rw [map_mul, ← mul_assoc, ← sub_mul]; exact (rank_mul_le_left ..).trans b⟩⟩

theorem sub (h : C.Small η x) (k : C.Small η' y) : C.Small (η + η') fun i => x i - y i :=
  (h.add (k.left fun _ => -1)).congr fun _ => by simp [sub_eq_add_neg]

theorem smul (h : C.Small η x) (g : 𝔖) : C.Small η fun k => g • x k :=
  let ⟨z, l, b⟩ := h
  ⟨g • z, by simpa, b.mono fun k ⟨w, b⟩ => ⟨g • w, by rwa [map_smul, ← smul_mul', ← smul_sub, Laurent.rank_smul]⟩⟩

theorem off (h : C.Small η x) (t : T.Countable) (u : U.Countable) (d : Disjoint T U) (o : ∀ k, Lies T (x k)) :
    ∃ z : K, ‖z‖ ≤ η ∧ Lies Uᶜ z ∧ ∀ᶠ i in C.thin, ∃ y, Lies Uᶜ (x i - y * emb K F z) ∧ ‖x i - y * emb K F z‖ ≤ η * ‖C.p i‖ := by
  obtain ⟨z, l, b⟩ := h
  obtain ⟨g, f, oz⟩ := exists_fix t u d z
  refine ⟨g • z, by simpa, oz, b.mono fun i ⟨y, b⟩ => ?_⟩
  rw [← Laurent.rank_smul g, smul_sub, smul_mul', (o i).fixed f, ← map_smul] at b
  have ox := (o i).mono d.subset_compl_right
  obtain ⟨h, f, oy⟩ := (lies_prod.2 ⟨ox, on_emb (F := F) oz⟩).exists_copy u (Nominal.lies (g • y))
  simp only [Prod.smul_mk, Prod.mk.injEq] at f
  rw [← Laurent.rank_smul h, smul_sub, smul_mul', f.1, f.2] at b
  exact ⟨_, on_sub ox (on_mul oy (on_emb oz)), b⟩

theorem scale (h : C.Small η x) (t : T.Countable) (u : U.Countable) (d : Disjoint T U) (o : ∀ k, Lies T (x k)) {q : K} {μ : ℝ} (k : Lies U q) (r : ‖q‖ ≤ μ) :
    C.Small (η * μ) fun i => x i * emb K F q := by
  obtain ⟨z, l, oz, b⟩ := h.off t u d o
  have := h.nonneg
  refine ⟨z * q, by rw [(oz.apart k disjoint_compl_left).rank_mul]; gcongr, b.mono fun i ⟨y, o, b⟩ => ⟨y, ?_⟩⟩
  rw [map_mul, ← mul_assoc, ← sub_mul, (o.apart (on_emb k) disjoint_compl_left).rank_mul, OpHom.rank_map, mul_right_comm]; gcongr

end Small

variable [AddCommGroup G] [PartialOrder G]

theorem Symmetric.rank_le (h : C.Symmetric) (k) : ‖C.e k‖ ≤ ‖C.p k‖ := by
  rw [← h.target]; exact (rank_mul_le_left ..).trans_eq (OpHom.rank_map ..)

theorem Symmetric.le_of_small (h : C.Symmetric) (k : C.Small η fun i => C.e i * emb K F z) : ‖z‖ ≤ 2 * η := by
  have p := k.nonneg
  obtain ⟨w, l, b⟩ := k
  obtain ⟨a, e⟩ := OpField.regular w
  have : ‖z - z * a * w‖ ≤ η := h.faithful p <| b.mono fun i ⟨y, b⟩ => le_trans (le_of_eq_of_le (congrArg _ (by
    have := congr(y * emb K F $e)
    simp only [map_mul, mul_assoc] at this
    simp [mul_sub, sub_mul, mul_assoc, this])) (rank_mul_le_left _ (emb K F (1 - a * w)))) b
  linarith [norm_sub_norm_le z (z * a * w), rank_mul_le_right (z * a) w]

end FormsAsCovers.Near.Cells
