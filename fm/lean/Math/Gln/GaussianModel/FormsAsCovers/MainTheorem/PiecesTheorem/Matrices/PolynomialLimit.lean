import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.AmbientSpace
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.FinitePointEvaluation

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Submodule (span)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β γ : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] {v w : ℝ × ℝ} {r : ℝ}

@[simp] theorem norm_ev (x : K) : ‖ev x‖ = ‖x‖ := by obtain ⟨g, e⟩ := exists_move_eq TestsBoundedBy.even x; exact (congrArg _ e).trans (Laurent.rank_smul ..)
@[simp] theorem norm_auxMap (x : K) : ‖od x‖ = ‖x‖ := by obtain ⟨g, e⟩ := exists_move_eq TestsBoundedBy.odd x; exact (congrArg _ e).trans (Laurent.rank_smul ..)

theorem comb_eq (s : α → F) (c : α → K) : comb K s c = ∑ l, s l * emb K F (c l) := rfl

theorem range_comb (s : α → F) : (comb K s).range = span Kᵐᵒᵖ (.range s) := Free.range_comb s

variable (K) in
theorem exists_sample [Serves K F] (x : Matrix α β F) : ∃ (w : Matrix β α K) (t : Matrix α β F), x * w.map (emb K F) * t = x := by
  classical
  obtain h | h := isEmpty_or_nonempty α
  · exact ⟨0, 0, Subsingleton.elim ..⟩
  obtain ⟨e, P, -, -, full, ex, ap⟩ := Mx.exists_full (k := K) (ι := α) fun i j => x i j
  have comm {c : K} (h : c ⫫ fun i j => x i j) (i j) : Commute (emb K F c) (x i j) :=
    ((emb K F).apart (h.imp fun _ h => ⟨h.1, (h.2.apply i).apply j⟩)).commute
  obtain ⟨_, ⟨c, rfl⟩, k⟩ := Hall.Pad.exists_sample_of_fg (Submodule.fg_range (comb K fun j => ∑ i, emb K F (P.inj i) * x i j))
  choose t k using fun j => k ((Yoneda.range_comb ..).ge (Submodule.subset_span ⟨j, rfl⟩))
  have cut (i j) : emb K F (P.proj i) * ∑ i, emb K F (P.inj i) * x i j = emb K F e * x i j := by
    rw [Finset.mul_sum, Fintype.sum_eq_single i fun l n => by simp [← mul_assoc, ← map_mul, P.proj_inj_of_ne n.symm], ← mul_assoc, ← map_mul, P.proj_inj]
  refine ⟨.of fun j b => P.inj b * c j, .of fun b j => t j * emb K F (P.proj b), Matrix.ext fun i j => ?_⟩
  replace k := congrArg (emb K F (P.proj i) * ·) (k j)
  dsimp only at k
  rw [cut, ← mul_assoc, comb_eq, Finset.mul_sum] at k
  simp only [← mul_assoc, cut] at k
  rw [← mul_one (x i j), ← map_one (emb K F), ← show ∑ b, P.inj b * P.proj b = 1 from full, map_sum, Finset.mul_sum, mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  replace k := congrArg (emb K F (P.inj b) * · * emb K F (P.proj b)) k
  simp only [← mul_assoc, Finset.mul_sum, ← map_mul, P.inj_mul, (comm (ap b).1 ..).eq] at k
  simpa [mul_apply, mul_assoc] using k.symm

theorem exists_kill {M : I → Type} [∀ q, AddCommGroup (M q)] [∀ q, Module Kᵐᵒᵖ (M q)] (x : ∀ q, M q)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, Rk (Kᵐᵒᵖ ∙ x q) ⊥ ≤ .ofReal ε) : ∃ a : I → K, mk₃ a = 1 ∧ ∀ q, op (a q) • x q = 0 := by
  obtain ⟨a, z, l⟩ := exists_slow' (fun q (a : K) => op a • x q = 0) (fun _ a => ‖1 - a‖) (fun _ => ⟨0, by simp⟩) fun ε p => by
    filter_upwards [h _ (half_pos p)] with q l
    replace l := l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff p).2 (half_lt_self p))
    simp only [Rk_span, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff p, rkOf_field] at l
    obtain ⟨a, z, l⟩ := l
    obtain ⟨b, e⟩ := OpField.regular a
    refine ⟨a * b, by simp [mul_smul, (Submodule.mem_bot _).1 z], ?_⟩
    rw [rank_one_sub (by rw [← mul_assoc, e])]; linarith [(congrArg norm e).ge.trans (Laurent.rank_mul_le_left (a * b) a)]
  exact ⟨a, ((mk₃_eq_iff (a := 1) (b := a)).2 (mk₃_eq_zero.1 ((null_iff (a := (1 - a ·))).2 l))).symm.trans mk₃.map_one, z⟩

theorem comb_vec (z : β → I → F) (a : I → β → K) : Free.comb (vec K <| z ·) (fun b => mk₃ (a · b)) = vec K fun q => comb K (z · q) (a q) := by
  simp only [Free.comb_apply, op_vec, ← map_sum]; exact congrArg _ (funext fun _ => Finset.sum_apply ..)

theorem exists_terms {ι : Type} (x : ι → Up K) : ∃ a : I → ι → K, (fun b => mk₃ (a · b)) = x := by
  choose a e using fun b => mk₃_surjective (x b); exact ⟨fun q b => a b q, funext e⟩

theorem Rk_vec_le (z : β → I → F) (p : 0 ≤ r) (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, Rk (span Kᵐᵒᵖ (.range (z · q))) ⊥ ≤ .ofReal (r + ε)) :
    Rk (span (Up K)ᵐᵒᵖ (.range (vec K <| z ·))) ⊥ ≤ .ofReal r := by
  classical
  choose E i e using fun q => Mx.saturated_iff_img.1 ((Free.saturated_ideal (K := K) (0 : F)).comap (comb K (z · q)))
  have ker (q) : (comb K (z · q)).ker = Mx.ker (1 - E q) := by
    rw [LinearMap.ker, ← ideal_zero, e]; ext x; simp only [Mx.mem_ker, sub_mulVec, one_mulVec, sub_eq_zero, Mx.mem_img]
    exact ⟨by rintro ⟨y, rfl⟩; simp [i], fun h => ⟨x, h.symm⟩⟩
  refine le_trans (b := Rk (Mx.img (limitMatrix (1 - E ·))) ⊥) ?_ ((Mx.Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε k =>
    le_of_tendsto (tendsto_limitMatrix _) ((h ε k).mono fun q l => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_))))
  · rw [← Free.range_comb, Mx.img, Rk.range_left, Rk.range_left]
    refine Rk.anti_right fun x m => ?_
    obtain ⟨a, rfl⟩ := exists_terms x
    replace m := congrArg (Free.comb (C := Up K) (vec K <| z ·)) ((Over.Flat.limitMatrix_mulVec₂ (1 - E ·) a).symm.trans m)
    rw [comb_vec z fun q => (1 - E q) *ᵥ a q, map_zero] at m
    refine (comb_vec z a).trans (.trans (congrArg _ (funext fun q => LinearMap.sub_mem_ker_iff.1 ?_)) m)
    simp [ker, sub_mulVec, sub_mul, i]
  · rwa [← Mx.Rk_img, Mx.img, Rk.range_left, ← LinearMap.ker, ← Mx.ker, ← ker, LinearMap.ker, ← Rk.range_left, Yoneda.range_comb]

theorem Rk_le_of_finite {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] {X Y : Submodule Kᵐᵒᵖ M} {r}
    (h : ∀ (n : ℕ) (x : Fin n → M), (∀ b, x b ∈ X) → Rk (span Kᵐᵒᵖ (.range x)) Y ≤ r) : Rk X Y ≤ r := not_lt.1 fun l => by
  obtain ⟨Z, le, g, l⟩ := Rk.exists_fg_of_lt l
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  exact l.not_ge (h n x fun b => le (Submodule.subset_span ⟨b, rfl⟩))

theorem exists_share {z : β → I → F} (h : ∀ b, vec K (z b) = 0) : ∃ (y : I → F) (a : I → K), mk₃ y = 0 ∧ mk₃ a = 1 ∧ ∀ b q, ev (y q) ∣ z b q * emb K F (a q) := by
  choose y a p k e using fun b => vec_eq_zero.1 (h b)
  choose Y d l using fun q => exists_dvd_all .univ (y · q)
  choose A f m using fun q => exists_fix_all .univ (a · q)
  choose B r using fun q => OpField.regular (A q)
  have null {R : Type} [OpField R] {y : β → I → R} {Y : I → R} (p : ∀ b, mk₃ (y b) = 0) (l : ∀ q, ‖Y q‖ ≤ ∑ b, ‖y b q‖) : mk₃ Y = 0 :=
    mk₃_eq_zero.2 (squeeze_zero (fun _ => norm_nonneg _) l (by simpa using tendsto_finsetSum .univ fun b _ => mk₃_eq_zero.1 (p b)))
  refine ⟨Y, 1 - B * A, null p l, by simp [null k m], fun b q => ?_⟩
  obtain ⟨u, w, e⟩ := e b q
  have : a b q * (1 - B * A) q = 0 := by rw [← f q b (by simp), mul_assoc]; simp [mul_sub, ← mul_assoc (A q), r]
  rw [e, add_mul, mul_assoc w, ← map_mul, this]; simpa [mul_assoc] using (map_dvd ev (d q b (by simp))).mul_right _

def area (v : ℝ × ℝ) : ℝ := max v.1 0 * max v.2 0

theorem area_nonneg (v) : 0 ≤ area v := by unfold area; positivity

variable (α) in
def fixed (P : K) : Submodule Kᵐᵒᵖ (α → K) := ⟨⟨⟨{c | ∀ l, P * c l = c l}, fun h k l => by simp [mul_add, h l, k l]⟩, by simp⟩, fun _ _ h l => by simp [← mul_assoc, h l]⟩

variable (K F) in
structure Pads where
  (κ n : I → ℕ)
  pos (q : I) : 0 < κ q
  top : Tendsto κ tripleUltrafilter atTop
  V : I → ℝ × ℝ → K
  E (q : I) : Fin (n q) → F
  nested (q : I) {v w : ℝ × ℝ} : v ≤ w → V q w * V q v = V q v
  size (v : ℝ × ℝ) : Tendsto (fun q => n q * ‖V q v‖ / κ q) tripleUltrafilter (𝓝 (area v))
  rich (v : ℝ × ℝ) : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∀ y, Rk (fixed _ (V q v) ⊓ (ideal K y).comap (comb K (E q))) ⊥ ≤ .ofReal (κ q * (‖y‖ * area v + ε))

namespace Pads
variable (S : Pads K F) {q : I} {x : AmbientSpace K F}

def cut (q : I) (v : ℝ × ℝ) : K := ev (S.V q v) * od (corner K (S.κ q))

theorem cut_cut (q) (l : v ≤ w) : S.cut q w * S.cut q v = S.cut q v := by
  rw [cut, cut, (evenEmbedding_apart_oddEmbedding (S.V q v) _).commute.symm.mul_mul_mul_comm, ← map_mul, ← map_mul, S.nested q l, corner_spec.1]

abbrev Coeffs : Type := ∀ q, Fin (S.n q) → K

def Has (v : ℝ × ℝ) (c : S.Coeffs) : Prop := ∀ q l, S.cut q v * c q l = c q l

def out : S.Coeffs →+ AmbientSpace K F := .mk' (fun c => vec K fun q => comb K (ev <| S.E q ·) (c q)) fun _ _ => by rw [← map_add]; exact congrArg _ (funext fun _ => map_add ..)

theorem out_apply (c) : S.out c = vec K fun q => comb K (ev <| S.E q ·) (c q) := rfl

theorem op_out (a : I → K) (c) : op (mk₃ a) • S.out c = S.out fun q => op (a q) • c q := by simp only [out_apply, op_vec, map_smul]; rfl

def upTo (v : ℝ × ℝ) : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F) where
  carrier := {x | ∃ c, S.Has v c ∧ S.out c = x}
  zero_mem' := ⟨0, fun _ _ => mul_zero _, map_zero _⟩
  add_mem' := by rintro _ _ ⟨c, h, rfl⟩ ⟨d, k, rfl⟩; exact ⟨c + d, fun q => (fixed _ _).add_mem (h q) (k q), map_add ..⟩
  smul_mem' := MulOpposite.forall.2 <| mk₃_surjective.forall.2 <| by rintro a _ ⟨c, h, rfl⟩; exact ⟨_, fun q => (fixed _ _).smul_mem _ (h q), (S.op_out a c).symm⟩

variable {S} {c : S.Coeffs}

theorem Has.mono (h : S.Has v c) (l : v ≤ w) : S.Has w c := fun q i => by rw [← h q i, ← mul_assoc, S.cut_cut q l]

theorem Has.smul (h : S.Has v c) (a : I → K) : S.Has v fun q => op (a q) • c q := fun q => (fixed _ _).smul_mem _ (h q)

variable (S) in
def pad (q : I) (v : ℝ × ℝ) (l : Fin (S.n q)) : F := S.E q l * emb K F (S.V q v)

theorem V_mul {x} (h : S.cut q v * x = x) : ev (S.V q v) * x = x := by
  rw [← h, cut, ← mul_assoc, ← mul_assoc, ← map_mul, S.nested q le_rfl]

theorem comb_pad {c : Fin (S.n q) → K} (h : ∀ l, S.cut q v * c l = c l) : comb K (ev <| S.pad q v ·) c = comb K (ev <| S.E q ·) c := by
  simp only [comb_eq, pad, map_mul, ← map_ev, mul_assoc]; simp only [← map_mul, V_mul (h _)]

variable (S)

theorem upTo_mono : Monotone S.upTo := fun _ _ l _ => .imp fun _ => .imp_left (·.mono l)

theorem eventually_even (v) {ε} (p : 0 < ε) :
    ∀ᶠ q in tripleUltrafilter, ∀ y, Rk (fixed _ (S.cut q v) ⊓ (ideal K (ev y)).comap (comb K (ev <| S.E q ·))) ⊥ ≤ .ofReal (‖y‖ * area v + ε) := by
  classical
  filter_upwards [S.rich v ε p] with q l y
  obtain ⟨P, -, e⟩ := Mx.saturated_iff_img.1 (Rk.closed_closure (fixed _ (S.V q v) ⊓ (ideal K y).comap (comb K (S.E q))))
  have := S.pos q
  have := area_nonneg v
  specialize l y
  rw [← Rk.closure_left, e, Mx.Rk_img, ENNReal.ofReal_le_ofReal_iff (by positivity)] at l
  have ap : od (corner K (S.κ q)) ⫫ P.map ev := ⟨_, lies_range_odd_oddEmbedding _, lies_pi.2 fun _ => lies_pi.2 fun _ => (lies_ev _).mono disjoint_halves.subset_compl_right⟩
  refine (Rk.mono_left (X' := Mx.img (od (corner K (S.κ q)) • P.map ev)) fun c m => ?_).trans ((Mx.Rk_img _).trans_le (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨h, k⟩ : (∀ l, S.cut q v * c l = c l) ∧ ev y ∣ comb K (ev <| S.E q ·) c := m
    rw [← comb_pad h] at k
    rw [← show Mx.lin (diagonal fun _ => S.cut q v) c = c from funext fun l => by rw [Mx.lin_apply, mulVec_diagonal, h]]
    refine (Submodule.span_le (p := (Mx.img _).comap _)).2 ?_ (Free.mem_span_ev (s := S.pad q v) (y := y) k)
    rintro _ ⟨c, m, rfl⟩
    obtain ⟨x, k⟩ := e.le (Rk.le_closure _ (show (S.V q v * c ·) ∈ _ from ⟨fun _ => by rw [← mul_assoc, S.nested q le_rfl], by simpa [pad, mul_assoc] using m⟩))
    refine ⟨ev ∘ x, funext fun l => ?_⟩
    rw [Mx.lin_apply] at k
    rw [Mx.lin_apply, smul_mulVec, Pi.smul_apply, ← RingHom.map_mulVec, k]
    simp [mulVec_diagonal, cut, (evenEmbedding_apart_oddEmbedding (S.V q v) _).commute.eq, mul_assoc]
  · rw [Mx.rk_smul ap, Mx.rk_map (by simp), rkOf_field, norm_auxMap, corner_spec.2]; rwa [inv_mul_le_iff₀ (by positivity)]

theorem eventually_le (v) {y : I → F} (t : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 r)) {ε} (p : 0 < ε) :
    ∀ᶠ q in tripleUltrafilter, Rk (fixed _ (S.cut q v) ⊓ (ideal K (ev (y q))).comap (comb K (ev <| S.E q ·))) ⊥ ≤ .ofReal (r * area v + ε) := by
  filter_upwards [S.eventually_even v (half_pos p), (t.mul_const (area v)).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with q h l
  exact (h _).trans (ENNReal.ofReal_le_ofReal (by linarith))

variable {S} in
theorem Has.exists_kill (h : S.Has v c) (z : S.out c = 0) : ∃ a : I → K, mk₃ a = 1 ∧ ∀ q l, c q l * a q = 0 := by
  obtain ⟨y, a, n, one, d⟩ := mem_nulls.1 (vec_eq_zero.1 z)
  obtain ⟨b, e, k⟩ := Yoneda.exists_kill (K := K) (fun q => op (a q) • c q) fun ε p => (S.eventually_le v (mk₃_eq_zero.1 n) p).mono fun q l =>
    by rw [zero_mul, zero_add] at l; exact le_trans (Rk.mono_left <| by rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf, Submodule.mem_comap, map_smul]; exact ⟨h.smul a q, d q⟩) l
  exact ⟨a * b, by simp [one, e], fun q l => by simpa [mul_assoc] using congrFun (k q) l⟩

theorem even {X} (l : X ≤ S.upTo v) {y : Up F} (h : ∀ x ∈ X, ∃ z : AmbientSpace K F, y • z = x) : Rk X ⊥ ≤ .ofReal (‖y‖ * area v) := Rk_le_of_finite fun n x m => by
  choose c has e using fun b => l (m b)
  obtain rfl := funext e
  obtain ⟨y, rfl⟩ := mk₃_surjective y
  choose z e using fun b => vec_surjective.exists.1 (h _ (m b))
  obtain ⟨u, a, null, one, d⟩ := exists_share (K := K) fun b => (map_sub ..).trans (sub_eq_zero.2 ((e b).symm.trans (smul_vec ..)))
  choose Y p p' le using fun q => exists_gcd (y q) (u q)
  have k (b) : S.out (c b) = S.out fun q => op (a q) • c b q := by rw [← op_out, one, op_one, one_smul]
  have := area_nonneg v
  have small : ‖mk₃ Y‖ ≤ ‖mk₃ y‖ := le_of_tendsto_of_tendsto' (tendsto_mk₃ Y) (by simpa using (tendsto_mk₃ y).add (mk₃_eq_zero.1 null)) le
  rw [funext k]; grw [← small]
  refine Rk_vec_le _ (by positivity) fun ε pos => (S.eventually_le v (tendsto_mk₃ Y) pos).mono fun q => le_trans <|
    le_trans (Rk.mono (Submodule.span_le.2 ?_) (by simp)) (Rk.map_le (comb K (ev <| S.E q ·)) ..)
  rintro _ ⟨b, rfl⟩
  refine ⟨_, ⟨(has b).smul a q, ?_⟩, rfl⟩
  have := ((map_dvd ev ⟨_, (p' q).symm⟩).trans (d b q)).add (((map_dvd ev ⟨_, (p q).symm⟩).mul_right (z b q)).mul_right (emb K F (a q)))
  rw [← add_mul, Pi.sub_apply, sub_add_cancel] at this
  rwa [SetLike.mem_coe, Submodule.mem_comap, map_smul]

theorem Rk_upTo (v) : Rk (S.upTo v) ⊥ = .ofReal (area v) := by
  classical
  refine le_antisymm (by simpa using S.even (v := v) le_rfl (y := 1) fun x _ => ⟨x, one_smul ..⟩) ?_
  obtain ⟨m, lt⟩ := exists_nat_gt (area v)
  let E (q) : Matrix (Fin (S.n q)) _ K := diagonal fun _ => S.cut q v
  have i (q) : E q * E q = E q := by simp [E, S.cut_cut]
  have t : Tendsto (Mx.rk <| E ·) tripleUltrafilter (𝓝 (area v)) := (S.size v).congr fun q => by
    simp [E, Mx.rk_diagonal, cut, (evenEmbedding_apart_oddEmbedding ..).rank_mul, corner_spec.2, div_eq_mul_inv, mul_assoc]
  have : ∀ q, ∃ (U : Matrix (Fin m) _ K) (W : Matrix _ (Fin m) K), Mx.rk (E q) ≤ m → W * U = E q := fun q =>
    (em _).elim (fun l => let ⟨U, W, e⟩ := exists_compress (i q) l; ⟨U, W, fun _ => e⟩) fun n => ⟨0, 0, (absurd · n)⟩
  choose U W e using this
  let f := Free.comb (C := Up K) fun b => S.out fun q l => (E q * W q) l b
  have val (a : I → Fin m → K) : f (fun b => mk₃ (a · b)) = S.out fun q => (E q * W q) *ᵥ a q := by
    simp only [f, Free.comb_apply, op_out, ← map_sum]; exact congrArg _ (funext₂ fun _ _ => by simp [mulVec, dotProduct])
  have has (a : I → Fin m → K) : S.Has v fun q => (E q * W q) *ᵥ a q := fun q l => by simp [← mulVec_mulVec, E, mulVec_diagonal, ← mul_assoc, S.cut_cut]
  refine le_trans (b := Rk (Mx.img (limitMatrix fun q => U q * (E q * W q))) ⊥) ?_ (le_trans ?_ (Rk.mono_left (X := f.range) ?_))
  · refine (ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto t (tendsto_limitMatrix _) ((t.eventually_le_const lt).mono fun q l => ?_))).trans (Mx.Rk_img _).ge
    refine le_trans (le_of_eq (congrArg _ ?_)) ((Mx.rk_mul_le_left _ (U q)).trans (Mx.rk_mul_le_right (W q) _))
    rw [← Matrix.mul_assoc, e q l, Matrix.mul_assoc, Matrix.mul_assoc, e q l, i, i]
  · rw [Mx.img, Rk.range_left, Rk.range_left]
    refine Rk.anti_right fun x z => ?_
    obtain ⟨a, rfl⟩ := exists_terms x
    obtain ⟨b, one, k⟩ := (has a).exists_kill ((val a).symm.trans z)
    refine (Over.Flat.limitMatrix_mulVec₂ _ a).trans (funext fun j => ?_)
    rw [← mul_one (mk₃ _), ← one, ← map_mul]
    refine .trans (congrArg _ (funext fun q => ?_)) (map_zero mk₃)
    rw [Pi.mul_apply, ← mulVec_mulVec, mulVec, dotProduct, Finset.sum_mul]; simp only [mul_assoc, k q]; simp
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := exists_terms x
    exact ⟨_, has a, (val a).symm⟩

def O (v : ℝ × ℝ) : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F) :=
  { carrier := {x | ∀ᶠ δ : ℝ in 𝓝[>] 0, x ∈ S.upTo (v - (δ, δ))}
    add_mem' h k := (h.out.and k.out).mono fun _ h => Submodule.add_mem _ h.1 h.2
    zero_mem' := by simp
    smul_mem' c _ h := h.out.mono fun _ => Submodule.smul_mem _ c }

theorem mem_O : x ∈ S.O v ↔ ∃ δ > 0, x ∈ S.upTo (v - (δ, δ)) := ⟨fun h => (eventually_mem_nhdsWithin.and h).exists,
  fun ⟨_, p, m⟩ => mem_of_superset (Ioc_mem_nhdsGT p) fun _ l => S.upTo_mono (sub_le_sub_left (Prod.mk_le_mk.2 ⟨l.2, l.2⟩) _) m⟩

theorem eventually_mem (m : x ∈ S.O v) : ∀ᶠ δ : ℝ in 𝓝[>] 0, x ∈ S.upTo (v - (δ, δ)) := m

theorem O_le (v) : S.O v ≤ S.upTo v := fun _ m => let ⟨_, p, m⟩ := S.mem_O.1 m; S.upTo_mono (sub_le_self _ (Prod.mk_le_mk.2 ⟨p.le, p.le⟩)) m

theorem O_mono : Monotone S.O := fun _ _ l _ m => S.mem_O.2 ((S.mem_O.1 m).imp fun _ h => ⟨h.1, S.upTo_mono (sub_le_sub_right l _) h.2⟩)

theorem Rk_O (v) : Rk (S.O v) ⊥ = .ofReal (area v) := by
  have t : Continuous fun δ : ℝ => ENNReal.ofReal (area (v - (δ, δ))) := ENNReal.continuous_ofReal.comp (by unfold area; fun_prop)
  refine ((Rk.mono_left (S.O_le v)).trans (S.Rk_upTo v).le).antisymm (le_of_tendsto (x := 𝓝[>] 0) ((t.tendsto' 0 _ (by simp [Prod.mk_zero_zero])).mono_left nhdsWithin_le_nhds) ?_)
  exact eventually_mem_nhdsWithin.mono fun δ p => (S.Rk_upTo _).ge.trans (Rk.mono_left fun _ m => S.mem_O.2 ⟨δ, p, m⟩)

def IsSample (v : ℝ × ℝ) (z : Up F) : Prop := ∃ c : S.Coeffs, mk₃ (fun q => comb K (S.pad q v) (c q)) = z

theorem exists_solutions [Serves K F] {v : α → ℝ × ℝ} (y : Matrix γ α (Up F)) {x : β → α → AmbientSpace K F} (m : ∀ b a, x b a ∈ S.upTo (v a)) (e : ∀ b g, ∑ a, y g a • x b a = 0) :
    ∃ z : Matrix α α (Up F), (∀ a b, S.IsSample (v a) (z a b)) ∧ y * z = 0 ∧ ∀ b, ∃ t : α → AmbientSpace K F, ∀ a, ∑ i, z a i • t i = x b a := by
  classical
  choose c has k using m
  choose Y eY using fun g a => mk₃_surjective (y g a)
  obtain ⟨u, t, null, one, d⟩ := exists_share (K := K) (z := fun (p : β × γ) q => ∑ a, ev (Y p.2 a q) * comb K (ev <| S.E q ·) (c p.1 a q)) fun p => by
    rw [← e p.1 p.2]; simp only [← k, ← eY, out_apply, smul_vec, ← map_sum, Finset.sum_fn]
  let s (q g) (p : α × Fin (S.n q)) := Y g p.1 q * S.pad q (v p.1) p.2
  have (q : I) : ∃ z : Matrix α α F, (∀ a b, ∃ c, comb K (S.pad q (v a)) c = z a b) ∧ (∀ g b, u q ∣ ∑ a, Y g a q * z a b) ∧
      ∀ b, ∃ w : α → F, ∀ a, ∑ i, ev (z a i) * w i = comb K (ev <| S.E q ·) (c b a q) * emb K F (t q) := by
    choose Q iQ eQ using fun g => Mx.saturated_iff_img.1 ((Free.saturated_ideal (K := K) (u q)).comap (comb K (s q g)))
    let N : Matrix (γ × α × Fin (S.n q)) _ K := .of fun p => (1 - Q p.1) p.2
    obtain ⟨N', reg, -⟩ := Mx.regular N
    let P := 1 - N' * N
    let A : Matrix α (α × Fin (S.n q)) F := .of fun a p => if p.1 = a then S.pad q (v p.1) p.2 else 0
    obtain ⟨w, T, eq⟩ := exists_sample K (A * P.map (emb K F))
    have val (a b) : (A * (P * w).map (emb K F)) a b = comb K (S.pad q (v a)) fun l => (P * w) (a, l) b := by
      rw [mul_apply, Fintype.sum_prod_type_right]; simp [A]
    refine ⟨A * (P * w).map (emb K F), fun a b => ⟨_, (val a b).symm⟩, fun g b => ?_, fun b => ?_⟩
    · have z : N * (P * w) = 0 := by simp [P, ← Matrix.mul_assoc, Matrix.mul_sub, reg]
      have : (1 - Q g) * (P * w) = 0 := Matrix.ext fun i j => congrFun₂ z (g, i) j
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
      have := (eQ g).ge (show ((P * w) · b) ∈ _ from ⟨((P * w) · b), funext fun i => (congrFun₂ this i b).symm⟩)
      simp only [val]; simpa [s, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc] using this
    let C (p : α × Fin (S.n q)) := c b p.1 q p.2 * t q
    have z : N.map ev *ᵥ C = 0 := funext fun p => by
      refine congrFun ((Submodule.span_le (p := Mx.ker ((1 - Q p.1).map ev))).2 ?_ (Free.mem_span_ev (s := s q p.1) (y := u q) (x := C) ?_)) p.2
      · rintro _ ⟨c, m, rfl⟩
        obtain ⟨c, rfl⟩ := (eQ p.1).le m
        exact funext fun i => (RingHom.map_mulVec ev ..).symm.trans (by simp [Matrix.sub_mul, iQ])
      · have := d (b, p.1) q
        simp only [← comb_pad (has b _ q)] at this
        simpa [s, C, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
    have fix : P.map ev *ᵥ C = C := by simp [P, Matrix.map_sub, sub_mulVec, ← mulVec_mulVec, z]
    refine ⟨T.map ev *ᵥ (emb K F ∘ C), fun a => ?_⟩
    change ((A * (P * w).map (emb K F)).map ev *ᵥ _) a = _
    rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.map_mul (L := P), ← Matrix.mul_assoc, eq, Matrix.map_mul, ← mulVec_mulVec,
      show (P.map (emb K F)).map ev *ᵥ (emb K F ∘ C) = emb K F ∘ C from funext fun i => by
        simpa [mulVec, dotProduct, map_ev] using congrArg (emb K F) (congrFun fix i), ← comb_pad (has b a q), mulVec, dotProduct, Fintype.sum_prod_type_right]
    simp [A, C, apply_ite ev, Finset.sum_mul, mul_assoc]
  choose z mem dvd w eq using this
  choose C mem using mem
  refine ⟨limitMatrix z, fun a b => ⟨(C · a b), congrArg _ (funext (mem · a b))⟩, Matrix.ext fun g b => ?_, fun b => ⟨fun i => vec K (w · b i), fun a => ?_⟩⟩
  · simp only [mul_apply, limitMatrix, of_apply, ← eY, ← map_mul, ← map_sum]
    exact null_mono null fun q => by obtain ⟨x, e⟩ := dvd q g b; simpa [e] using Laurent.rank_mul_le_left ..
  · simp only [limitMatrix, of_apply, smul_vec, ← map_sum, Finset.sum_fn, eq]
    rw [← op_vec, one, op_one, one_smul, ← k, out_apply]

end FormsAsCovers.Summit.Prime.Yoneda.Pads
