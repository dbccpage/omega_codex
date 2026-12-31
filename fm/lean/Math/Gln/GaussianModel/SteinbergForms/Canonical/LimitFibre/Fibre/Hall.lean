import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Completeness

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Lin.Sub
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {U : K.Mod ι} {θ ρ : ℝ}

theorem len_proj {q : Bop K} {A N : K.Mod κ} (o : q.On Sᶜ) (l : ‖q‖ ≤ 1) (e : q * q = q) (h : Lies S A) (k : Lies S N) (w : A ≲ N) :
    len ((diag κ (Bop.val q)).act A) N = q.rank * len A N := by
  have : (diag κ (Bop.val q)).act A = A ⊓ (sub (Bop.val q).range).pow κ := by
    refine le_antisymm (le_inf (diag_le_self o l h) ?_) fun x p => (mem_act _).2 ⟨x, p.1, funext fun i => ?_⟩
    · simp +contextual [SetLike.le_def, mem_act, diag_apply]
    · obtain ⟨y, h⟩ : ∃ y, sub.onMap (Bop.val q) y = fun _ => x i := by simpa using mem_pow.1 p.2 i
      simpa [diag_apply, h] using congr(sub.onMap (Bop.val $e) y ())
  rw [this]; exact SteinbergRankThree.len_inf_pow h k w (Class.HasMap.image o (Class.top _))

theorem flanders_len_inequality (c : S.Countable) {a b : K.Map ι κ} {N : K.Mod κ} (oa : On S a.graph) (ob : On S b.graph) (lu : Lies S U) (ln : Lies S N)
    (wa : a.act U ≲ ball 0) (wb : b.act U ≲ ball 0) (wn : ball 0 ≲ N) : ∃ ν : Bop K, ν.On Sᶜ ∧ ‖ν‖ ≤ 1 ∧
      2 * len (a.act U) N + len (b.act (U ⊓ a.submodulePreimage N)) (a.act U ⊔ N) ≤ 2 * len ((a + (diag κ (Bop.val ν)).comp b).act U) N := by
  obtain ⟨P⟩ := nonempty_packing (K := K) (ι := Bool) c
  obtain ⟨e, o, l, mul, r⟩ : ∃ e : Bool → Bool → Bop K, (∀ i j, (e i j).On Sᶜ) ∧ (∀ i j, ‖e i j‖ ≤ 1) ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∀ i, 1 ≤ 2 * (e i i).rank := by
    refine ⟨fun i j => P.u i * P.w j, fun i j => (P.on_u i).mul (P.on_w j), fun i j => by simpa using norm_mul_le_of_le (P.norm_u i) (P.norm_w j),
      fun i j k l => ?_, fun i => ?_⟩
    · dsimp only; rw [mul_assoc, ← mul_assoc (P.w j)]; split_ifs with h
      exacts [by rw [h, P.w_u, P.q_w], by simp [P.w_u_ne h]]
    · have h := (Bop.rank_mul_le_right (P.w i) _).trans (Bop.rank_mul_le_left (P.u i * P.w i) (P.u i))
      rw [mul_assoc, ← mul_assoc, P.w_u, P.q_q] at h
      have := P.rank_q; simp at this; dsimp only; linarith
  let d (i j) := diag κ (Bop.val (e i j))
  have dd (i j k l x) : d i j (d k l x) = if j = k then d i l x else 0 := by
    have := congr(diag κ (Bop.val $(mul i j k l)) x); rw [map_mul, map_mul] at this; exact this.trans (by split <;> simp [d])
  have ca (i j x) : a (diag ι (Bop.val (e i j)) x) = d i j (a x) := congr($(Filling.Limit.comp_diag oa (o i j)) x)
  have cb (i j x) : b (diag ι (Bop.val (e i j)) x) = d i j (b x) := congr($(Filling.Limit.comp_diag ob (o i j)) x)
  have dN (i j) : (d i j).act N ≤ N := diag_le_self (o i j) (l i j) ln
  have half (i) {A} (h : Lies S A) (w : A ≲ N) : len A N ≤ 2 * len ((d i i).act A) N := by
    rw [len_proj (o i i) (l i i) (by simp [mul]) h ln w]; nlinarith [r i, len_nonneg A N]
  refine ⟨e true false, o _ _, l _ _, ?_⟩
  change _ ≤ 2 * len ((a + (d true false).comp b).act U) N
  generalize hf : a + (d true false).comp b = f
  have wf : f.act U ≲ ball 0 := hf ▸ (act_add_le ..).trans_within (wa.sup (by rw [act_comp]; exact diag_within _ wb))
  have dU (i j) : (f.comp (diag ι (Bop.val (e i j)))).act U ≤ f.act U := by rw [act_comp]; exact act_mono _ (diag_le_self (o i j) (l i j) lu)
  have h₁ : (d false false).comp f = (d false false).comp a := by subst hf; ext1; simp [dd]
  have h₂ : (d true true).comp a = f.comp (diag ι (Bop.val (e true true))) := by subst hf; ext1; simp [ca, cb, dd]
  have h₃ : (d true true).comp b = f.comp (diag ι (Bop.val (e false true))) - (d false true).comp a := by subst hf; ext1; simp [ca, cb, dd]
  have h₄ : (d false false).comp (d true true) = 0 := by ext1; simp [dd]
  have wB : b.act (U ⊓ a.submodulePreimage N) ⊔ a.act U ≲ N := (((act_mono b inf_le_left).trans_within wb).sup wa).trans wn
  have A := half false (Lies.act lu oa) (wa.trans wn)
  have B := half true ((Lies S).sup (Lies.act ((Lies S).inf lu (Lies.lies_submodulePreimage ln oa)) ob) (Lies.act lu oa)) wB
  have wf' := wf.trans wn
  have C : len ((d true true).act (b.act (U ⊓ a.submodulePreimage N) ⊔ a.act U)) N ≤ len ((f.act U ⊔ N) ⊓ (d false false).submodulePreimage N) N := by
    refine len_mono_left (le_inf ?_ (act_le_iff.1 (by rw [← act_comp, h₄]; simp))) _
    rw [act_sup, ← act_comp, ← act_comp, h₂, h₃]
    refine sup_le ((act_sub_le ..).trans (sup_le_sup ((act_mono _ inf_le_left).trans (dU _ _)) ?_)) (le_sup_of_le_left (dU _ _))
    rw [act_comp]; exact (act_mono _ (act_le_iff.2 inf_le_right)).trans (dN _ _)
  have D := len_eq_of_le_right (f.act U ⊔ N) (act_le_iff.1 (dN false false))
  rw [len_sup, len_sup_of_le (act_le_iff.1 (dN _ _)), ← FilledFibreForms.len_act_eq _ _ _ ((diag_within (t := 0) _ wf).trans wn), ← act_comp, h₁, act_comp] at D
  rw [len_sup_eq _ _ _ wB] at B
  linarith

variable {Y : Frames n K} {v : Y.Vertex} {E : Divisor n} {Φ : K.Map ι κ} {N : K.Mod κ}

def Short (v : Y.Vertex) (E : Divisor n) (Φ : K.Map ι κ) (U : K.Mod ι) (N : K.Mod κ) (ρ : ℝ) : Prop := ∃ S : Set Site, S.Countable ∧
  ∀ r, v.Vanishes E (v.height E) r → Off S r → Off Y.sites r → len (((diag κ (Bop.val (v.value r))).comp Φ).act U) N ≤ ρ

theorem value_le {r} (h : v.Vanishes E (v.height E) r) (o : Off Y.sites r) : (diag κ (Bop.val (v.value r))).act (ball 0) ≤ ball 0 :=
  Filling.Limit.diag_act_le (Bop.deep_iff.2 (by simpa using (v.vanishes_iff_value h.mem o).1 h))

theorem Short.step (h : Short v E Φ U N ρ) (p : 0 ≤ ρ) (w : Φ.act U ≤ ball 0) (wn : ball 0 ≲ N) : ∃ a : K.Map κ κ, a.act (ball 0) ≤ ball 0 ∧
    len ((a.comp Φ).act U) N ≤ ρ ∧ Short v E Φ (U ⊓ (a.comp Φ).submodulePreimage N) ((a.comp Φ).act U ⊔ N) (2 / 3 * ρ) := by
  by_cases z : Short v E Φ U N (2 / 3 * ρ)
  · exact ⟨0, by simp, by simpa, by rw [inf_eq_left.2 (act_le_iff.1 (by simp))]; simpa⟩
  obtain ⟨S, c, h⟩ := h
  let f (r) := (diag κ (Bop.val (v.value r))).comp Φ
  obtain ⟨r, i, o, o', big⟩ : ∃ r, v.Vanishes E (v.height E) r ∧ Off S r ∧ Off Y.sites r ∧ 2 / 3 * ρ < len ((f r).act U) N := by
    by_contra! k; exact z ⟨S, c, k⟩
  refine ⟨_, value_le i o', h r i o o', S, c, fun s j q q' => ?_⟩
  obtain ⟨⟨A, a, oa⟩, ⟨B, b, ob⟩, ⟨C, c', lu⟩, D, d, ln⟩ := And.intro (exists_on (f r).graph) (And.intro (exists_on (f s).graph) (And.intro (exists_lies U) (exists_lies N)))
  have bd {r} (i : v.Vanishes E (v.height E) r) (o : Off Y.sites r) : (f r).act U ≲ ball 0 := Within.of_le (by grw [act_comp, w, value_le i o])
  obtain ⟨ν, off, le, key⟩ := flanders_len_inequality (S := S ∪ Y.sites ∪ A ∪ B ∪ C ∪ D) (by simp [*, Y.countable]) (On.mono oa (by tauto_set)) (On.mono ob (by tauto_set))
    (Lies.mono lu (by tauto_set)) (Lies.mono ln (by tauto_set)) (bd i o') (bd j q') wn
  have x : ν.On Y.sitesᶜ := off.mono (Set.compl_subset_compl.2 (by tauto_set))
  have y : Off Y.sites ((fun _ => ν) * s) := .mul (fun _ => x) q'
  have k : v.Vanishes E (v.height E) ((fun _ => ν) * s) := by simpa using (Frames.List.Integral.const le).vanishes.mul j
  have := h _ (i.add k) (o.add (.mul (fun _ => off.mono (Set.compl_subset_compl.2 (by tauto_set))) q)) (o'.add y)
  rw [v.value_add i.mem k.mem o' y, v.value_mul (Y.const_mem ν) j.mem (fun _ => x) q', v.value_const x,
    show (diag κ (Bop.val (v.value r + ν * v.value s))).comp Φ = f r + (diag κ (Bop.val ν)).comp (f s) by ext1; simp [f]] at this
  linarith

theorem Short.exists_le (h : Short v E Φ U N ρ) (p : 0 < ρ) (w : Φ.act U ≤ ball 0) (lo : ball θ ≤ N) (t : 0 ≤ θ) :
    ∃ U' ≤ U, twist θ U ≤ U' ∧ len U U' ≤ 4 * ρ ∧ ∃ N', N' ≲ N ∧ len N' N ≤ 4 * ρ ∧
      ∃ S : Set Site, S.Countable ∧ ∀ r, v.Vanishes E (v.height E) r → Off S r → Off Y.sites r → (diag κ (Bop.val (v.value r))).act (Φ.act U') ≤ N' := by
  let P (k : ℕ) (x : K.Mod ι × K.Mod κ) := x.1 ∈ Set.Icc (twist θ U) U ∧ x.2 ∈ Set.Icc N (ball 0 ⊔ N) ∧ Short v E Φ x.1 x.2 ((2 / 3) ^ k * ρ) ∧
    len U x.1 ≤ 3 * ρ - 3 * ((2 / 3) ^ k * ρ) ∧ len x.2 N ≤ 3 * ρ - 3 * ((2 / 3) ^ k * ρ)
  have step (k x) (h : P k x) : ∃ y, P (k + 1) y ∧ y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
    obtain ⟨X, Z⟩ := x
    obtain ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩, s, l₁, l₂⟩ := h; dsimp only at x₁ x₂ z₁ z₂ s l₁ l₂
    obtain ⟨a, i, l, s⟩ := s.step (by positivity) ((act_mono _ x₂).trans w) (by within)
    have b : (a.comp Φ).act U ≤ ball 0 := by grw [act_comp, w, i]
    generalize a.comp Φ = f at *
    have b' := (act_mono f x₂).trans b
    have c : twist θ U ≤ f.submodulePreimage Z := act_le_iff.1 (by grw [act_twist, ← z₁, ← lo]; simpa using (twist θ).mono b)
    refine ⟨(X ⊓ f.submodulePreimage Z, f.act X ⊔ Z), ⟨⟨le_inf x₁ c, inf_le_of_left_le x₂⟩, ⟨le_sup_of_le_right z₁, sup_le (le_sup_of_le_left b') z₂⟩,
      by rwa [pow_succ', mul_assoc], ?_, ?_⟩, inf_le_left, le_sup_right⟩
    · have := len_triangle U X (X ⊓ f.submodulePreimage Z)
      rw [len_inf, ← FilledFibreForms.len_act_eq f X Z (by within)] at this; rw [pow_succ]; dsimp only; linarith
    · have := len_triangle (f.act X ⊔ Z) Z N
      rw [len_sup] at this; rw [pow_succ]; dsimp only; linarith
  choose! f hf using step
  let x (k : ℕ) : K.Mod ι × K.Mod κ := Nat.rec (U, N) f k
  have H (k) : P k (x k) := k.rec ⟨⟨twist_le _ t, le_rfl⟩, ⟨le_rfl, le_sup_right⟩, by simpa [x], by simp [x], by simp [x]⟩ fun k h => (hf k _ h).1
  have anti : Antitone (x · |>.1) := antitone_nat_of_succ_le fun k => (hf k _ (H k)).2.1
  have mono : Monotone (x · |>.2) := monotone_nat_of_le_succ fun k => (hf k _ (H k)).2.2
  have A : HasInf (x · |>.1) := hasInf_of_le (fun k => (H k).1.1) 0 (within_twist θ U)
  have B : HasSup (x · |>.2) := hasSup_of_le (fun k => (H k).2.1.2) 0 (show _ ≲ N by within)
  clear_value x
  have pos (k : ℕ) : 0 ≤ (2 / 3) ^ k * ρ := by positivity
  obtain ⟨⟨j, a₁, a₂⟩, k, b₁, b₂⟩ := And.intro (A.exists_near anti.directed_ge p) (B.exists_near mono.directed_le p)
  have wk : (x k).2 ≲ N := (H k).2.1.2.trans_within (by within)
  choose S c s using fun k => (H k).2.2.1
  refine ⟨_, (A.le 0).trans (H 0).1.2, A.le_iff.2 fun k => (H k).1.1, ?_, _, b₁.trans wk, ?_, ⋃ k, S k, Set.countable_iUnion c, fun r i o o' => ?_⟩
  · linarith [len_triangle U _ _ ((within_twist θ U).trans_le (H j).1.1) a₁, (H j).2.2.2.1, pos j]
  · linarith [len_triangle _ _ N b₁ wk, (H k).2.2.2.2, pos k]
  have bd (k) : ((diag κ (Bop.val (v.value r))).comp Φ).act (x k).1 ≲ (x k).2 :=
    (ball_within_ball 0 θ).mono (by grw [act_comp, (H k).1.2, w, value_le i o']) (lo.trans (H k).2.1.1)
  rw [← act_comp]
  refine le_of_len ((bd 0).mono (act_mono _ (A.le 0)) (B.le 0)) (ge_of_tendsto' (f := fun k : ℕ => (2 / 3) ^ k * ρ) (x := atTop) ?_ fun k =>
    (len_mono (act_mono _ (A.le k)) (B.le k) (bd k)).trans (s k r i (o.mono (Set.subset_iUnion S k)) o'))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_const ρ

end SteinbergForms.Canonical.Limit
