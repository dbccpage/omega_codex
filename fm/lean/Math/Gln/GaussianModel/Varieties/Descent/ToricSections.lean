import Gln.GaussianModel.Varieties.Descent.ConjugateTypes
import Gln.GaussianModel.Varieties.Descent.Formulas
import Gln.GaussianModel.Varieties.Descent.SplitKernel
import Gln.GaussianModel.Varieties.MarkedSpace.ToricMatrices
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter TensorProduct
open GaussianFoundations (Site)
open RamanujanBound (copyAlong)
open Heart (Bundle Stage Turn Toric)
variable {R : Type} [OpField R] [Algebra Qbar R] {S : Blocks} {T D : Set Site}

omit [Algebra Qbar R] in
theorem copy_trans (e k : Site ↪ Site) (x : R) : copyAlong k (copyAlong e x) = copyAlong (e.trans k) x := by
  obtain ⟨a, -, l⟩ := Apart.exists_frame ((Nominal.lies x).apart (lying R _).one_mem disjoint_compl_right)
  obtain ⟨g, p⟩ := Frame.exists_smul_eq a ⟨e ∘ a, e.2.comp a.injective⟩
  obtain ⟨h, q⟩ := Frame.exists_smul_eq (g • a) ⟨k ∘ e ∘ a, k.2.comp (e.2.comp a.injective)⟩
  replace p n : g (a n) = e (a n) := congr($p n)
  replace q n : h (g (a n)) = k (e (a n)) := congr($q n)
  rw [RamanujanBound.copyAlong_eq (g := g) l (by simpa), RamanujanBound.copyAlong_eq (g := h * g) l (by simpa), RamanujanBound.copyAlong_eq (g := h) (l.image g) (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; rw [q, p]), mul_smul]

abbrev moveBy (H : Site ↪ Site) : R →ₐ[Qbar] R := ⟨copyAlong H, RamanujanBound.copyAlong_algebraMap⟩

variable (R) in
structure Adapted (T : Set Site) (H : Site ↪ Site) : Prop where
  even (c : R) : Lies T c → Heart.even (moveBy H) c = c
  odd : ∃ a : Site ↪ Site, Disjoint T (.range a) ∧ ∀ c : R, Heart.odd (moveBy H) c = copyAlong a c

theorem Adapted.off {H} (h : Adapted R T H) (c : R) : Lies Tᶜ (Heart.odd (moveBy H) c) := let ⟨_, d, e⟩ := h.odd; e c ▸ (RamanujanBound.lies_copyAlong ..).mono d.subset_compl_left
theorem Adapted.mono {H} (h : Adapted R T H) (l : D ⊆ T) : Adapted R D H := ⟨fun c k => h.1 c (k.mono l), h.2.imp fun _ => And.imp_left (·.mono_left l)⟩

variable (R) in
theorem exists_adapted (cT : T.Countable) (cD : D.Countable) (d : Disjoint T D) : ∃ H, Adapted R T H ∧ ∀ c : R, Lies D c → Heart.odd (moveBy H) c = c := by
  classical
  obtain ⟨j, r⟩ := Angles.Exact.exists_onto_compl (cT.union cD)
  have new s : j s ∉ T ∪ D := r.subset ⟨s, rfl⟩
  let h := Angles.Exact.halves
  let k : Site ⊕ Site ↪ Site := ⟨fun x => if x.elim (· ∈ D) (· ∈ T) then x.elim id id else j (h x), by
    have := j.injective; have := h.injective
    rintro (x | x) (y | y) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> grind⟩
  have comp (i : Site ↪ Site ⊕ Site) (c : R) : copyAlong (h.symm.toEmbedding.trans k) (copyAlong (i.trans h.toEmbedding) c) = copyAlong (i.trans k) c := by
    rw [copy_trans]; congr 2; ext; simp
  have fix {T e} {c : R} (l : Lies T c) (h : ∀ s ∈ T, (e : Site ↪ Site) s = s) : copyAlong e c = c := (RamanujanBound.copyAlong_eq (g := 1) l fun s m => (h s m).symm).trans (one_smul ..)
  exact ⟨_, ⟨fun c l => (comp .inr c).trans (fix l fun s m => ite_eq_left m), .trans .inl k, Set.disjoint_right.2 (by simp [k]; grind), comp .inl⟩,
    fun c l => (comp .inl c).trans (fix l fun s m => ite_eq_left m)⟩

theorem eventually_pull (t : Toric R S.width) : ∀ᶠ T in Site.large, ∀ (τ : Turn S.width) n, ∃ A : Matrix τ.μ τ.μ (R ⊗[Qbar] S.Ring),
    (∀ c f, Lies Tᶜ c → Commute A (.diagonal fun _ => c ⊗ₜ f)) ∧ ∀ H, Adapted R T H → Stage.pull ⟨τ, moveBy H⟩ n t = A := by
  induction t using TensorProduct.inductionOn with
  | add _ _ a b =>
    filter_upwards [a, b] with T a b τ n
    exact let ⟨A, a⟩ := a τ n; let ⟨B, b⟩ := b τ n; ⟨A + B, fun c f l => (a.1 c f l).add_left (b.1 c f l), fun H h => by rw [map_add, a.2 H h, b.2 H h]⟩
  | tmul c p =>
    obtain ⟨T₀, count, l⟩ := exists_lies c
    refine (Site.eventually_subset count).mono fun T sub τ n => ?_
    induction p using MvPolynomial.induction_on with
    | C a =>
      replace l := lies_smul a (l.mono sub)
      refine ⟨.diagonal fun _ => (a • c) ⊗ₜ 1, fun _ _ k => ((commute_lies l k disjoint_compl_right).tmul (.one_left _)).map (Matrix.scalar τ.μ), fun H h => ?_⟩
      rw [MvPolynomial.C_eq_smul_one, ← smul_tmul]; exact ((Stage.exists_pull ..).choose_spec.1 _).trans (by rw [Stage.κ, h.1 _ l])
    | add _ _ a b => exact let ⟨A, a⟩ := a; let ⟨B, b⟩ := b; ⟨A + B, fun c f l => (a.1 c f l).add_left (b.1 c f l), fun H h => by rw [tmul_add, map_add, a.2 H h, b.2 H h]⟩
    | mul_X p j a =>
      obtain ⟨A, a⟩ := a
      refine ⟨A * (τ.t (.X j)).map fun c => 1 ⊗ₜ (c • axis S n j), fun c f l => (a.1 c f l).mul_left (by ext; simp [-tmul_smul, mul_comm f]), fun H h => ?_⟩
      rw [← mul_one c, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, a.2 H h]; exact congrArg _ ((Stage.exists_pull ..).choose_spec.2 j)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def spread : R ⊗[Qbar] (S.Ring ⊗[Qbar] (ι → Qbar)) ≃ₗ[R] ι → R ⊗[Qbar] S.Ring where
  __ := (TensorProduct.assoc Qbar R S.Ring (ι → Qbar)).symm ≪≫ₗ piScalarRight Qbar Qbar _ ι
  map_smul' c t := by
    induction t with
    | tmul x t => ext; induction t <;> simp_all [tmul_add, smul_tmul']
    | add => simp_all

@[simp] theorem spread_tmul (c : R) (a : S.Ring) (f) (k : ι) : spread (c ⊗ₜ (a ⊗ₜ f)) k = (f k • c) ⊗ₜ a := rfl

theorem spread_right (c : R) (t) (k : ι) : spread (S := S) (Real.right c t) k = spread t k * c ⊗ₜ 1 := by
  induction t with
  | tmul x t => induction t <;> simp_all [tmul_add, add_mul]
  | add _ _ a b => simp only [map_add, Pi.add_apply, a, b, add_mul]
end

abbrev stage (S : Blocks) (n : ℕ) (H : Site ↪ Site) : Stage R S.width := ⟨Marked.turn S.width n, moveBy H⟩

structure Probe (K : Bundle R S.width) (n : ℕ → ℕ) (L : ℕ) where
  v : Window R S n
  a_eq : v.a = fun _ => (K.tw 1 : ℝ)
  L_eq : v.L = L
  (index coefs : Set Site)
  countable : (v.sites ∪ index ∪ coefs).Countable
  disjoint : Disjoint v.sites index
  apart : Disjoint (v.sites ∪ index) coefs
  C : ℕ
  q (i) : Real R index (⊤ : Submodule Qbar (K.cx.V 1 × (Marked.turn S.width (n i)).μ → Qbar)) (C * Fintype.card (Marked.turn S.width (n i)).μ)
  mat (i) : Matrix (K.cx.V 1 × (Marked.turn S.width (n i)).μ) (K.cx.V 0 × (Marked.turn S.width (n i)).μ) (R ⊗[Qbar] S.Ring)
  commute (i p r c f) : Lies coefsᶜ c → Commute (mat i p r) (c ⊗ₜ f)
  mat_eq (i H) : Adapted R coefs H → Matrix.comp _ _ _ _ _ ((K.cx.d 0).map ((stage S (n i) H).pull (n i))) = mat i

theorem exists_toricTestObject {F : Type} [OpField F] [Algebra Qbar F] (γ : Germs F R) (K : Bundle R S.width) (L) :
    ∃ T : Set Site, T.Countable ∧ ∀ᶠ C in atTop, ∃ P : Probe K γ.n L, P.v.sites ∪ P.index ∪ P.coefs = T ∧ P.v.C = C ∧ P.C = C := by
  obtain ⟨T, c, h⟩ := Site.exists_large (eventually_all.2 fun p => eventually_all.2 fun r => eventually_pull (K.cx.d 0 p r))
  choose A comm eq using h
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  let l : Frame := ⟨u, inj⟩
  refine ⟨_, ((Set.countable_range l.fst).union (Set.countable_range l.snd)).union c, ?_⟩
  filter_upwards [exists_window γ l.fst (fun _ : S.ι => K.tw 1) L, eventually_gt_atTop (Fintype.card (K.cx.V 1))] with C ⟨v, s, a, b, e⟩ big
  exact ⟨⟨v, a, b, .range l.snd, T, (v.countable.union (Set.countable_range _)).union c, s ▸ disjoint_frames.1 Frame.fst_apart_snd,
    s ▸ Set.disjoint_left.2 (by rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact new _), C, fun i => (Real.nonempty R _ _ (mul_pos big.bot_lt (by rw [Marked.card_turn]; positivity)) (by simp; gcongr)).some,
    fun i => Matrix.comp _ _ _ _ _ fun p r => A p r _ (γ.n i), fun i p r c f l => by simpa using! congr($((comm p.1 r.1 _ (γ.n i) c f l).eq) p.2 r.2),
    fun i H h => congrArg _ (funext₂ fun p r => eq p r _ _ H h)⟩, congrArg (· ∪ _ ∪ T) s, e, rfl⟩

namespace Probe
variable {K : Bundle R S.width} {n : ℕ → ℕ} {L : ℕ} (P : Probe K n L) (i : ℕ) {x c : R} {a d : ℤ} {f : S.Ring} {H : Site ↪ Site}

def sites := P.v.sites ∪ P.index ∪ P.coefs
abbrev real := (P.v.real i).prod (P.q i) P.disjoint
abbrev unfolds := (P.real i).unfolds.trans spread
def rows := spread.toLinearMap ∘ₗ (P.real i).vector
abbrev null := (P.mat i).vecMulLinear.ker.restrictScalars R

def totalAt : Submodule R R := (R ∙ (P.v.real i).top) ⊓ (R ∙ (P.q i).top) ⊓ ⨅ a, pre ((P.null i).comap (P.rows i)) ((P.v.varAt i).e a)

instance : Module.Finite R (P.totalAt i) :=
  have : Module.Finite R ((P.null i).comap (P.rows i)) := finite_ker ((P.mat i).vecMulLinear.restrictScalars R ∘ₗ P.rows i)
  by unfold totalAt; infer_instance

abbrev spot (n : ℕ) (j : Option S.Spot) : Submodule Qbar S.Ring := j.elim ⊤ (markSpace ·.mark n)
abbrev marksAt (a : ℤ) (j : Option S.Spot) (i) := P.totalAt i ⊓ (P.v.varAt i).deg a ⊓ (P.v.real i).cond (spot (n i) j)

variable {i}

theorem rows_apply (k) : P.rows i x k = (P.v.real i).vector (x * (P.q i).test (.proj k)) := by
  simp only [rows, LinearMap.comp_apply, Real.vector_apply, map_sum, Finset.sum_apply]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun p _ => ?_)
  simp [real, Real.prod, Real.test, Finset.mul_sum, Finset.sum_mul, sum_tmul, mul_assoc, fun r => (commute_lies ((P.v.real i).copies.2 p) ((P.q i).copies.2 r) P.disjoint).eq]

theorem rows_off (l : Lies P.sitesᶜ c) : P.rows i (x * c) = (P.rows i x · * c ⊗ₜ 1) :=
  (congrArg spread (Real.vector_off _ (l.mono (Set.compl_subset_compl.2 Set.subset_union_left)))).trans (funext (spread_right _ _))

theorem mul_null {t} (m : t ∈ P.null i) (l : Lies P.coefsᶜ c) : (t · * c ⊗ₜ f) ∈ P.null i := funext fun r => by
  simpa [Matrix.vecMul, dotProduct, Finset.sum_mul, (P.commute i _ r c f l).right_comm] using congr($(show Matrix.vecMul t (P.mat i) = 0 from m) r * c ⊗ₜ[Qbar] f)

theorem off_keeps (l : Lies P.sitesᶜ c) : c ∈ keeping (P.totalAt i) ∧ ∀ a j, c ∈ keeping (P.marksAt a j i) := by
  have v : Disjoint P.v.sites P.sitesᶜ := Set.disjoint_compl_right_iff_subset.2 fun _ m => .inl (.inl m)
  have t : c ∈ keeping (P.totalAt i) := keeping_inf (keeping_inf (keeps_apart (span_apart ((Real.lies_top _).apart l v)))
    (keeps_apart (span_apart ((Real.lies_top _).apart l (Set.disjoint_compl_right_iff_subset.2 fun _ m => .inl (.inr m)))))) fun x m => (Submodule.mem_iInf _).2 fun a => by
      rw [mem_pre, ← (commute_lies (x := (P.v.varAt i).e a) P.v.lies_op l v).right_comm, Submodule.mem_comap, P.rows_off l]
      exact P.mul_null ((Submodule.mem_iInf _).1 m a) (l.mono (Set.compl_subset_compl.2 Set.subset_union_right))
  exact ⟨t, fun a j => keeping_inf (keeping_inf t (keeps_apart (span_apart (P.v.lies_op.apart l v)))) (Real.keeps_cond _ (l.mono v.subset_compl_left))⟩

variable [Nonempty S.ι]

theorem rows_form (m : x ∈ (P.v.varAt i).deg a) (k : f ∈ S.sections (d • unit S (n i))) (w : a ∈ Finset.Icc (0 : ℤ) P.v.L) (w' : a + d ∈ Finset.Icc (0 : ℤ) P.v.L) :
    P.rows i (x * P.v.form i f) = (P.rows i x · * 1 ⊗ₜ f) := funext fun r => by
  rw [rows_apply, rows_apply, (commute_lies (x := P.v.form i f) P.v.lies_op (Real.lies_test _) P.disjoint).right_comm,
    Real.vector_map (f := .mulRight Qbar f) (y := x * (P.q i).test (.proj r) * P.v.form i f) _ fun l => P.v.slice_op.trans ((P.v.cut_apply (P.v.mul_mem ?_ k)).trans (ite_eq_left w'))]
  · induction (P.v.real i).vector _ with
    | tmul => simp
    | add _ _ a b => rw [map_add, a, b, add_mul]
  rw [Window.degree, ← rounded_add]
  exact (Real.mem_cond _).1 (Real.keeps_cond _ ((Real.lies_test _).mono P.disjoint.subset_compl_left) x ((P.v.span_eq w).le m).2) l

theorem _root_.GaussianVarieties.Descent.Window.e_eq_zero (v : Window R S n) (w : a ∉ Finset.Icc (0 : ℤ) v.L) : (v.varAt i).e a = 0 :=
  .trans (v.op_congr (ψ := v.cut i * 0) fun s m x k => congrArg (v.cut i) ((v.proj_apply k).trans (ite_eq_right (ne_of_mem_of_not_mem m w)))) (map_zero (v.op i))

theorem op_keeps {φ} (h : ∀ x ∈ P.totalAt i, ∀ a, P.rows i (x * P.v.op i φ * (P.v.varAt i).e a) ∈ P.null i) : P.v.op i φ ∈ keeping (P.totalAt i) := fun x m =>
  ⟨⟨Ideal.mem_span_singleton'.2 ⟨x * P.v.op i φ, by rw [mul_assoc, Window.op_top]⟩, keeps_apart (span_apart ((Real.lies_top _).apart P.v.lies_op P.disjoint.symm)) x m.1.2⟩,
    (Submodule.mem_iInf _).2 (h x m)⟩

theorem e_keeps : (P.v.varAt i).e a ∈ keeping (P.totalAt i) := P.op_keeps fun x m b => by
  rw [mul_assoc, show P.v.op i _ * _ = _ from P.v.validAt.1 a b]; split
  exacts [(Submodule.mem_iInf _).1 m.2 b, by simp only [mul_zero, map_zero, zero_mem]]

theorem forms_keep : P.v.forms i ⊆ keeping (P.totalAt i) := by
  rintro _ ⟨d, f, k, rfl⟩
  refine P.op_keeps fun x m b => ?_
  obtain ⟨a, rfl⟩ := add_right_surjective d b
  by_cases w' : a + d ∈ Finset.Icc (0 : ℤ) P.v.L
  swap; · simp only [P.v.e_eq_zero w', mul_zero, map_zero, zero_mem]
  rw [mul_assoc, ← show _ = P.v.op i _ * _ from (P.v.hasDeg k).1 a, ← mul_assoc]
  by_cases w : a ∈ Finset.Icc (0 : ℤ) P.v.L
  · rw [P.rows_form (Ideal.mem_span_singleton'.2 ⟨x, rfl⟩) k w w']; exact P.mul_null ((Submodule.mem_iInf _).1 m.2 a) (lying R _).one_mem
  · simp only [P.v.e_eq_zero w, mul_zero, zero_mul, map_zero, zero_mem]

theorem rows_mem (m : x ∈ R ∙ (P.q i).top) {I : Submodule Qbar S.Ring} : (∀ k, P.rows i x k ∈ I.baseChange R) ↔ x ∈ (P.v.real i).cond I := by
  have kp y (l : Lies P.index y) := (P.v.real i).keeps_cond (I := I) (l.mono P.disjoint.subset_compl_left)
  simp only [rows_apply, ← Submodule.mem_comap, ← Real.cond_eq]
  refine ⟨fun h => (P.q i).mem_of_test kp m fun φ => ?_, fun m _ => kp _ (Real.lies_test _) x m⟩
  convert Submodule.sum_mem (t := .univ) _ fun k _ => Submodule.smul_of_tower_mem _ (φ fun j => if k = j then 1 else 0) (h k)
  simp only [Real.test, φ.pi_apply_eq_sum_univ ((P.q i).b _), Finset.sum_smul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]; simp only [mul_smul_comm, smul_smul, LinearMap.proj_apply, smul_eq_mul, mul_comm (φ _)]

theorem shows (h : Adapted R P.sites H) (w : a ∈ Finset.Icc (0 : ℤ) L) : Shows (Heart.odd (moveBy H)) (P.unfolds i) (K.on (stage S (n i) H) (n i) a) (P.marksAt a · i) := by
  rw [← P.L_eq] at w
  have top : R ∙ (P.real i).top = (R ∙ (P.v.real i).top) ⊓ (R ∙ (P.q i).top) := by
    rw [Real.top_prod]; exact ((projects_span (Real.top_idem _)).inf (projects_span (Real.top_idem _)) (commute_lies (Real.lies_top _) (Real.lies_top _) P.disjoint)).span
  have off c := (h.off c).mono (Set.compl_subset_compl.2 (Set.subset_union_left (t := P.coefs)))
  have part j t : t ∈ (K.on (stage S (n i) H) (n i) a).part j ↔
      t ∈ P.null i ∧ (∀ k, t k ∈ (S.sections (rounded (P.v.a · + a) (n i))).baseChange R) ∧ ∀ k, t k ∈ (spot (n i) j).baseChange R := by
    rw [show rounded (P.v.a · + a) (n i) = fun k => (K.tw 1 + a) * unit S (n i) k by
      rw [P.a_eq]; exact funext fun k => .trans (congrArg Int.ceil (by rw [Int.cast_mul, Int.cast_add, Int.cast_natCast])) (Int.ceil_intCast (R := ℝ) ((K.tw 1 + a) * unit S (n i) k))]
    rw [null, ← P.mat_eq i H (h.mono Set.subset_union_right)]
    obtain _ | p := j
    exacts [⟨fun m => ⟨m.2, (m.1 · trivial), by simp⟩, fun m => ⟨fun k _ => m.2.1 k, m.1⟩⟩,
      ⟨fun m => ⟨m.1.2, (m.1.1 · trivial), (m.2 · trivial)⟩, fun m => ⟨⟨fun k _ => m.2.1 k, m.1⟩, fun k _ => m.2.2 k⟩⟩]
  refine ⟨fun j _ m => top.ge m.1.1.1, fun j => ?_, fun c => keeps_apart (span_apart ((Real.lies_top _).apart (off c) disjoint_compl_right)),
    fun c v => ((congrArg spread ((P.real i).unfolds_off (off c) v)).trans (funext (spread_right _ _))).symm⟩
  replace part := part j
  generalize (K.on (stage S (n i) H) (n i) a).part j = Y at *
  have : P.marksAt a j i = (R ∙ (P.real i).top) ⊓ (Y.comap spread.toLinearMap).comap (P.real i).vector := Submodule.ext fun x => by
    rw [top]
    refine ⟨fun m => ⟨m.1.1.1, (part (P.rows i x)).2 ⟨(P.v.validAt.projects a).mul m.1.2 ▸ (Submodule.mem_iInf _).1 m.1.1.2 a,
      (P.rows_mem m.1.1.1.2).2 ((P.v.span_eq w).le m.1.2).2, (P.rows_mem m.1.1.1.2).2 m.2⟩⟩, fun ⟨t, m⟩ => ?_⟩
    obtain ⟨z, deg, m⟩ := (part (P.rows i x)).1 m
    replace deg := (P.v.span_eq w).ge ⟨t.1, (P.rows_mem t.2).1 deg⟩
    refine ⟨⟨⟨t, (Submodule.mem_iInf _).2 fun b => ?_⟩, deg⟩, (P.rows_mem t.2).1 m⟩
    have e := (P.v.validAt.projects a).mul deg
    obtain rfl | ne := eq_or_ne a b; · rwa [mem_pre, e]
    rw [mem_pre, ← e, mul_assoc, P.v.validAt.1, ite_eq_right ne, mul_zero]; exact zero_mem _
  refine (Unfolds.push_trans ..).trans ?_
  rw [this]
  refine (congrArg _ (((P.real i).push_comap fun c l t m => ?_).trans (inf_of_le_right fun t m => ?_))).trans
    (Submodule.map_comap_eq_of_surjective spread.surjective Y) <;> replace m := (part (spread t)).1 m
  swap
  · rw [← spread.symm_apply_apply t, ← Finset.univ_sum_single (spread t), map_sum]
    refine sum_mem fun k _ => ?_
    obtain ⟨y, e⟩ := m.2.1 k
    rw [← e]; clear e
    induction y with
    | add _ _ a b => simpa only [map_add, Pi.single_add] using add_mem a b
    | tmul c y =>
      convert Submodule.tmul_mem_baseChange_of_mem c (Submodule.apply_mem_map₂ (TensorProduct.mk ..) (P.v.has w i y.2) (Submodule.mem_top (x := (Pi.single k 1 : _ → Qbar))))
      exact spread.symm_apply_eq.2 (funext fun r => by by_cases e : r = k <;> simp [e])
  · refine (part (spread _)).2 ?_
    rw [funext (spread_right c t)]
    exact ⟨P.mul_null m.1 (l.mono P.apart.subset_compl_right), fun k => Blocks.mul_mem_baseChange _ (m.2.1 k), fun k => Blocks.mul_mem_baseChange _ (m.2.2 k)⟩

theorem defect_eq (h : Adapted R P.sites H) (lo : 0 ≤ a) (hi : a + S.width < L) (A B : Flat S.Spot R) : letI M := K.on (stage S (n i) H) (n i)
    Heart.defect S (n i) (M · |>.val A.formula) (M · |>.val B.formula) a = (P.v.C * S.volume (n i) * (P.C * Fintype.card (Marked.turn S.width (n i)).μ) : ℕ) *
      homology (act <| (P.v.varAt i).x ·) (fun k => (A.map (Heart.odd (moveBy H))).eval (P.marksAt (a + k) · i)) fun k => (B.map (Heart.odd (moveBy H))).eval (P.marksAt (a + k) · i) := by
  have s (k : ℕ) (l : k ≤ S.width + 1) := P.shows (i := i) (a := a + k) h (by grind)
  have le (A : Flat S.Spot R) a := (A.map (Heart.odd (moveBy H))).eval_le (m := (P.marksAt a · i))
    (fun j => inf_le_inf_left _ (Real.cond_mono _ le_top)) fun _ => (P.off_keeps (h.off _)).2 a none
  have top a : P.marksAt a none i ≤ R ∙ (P.real i).top := fun x m => Ideal.mem_span_singleton'.2 ⟨x, by
    rw [Real.top_prod, ← mul_assoc, (projects_span (Real.top_idem _)).mul m.1.1.1.1, (projects_span (Real.top_idem _)).mul m.1.1.1.2]⟩
  refine .trans (homology_congr (z := fun j => Heart.times (1 ⊗ₜ axis S (n i) j)) (X := fun k => (K.on (stage S (n i) H) (n i) (a + k)).val A.formula)
    (Y := fun k => (K.on (stage S (n i) H) (n i) (a + k)).val B.formula) fun k l => have s := s k (by simpa using l); ⟨s.val A, s.val B⟩)
    (Unfolds.homology_push _ (fun _ => (le ..).trans (top _)) (fun _ => (le ..).trans (top _)) (fun j => ?_) fun j k l x m => funext₂ fun _ r => ?_)
  · refine (projects_span (Real.top_idem _)).keeps ((Real.top_prod (P.v.real i) (P.q i) P.disjoint).symm ▸ .mul_left ?_ (commute_lies (Real.lies_top _) P.v.lies_op P.disjoint.symm))
    exact P.v.form_one ▸ ((P.v.hasDeg (d := 0) (by rw [zero_smul]; exact (S.var Qbar).one_mem)).2 j).symm
  change spread ((P.real i).unfolds.Θ x) r * _ = spread ((P.real i).unfolds.Θ _) r
  rw [Real.unfolds_apply, Real.unfolds_apply, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.card_fin] at l
  have := P.L_eq
  rw [spread_right, spread_right, show spread ((P.real i).vector (x p * (P.v.varAt i).x j)) = _ from P.rows_form (le _ _ (m p)).1.2 (axis_mem ..) (by grind) (by grind)]
  simp [rows, mul_assoc]
end Probe
end GaussianVarieties.Descent
