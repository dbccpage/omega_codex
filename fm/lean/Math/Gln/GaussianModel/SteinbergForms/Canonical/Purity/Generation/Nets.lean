import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.IdealTransfer

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Filling.Divisor (std deg)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (image_le_iff image_mono image_comp)
open Finset (univ mem_univ le_sup_of_le)
variable [SteinbergRankThree.Datum] {n m N : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {ι α : Type} [Finite ι] [Fintype α]
  {S U U' V W : Set Site} {a b d e δ ε η θ ν t u k w : ℝ} {f P Q ξ κ : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {φ q : Bop K}
set_option linter.unusedSectionVars false

theorem gens_le_dep (p : 0 ≤ θ) {M : K.Mod ι} (i : M ≤ ball 0) (Z) : θ * gens (ball θ) (M ⊔ sub Z) + dep θ M (sub Z) ≤ θ * exc ⊤ Z := by
  rw [← dep_ball p, dep_split i i, dep_eq le_rfl]; gcongr; simpa [sup_comm] using le_len_sup_twist (ball 0) (M ⊔ sub Z) p

theorem dep_twist (p : 0 ≤ d) {M : K.Mod ι} (i : M ≤ ball 0) (Z) : dep θ (twist d M) (sub Z) = dep (θ - d) M (sub Z) := by
  rw [dep_eq i, dep_eq (by grw [(twist d).mono i]; simpa using ball_le_ball p), ← len_twist d M (ball (θ - d) ⊔ sub Z)]; simp

theorem dep_step (p : 0 ≤ θ) (M) {L : K.Mod ι} (i : L ≤ ball 0) (Z) : dep θ M Z ≤ dep θ M (L ⊔ Z) + dep θ L Z :=
  (dep_triangle p M (L ⊔ Z) Z).trans (add_le_add le_rfl (dep_le_of_le (by order) i))

theorem dep_sup_le (p : 0 ≤ θ) {M : α → K.Mod ι} (i : ∀ a, M a ≤ ball 0) (Z) (t : Finset α) : dep θ (t.sup M) Z ≤ ∑ a ∈ t, dep θ (M a) Z := by
  induction t using Finset.cons_induction with
  | empty => simp [dep_of_le]
  | cons a t _ ih =>
    grw [Finset.sup_cons, Finset.sum_cons, dep_split le_sup_left (i a), ← ih, add_comm]; gcongr _ + ?_
    exact (dep_le_of_le (M' := t.sup M) (by order) (Finset.sup_le fun a _ => i a)).trans (dep_mono le_rfl le_sup_right)

theorem range_sum_le {μ : Type} [Finite μ] (f : α → K.Map ι μ) : (∑ a, f a).range ≤ univ.sup fun a => (f a).range :=
  image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.sum_apply x _ f ▸ sum_mem fun a m => Finset.le_sup (f := fun a => (f a).range) m (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))

theorem Form.range_mul (h : Form Y s w f) (k : Form Y s a P) (u t) (l : w + a ≤ t - u := by linarith) : (op Y s u t (f * P)).range = (op Y s (t - w) t f).image (op Y s u (t - w) P).range := by
  rw [h.op_mul k u (t - w) t]; exact image_comp ..

theorem Form.excess_range_mul_le (h : Form Y s w f) (z : Fam Y V B) (o : Off V f) (x : Form Y s (t - b) P) (y : Form Y s (t - u) Q) :
    exc (op Y s b (t + w) (f * P)).range ((op Y s u (t + w) (f * Q)).range ⊔ sec Y s (t + w) B) ≤ exc (op Y s b t P).range ((op Y s u t Q).range ⊔ sec Y s t B) := by
  rw [h.op_mul x b t (t + w) (by simp) le_rfl, h.op_mul y u t (t + w) (by simp) le_rfl, Lin.Map.range, image_comp]
  exact excess_image_le₂ _ _ (by grw [Lin.Map.image_sup, ← image_comp, h.image_sec z o t (t + w)])

end SteinbergForms.Canonical.Folding.Generate
namespace SteinbergForms.Canonical.Folding.Net
open GaussianFoundations Filling PairedFactors Generate
variable [SteinbergRankThree.Datum] {n m N : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {U : Set Site} {k ε η : ℝ}
  (A : Net X s U m N k ε η) (d : Disjoint Y.sites U) (a : Fin (m + 1))

def sites := (A.slides a).choose

theorem subset : A.sites a ⊆ U := (A.slides a).choose_spec.1

theorem on_F (y) : (A.F a y).On (A.sites a) := ((A.slides a).choose_spec.2.1 y).1

theorem on_G (y) : (A.G a y).On (U \ A.sites a) := ((A.slides a).choose_spec.2.1 y).2

theorem on_P (y) : (A.P y).On U := A.mul 0 ▸ ((A.on_G 0 y).mono Set.sdiff_subset).mul ((A.on_F 0 y).mono (A.subset 0))

include d

theorem form_F : Form Y s k (A.F a) := ⟨(A.integral a).1, fun y => (A.on_F a y).mono ((A.subset a).trans d.subset_compl_left)⟩

theorem form_G : Form Y s (N * k - k) (A.G a) := ⟨(A.integral a).2, fun y => (A.on_G a y).mono (Set.sdiff_subset.trans d.subset_compl_left)⟩

theorem form_P : Form Y s (N * k) A.P := A.mul 0 ▸ ((A.form_G d 0).mul (A.form_F d 0)).mono

end Net
namespace Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Filling.Divisor (std deg)
open Lin.Map (image_le_iff image_mono image_comp)
open Finset (univ mem_univ le_sup_of_le)
variable [SteinbergRankThree.Datum] {n m N : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales}
  {S U U' V W : Set Site} {a b d e δ ε η θ ν t u k w : ℝ} {f P Q ξ κ : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {φ q : Bop K}

variable (Y s) in
structure Metric (V : Set Site) (b u : ℝ) where
  B : Y.Pt → K.Sub Unit
  φ : Bop K
  ξ : Y.Pt → Bop K
  (ν t : ℝ)
  countable : V.Countable
  disjoint : Disjoint Y.sites V
  fam : Fam Y V B
  pos : 0 < ν
  corank (y) : exc ⊤ (B y) ≤ ν
  integral : φ.lattice ≤ ball 0
  on : φ.On V
  le : b ≤ t
  form : Form Y s (t - u) ξ
  rank : rk (op Y s u t ξ).range ≤ ν * size Y s u

namespace Metric
variable (M : Metric Y s V b u)

noncomputable def ker (y : Y.Pt) := (Bop.val M.φ).preimage (M.B y)

theorem form_φ : Form Y s 0 fun _ => M.φ := .const M.integral (M.on.mono M.disjoint.subset_compl_left)

theorem fam_ker : Fam Y V M.ker := M.form_φ.preimage M.fam fun _ => M.on

theorem exc_top_ker_le (y) : exc ⊤ (M.ker y) ≤ M.ν := (FilledFibreForms.excess_preimage₄ ..).trans_le ((excess_mono₃ le_top le_rfl).trans (M.corank y))

def Serves (A : Net X s U m N k ε η) (θ e δ : ℝ) : Prop := ∃ z : Fin (m + 1) → Bop K, (∀ a, (z a).lattice ≤ ball 0 ∧ (z a).On (A.sites a ∪ V) ∧
  exc (op Y s b (M.t + k) fun _ => M.φ * z a).range ((op Y s u (M.t + k) (A.F a * M.ξ)).range ⊔ sec Y s (M.t + k) M.B) ≤ M.ν * e) ∧
    (1 - δ) * (M.ν * θ) ≤ Y.gauss.mean fun y => dep θ (univ.sup fun a => (z a).lattice) (sub (M.ker y))

structure Basis (W : Set Site) (P κ : Y.Pt → Bop K) (w t θ e δ : ℝ) : Prop where
  form : Form Y s w κ
  on (y) : (κ y).On W
  subset : V ⊆ W
  few : exc (op Y s b t ((fun _ => M.φ) * κ)).range ((op Y s u t (P * M.ξ)).range ⊔ sec Y s t M.B) ≤ M.ν * e
  long : (1 - δ) * (M.ν * θ) ≤ Y.gauss.mean fun y => dep θ (κ y).lattice (sub (M.ker y))

variable {M} {A : Net X s U m N k ε η}

theorem Serves.exists_basis (h : M.Serves A θ e δ) (cU : U.Countable) (cS : S.Countable) (d : Disjoint (Y.sites ∪ S) (U ∪ V)) (dV : Disjoint U V) (pk : 0 ≤ k) (p : 0 < η * k)
    (l : η * k ≤ θ) (pδ : 0 < δ) : ∃ (W κ : _) (q : Bop K), W.Countable ∧ Disjoint (Y.sites ∪ S) W ∧ Form Y s (N * k - k) κ ∧ (q.lattice ≤ ball 0 ∧ q.On W ∧ q.rank ≤ M.ν) ∧
      M.Basis W A.P (κ * fun _ => q) (N * k - k) (M.t + k + (N * k - k)) θ ((m + 1) * e) (2 * δ + (m + 1) * η) := by
  obtain ⟨z, hz, long⟩ := h
  have dU : Disjoint Y.sites U := d.mono le_sup_left le_sup_left
  have oz (a) : (z a).On (U ∪ V) := (hz a).2.1.mono (by gcongr; exact A.subset a)
  have fz (a) : Form Y s 0 fun _ => z a := .const (hz a).1 ((oz a).mono (d.mono_left le_sup_left).subset_compl_left)
  have form (a) : Form Y s (N * k - k) (A.G a * fun _ => z a) := ((A.form_G dU a).mul (fz a)).mono
  have on (a y) : (A.G a y * z a).On (U ∪ V) := ((A.on_G a y).mono (Set.sdiff_subset.trans le_sup_left)).mul (oz a)
  obtain ⟨x, q, hx, iq, oq, rank, gen⟩ := exists_source form M.fam_ker.inr on (cU.union M.countable) (Y.countable.union cS) d M.exc_top_ker_le (mul_pos pδ M.pos)
  choose T far cT oT using fun j : Option _ => On.exists_countable (show (j.elim q x).On _ from j.rec oq (hx · |>.2))
  have fx (a) : Form Y s 0 fun _ => x a := .const (hx a).1 ((hx a).2.mono (by simp))
  have fq : Form Y s 0 fun _ => q := .const iq (oq.mono (by simp))
  have sum : Form Y s (N * k - k) (∑ a, (A.G a * fun _ => z a) * fun _ => x a) := .sum fun a => ((form a).mul (fx a)).mono
  have big (j) : T j ⊆ U ∪ V ∪ ⋃ j, T j := (Set.subset_iUnion T j).trans le_sup_right
  have total := (sum.mul fq).mono (v := N * k - k)
  refine ⟨_, _, q, (cU.union M.countable).union (Set.countable_iUnion cT), d.union_right (Set.disjoint_iUnion_right.2 fun j => Set.subset_compl_iff_disjoint_left.1 (far j)), sum,
    ⟨iq, On.mono (oT none) (big _), rank⟩, total, fun y => .mul ?_ (On.mono (oT none) (big _)), le_sup_of_le_left le_sup_right, ?_, ?_⟩
  · rw [Finset.sum_apply]; exact .sum fun a _ => ((on a y).mono le_sup_left).mul (On.mono (oT (some a)) (big _))
  · have := M.le
    have φz (a) := (M.form_φ.mul (fz a)).mono (v := M.t + k - b)
    have eq : (fun _ => M.φ) * ((∑ a, (A.G a * fun _ => z a) * fun _ => x a) * fun _ => q) = ∑ a, A.G a * ((fun _ => M.φ) * fun _ => z a) * ((fun _ => x a) * fun _ => q) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun a _ => (Off.commute (fun _ => M.on.mono (dV.mono_left Set.sdiff_subset).subset_compl_left) (A.on_G a)).left_comm _
    grw [eq, op, Frames.Acts.act_sum fun a _ => (((A.form_G dU a).mul (φz a)).mul ((fx a).mul fq)).acts b _, range_sum_le]
    refine (excess_sup_le_card_mul (e := M.ν * e) (fun a => ?_) _).trans_eq (by simp; ring)
    refine le_trans (excess_mono₃ ?_ le_rfl) (((A.form_G dU a).excess_range_mul_le M.fam (fun y => (A.on_G a y).mono (Set.sdiff_subset.trans dV.subset_compl_right)) (φz a)
      (((A.form_F dU a).mul M.form).mono (v := M.t + k - u))).trans (hz a).2.2) |>.trans_eq' (by rw [← mul_assoc (A.G a) (A.F a), A.mul])
    rw [← op, ((A.form_G dU a).mul (φz a)).op_mul ((fx a).mul fq) b b _]; exact (image_comp ..).trans_le (image_mono _ le_top)
  have θ₀ := p.le.trans l
  have unit (a) := (A.form_G dU a).dep_mul (M := fun _ => (z a).lattice) p l (A.unit.trans (Y.gauss.mean.mono_ae ((A.form_F dU a).ae.mono fun y i => by
    simpa [dep, lenIn, ← A.mul a] using dep_mono (θ := η * k) (N := ⊥) (M' := (A.G a y).lattice) ((lattice_mul ..).trans_le (act_mono _ i)) le_rfl))) (.of_forall fun _ => (hz a).1)
    (fun y => ⟨A.on_G a y, Lies.act (by simp) ((hz a).2.1.mono (by have := dV; sites)), On.compl (M.fam_ker.on y) (dV.mono_left Set.sdiff_subset)⟩) M.exc_top_ker_le
  have errors := Finset.sum_le_sum (s := univ) fun a _ => unit a
  have main := Y.gauss.mean.mono_ae (f := fun y => dep θ (univ.sup fun a => (z a).lattice) (sub (M.ker y))) (g := fun y =>
    ∑ a, dep θ (z a).lattice ((Bop.val (A.G a y)).act (z a).lattice ⊔ sub (M.ker y)) + θ * gens (univ.sup fun a => (A.G a y * z a).lattice)
      (((∑ a, A.G a y * z a * x a) * q).lattice ⊔ sub (M.ker y)) + dep θ ((∑ a, A.G a y * z a * x a) * q).lattice (sub (M.ker y))) <| by
    filter_upwards [eventually_all.2 (form · |>.ae), total.ae] with y i j
    simp only [Pi.mul_apply, Finset.sum_apply] at i j
    have k : (univ.sup fun a => (A.G a y * z a).lattice) ≤ ball 0 := Finset.sup_le fun a _ => i a
    grw [dep_step θ₀ _ k, dep_step θ₀ (univ.sup fun a => (A.G a y * z a).lattice) j, dep_le_gens θ₀ k, dep_sup_le θ₀ (hz · |>.1), add_assoc]
    gcongr with a; exact le_sup_of_le (mem_univ a) (lattice_mul ..).ge
  rw [Weight.map_add, Weight.map_add, Weight.map_sum, Weight.const_mul] at main
  simp only [Pi.mul_apply, Finset.sum_apply] at gen ⊢
  grw [errors, gen, ← long] at main
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at main; push_cast at main; linarith

theorem Basis.mul (h : M.Basis W P κ w t θ e δ) (A : Net X s U m N k ε η) (dU : Disjoint Y.sites U) (d : Disjoint U W) (p : 0 < η * k) (l : η * k ≤ θ) (le : w ≤ t - b)
    (form : Form Y s (t - u) (P * M.ξ)) : M.Basis (U ∪ W) (A.P * P) (A.P * κ) (N * k + w) (t + N * k) θ e (δ + η) where
  form := (A.form_P dU).mul h.form
  on y := ((A.on_P y).mono le_sup_left).mul ((h.on y).mono le_sup_right)
  subset := le_sup_of_le_right h.subset
  few := by
    have o : Off V A.P := fun y => (A.on_P y).mono (d.mono_right h.subset).subset_compl_right
    rw [← (o.commute fun _ => M.on).left_comm, mul_assoc]
    exact ((A.form_P dU).excess_range_mul_le M.fam o (M.form_φ.mul h.form).mono form).trans h.few
  long := by
    have unit := (A.form_P dU).dep_mul p l A.unit h.form.ae (fun y => ⟨A.on_P y, Lies.act (by simp) (On.compl (h.on y) d), On.compl (M.fam_ker.on y) (d.mono_right h.subset)⟩) M.exc_top_ker_le
    have := Y.gauss.mean.mono_ae (((A.form_P dU).mul h.form).ae.mono fun y i => dep_step (p.le.trans l) (κ y).lattice i (sub (M.ker y)))
    rw [Weight.map_add] at this; simp only [Pi.mul_apply, lattice_mul] at this ⊢; linarith [h.long]

theorem Basis.nearly {κ'} (h : M.Basis W P κ w t θ e δ) (h' : M.Basis U P κ' w t θ e δ) (p : 0 < θ) (form : Form Y s (t - M.t) P) (le : w ≤ a - b) (top : a ≤ t) :
    Nearly θ (M.ν * (2 * e + size Y s u - (1 - δ) * size Y s b)) (im Y s b a κ) (im Y s b a κ' ⊔ sub (sec Y s a M.ker)) := by
  refine nearly_of_dep p (sup_le (h.form.im_ball b a) (h'.form.im_ball b a)) (le_trans ?_ (h'.form.dep_le M.fam_ker p b a))
  have rank : exc ((op Y s u t (P * M.ξ)).range ⊔ sec Y s t M.B) (sec Y s t M.B) ≤ M.ν * size Y s u := by
    grw [excess_sup_self₆, excess_le_rk₂, form.op_mul M.form u M.t t le_rfl le_rfl, Lin.Map.range, image_comp, Lin.Map.rk_image_le]; exact M.rank
  have few : exc (span (im Y s b a κ ⊔ im Y s b a κ')) (sec Y s a M.ker) ≤ M.ν * e + M.ν * e + M.ν * size Y s u := by
    have l : span (im Y s b a κ ⊔ im Y s b a κ') ≤ Y.frame _ := span_le_iff.2 ((sup_le (h.form.im_le b a) (h'.form.im_le b a)).trans (lat_le_sub _))
    rw [sec, funext (ker.eq_1 M), M.fam.reads.sections_preimage (M.form_φ.acts a t), inf_comm, Cover.Rational.excess_inf_right_of_le₃ l, FilledFibreForms.excess_preimage₄]
    refine (excess_triangle₄ ..).trans (add_le_add (le_trans ?_ (add_le_add h.few h'.few)) rank)
    rw [M.form_φ.op_mul h.form b a t, M.form_φ.op_mul h'.form b a t]
    simpa [Lin.Map.range, image_comp, Lin.Map.image_sup] using excess_sup_le₂ ..
  have := rk_nonneg (Y.frame (level s n b))
  grw [few, ← h'.long]; apply le_of_eq; ring

theorem Serves.exists_nearly {M : Metric Y s V (n * N * k) u} {C : Fin N → Net X s U' m N k ε η} (h : M.Serves A θ e δ) (all : ∀ j, M.Serves (C j) θ e δ)
    (spans : Nearly θ d (R Y s ((n + 1) * N * k)) (univ.sup fun j => im Y s (n * N * k) ((n + 1) * N * k) (C j).P)) (c : (S ∪ U ∪ U').Countable)
    (far : Disjoint (Y.sites ∪ S) (U ∪ U' ∪ V)) (dV : Disjoint (U ∪ U') V) (dU : Disjoint U U') (pk : 0 ≤ k) (p : 0 < η * k) (l : η * k ≤ θ) (pδ : 0 < δ) :
    ∃ W κ, W.Countable ∧ V ⊆ W ∧ Disjoint (Y.sites ∪ S) W ∧ (∀ y, (κ y).On W ∧ (A.P y).On W) ∧ Form Y s (N * k - k) κ ∧
      (1 - (2 * δ + (m + 1) * η)) * (M.ν * θ) ≤ (Y.gauss.mean fun y => dep θ (κ y).lattice (sub (M.ker y))) ∧ letI a := (n + 1) * N * k
        Nearly ((N + 1) * θ) (M.ν * (d + N * (2 * ((m + 1) * e) + size Y s u - (1 - (2 * δ + (m + 1) * η + η)) * size Y s (n * N * k))))
          (im Y s a (a + (N * k - k)) κ) (im Y s (a - k) (a + (N * k - k)) A.P ⊔ sub (sec Y s _ M.ker)) := by
  simp only [Set.countable_union] at c
  have d₁ : Disjoint Y.sites U := by sites
  have d₂ : Disjoint Y.sites U' := by sites
  obtain ⟨W, κ, q, cW, dW, form, ⟨iq, oq, rank⟩, basis⟩ := h.exists_basis c.1.2 (c.1.1.union c.2) (by sites) (by sites) pk p l pδ
  refine ⟨U ∪ W, _, c.1.2.union cW, le_sup_of_le_right basis.subset, by sites, fun y => ⟨(basis.on y).mono le_sup_right, (A.on_P y).mono le_sup_left⟩, basis.form, basis.long, ?_⟩
  have := M.le
  have each (j) : Nearly θ (M.ν * (2 * ((m + 1) * e) + size Y s u - (1 - (2 * δ + (m + 1) * η + η)) * size Y s (n * N * k)))
      (im Y s (n * N * k) ((n + 1) * N * k + (N * k - k)) ((C j).P * (κ * fun _ => q))) (im Y s ((n + 1) * N * k - k) _ A.P ⊔ sub (sec Y s _ M.ker)) := by
    obtain ⟨W', κ', q', -, dW', -, -, other⟩ := (all j).exists_basis c.2 c.1.2 (by sites) (by sites) pk p l pδ
    have x := basis.mul (C j) d₂ (by sites) p l (by linarith) ((A.form_P d₁).mul M.form).mono
    have y := other.mul A d₁ (by sites) p l (by linarith) (((C j).form_P d₂).mul M.form).mono
    rw [(Off.commute (fun y => (A.on_P y).mono dU.subset_compl_right) (C j).on_P).eq] at y
    refine (x.nearly y (p.trans_le l) (((C j).form_P d₂).mul (A.form_P d₁)).mono (by linarith) (by linarith)).trans_le (sup_le_sup_right ?_ _)
    grw [im, (A.form_P d₁).op_mul other.form _ ((n + 1) * N * k - k) _, act_comp, ← im, other.form.im_ball _ _]
  have fq : Form Y s 0 fun _ => q := .const iq (oq.mono (by sites))
  have out : Y.sites ∪ U' ⊆ Wᶜ := by sites
  have start := nearly_act (nearly_const spans iq oq (by sites) (lies_lat.2 (On.mono (Y.on_frame _) (le_sup_left.trans out)))
    (Class.finsetSup _ fun j _ => Lies.act (by simp) (On.mono ((((C j).form_P d₂).acts _ _).on (C j).on_P) out)) (sup_le le_rfl (Finset.sup_le fun j _ => ((C j).form_P d₂).im_le _ _)))
    (op Y s _ ((n + 1) * N * k + (N * k - k)) κ)
  rw [← act_comp, ← act_comp, ← form.op_mul fq _ _ _, basis.form.act_R _ _] at start
  refine (((start.trans_le ?_).trans (nearly_sup each univ)).trans_le (Finset.sup_le fun _ _ => le_rfl)).mono (by simp; linarith) (by have := spans.nonneg; grw [rank]; simp; linarith)
  refine act_le_iff.2 (Finset.sup_le fun j m => act_le_iff.1 (le_sup_of_le m ?_))
  rw [← act_comp, ← basis.form.op_mul ((C j).form_P d₂) _ _ _, (Off.commute (fun y => ((C j).on_P y).mono (le_sup_right.trans out)) basis.on).eq]

end Metric
end SteinbergForms.Canonical.Folding.Generate
