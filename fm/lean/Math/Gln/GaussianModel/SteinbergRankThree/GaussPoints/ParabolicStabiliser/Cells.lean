import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {Γ : Cell F} {A : F.Sub Unit} {ε r : ℝ} {σ : SitedFieldEmbedding F F} {y : B.Rat} {w : B.Arc}

theorem le_ord_of {h : ℝ≥0∞} {Y} (e : 0 < ε) (l : ∀ θ > 0, .ofReal (ε * θ) ≤ h → excMod θ (w.j Y) (w.x A) + ε ≤ r) : h ≤ w.ord r A Y :=
  ENNReal.le_of_forall_pos_nnreal_lt fun t p d => by
    have q : 0 < t / ε := div_pos p e
    refine le_trans ?_ (Arc.le_ord q)
    grw [← le_sub_left_of_add_le (l _ q (by simpa [mul_div_cancel₀ _ e.ne'] using d.le))]; simp [e.ne']

theorem exists_ofReal_le {h : ℝ≥0∞} (n : h ≠ 0) (C : ℝ) : ∃ θ > 0, .ofReal (C * θ) ≤ h :=
  ((ENNReal.continuous_ofReal.comp (continuous_const_mul C)).tendsto' 0 0 (by simp) |>.eventually_le_const n.bot_lt).exists_gt

theorem centre_le {Y} {θ : ℝ} (p : 0 < θ) : w.centre.type (A, Y) ≤ excMod θ (w.j Y) (w.x A) := by
  simpa [p, mul_nonpos_iff_pos_imp_nonpos, p.le, p.not_ge] using
    (Arc.le_ord p).trans_eq (Arc.ord_eq_zero.2 (le_refl (w.centre.type (A, Y))))

variable (k) in
def Follows (Γ : Cell F) (A : F.Sub Unit) (ε : ℝ) : Prop :=
  ∀ (B : Fibre k) (y : B.Rat) (w : B.Arc), ∀ θ > 0, .ofReal (ε * θ) ≤ Γ.order y w → excMod θ (w.j (y.x A)) (w.x A) ≤ ε

namespace Follows
variable (h : Follows k Γ A ε)
include h

theorem map (c : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, k X → k (σ X)) {τ : SitedFieldEmbedding F F}
    (inv : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, k X → k (τ X) ∧ σ (τ X) = X) : Follows k (Γ.map σ) (σ A) ε := fun B y w θ p l => by
  have : KeepsPackings ((y.x.comp σ.toPoint).toPPoint k) := ⟨fun ι _ _ =>
    let ⟨Φ, p, m, q⟩ := B.packings.out ι
    ⟨τ Φ, p.hom τ.toHom, (inv m).1, show IsPacking (y.x (σ (τ Φ))) by rwa [(inv m).2, y.const m]⟩⟩
  let B' : Fibre k := { κ := B.κ, c := (y.x.comp σ.toPoint).toPPoint k }
  let y' : B'.Rat := ⟨y.x.comp σ.toPoint, fun _ => rfl⟩
  let w' : B'.Arc := @Arc.mk _ _ _ B'
    { κ := w.κ, j := w.j, x := w.x.comp σ.toPoint, const m := (w.const (c m)).trans (congrArg (w.j ·) (y.const (c m)).symm) } w.valued w.trivial
  refine h B' y' w' θ p (l.trans_eq ?_)
  clear l h
  induction Γ with
  | piece => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | inf _ _ a b => exact congrArg₂ min a b
  | smul t _ a => exact congrArg (t • ·) a

theorem gap (n : Γ.order y w ≠ 0) : w.centre.gap y A ≤ ε := let ⟨θ, p, l⟩ := exists_ofReal_le n ε; (centre_le p).trans (h B y w θ p l)

theorem le_ord {Y} (e : 0 < ε) (l : y.type (A, Y) + 2 * ε ≤ r) : Γ.order y w ≤ w.ord r A Y := le_ord_of e fun θ p d => by
  have : excMod θ (w.j Y) (w.j (y.x A)) ≤ y.type (A, Y) := (reducedExcess_le_excess _ _ p).trans (w.j.toPoint.excess_spec_le ..)
  linarith [excMod_triangle (w.j Y) (w.j (y.x A)) (w.x A) p, h B y w θ p d]

end Follows

variable [Complete F]

theorem sum_mult_le {V : Variety F} (M : Multiplicity V) {B : Fibre V.const} {I : Type*} {a : Letters F} {c : I → Letters F} {g : I → B.Arc → ℝ≥0∞} {h}
    (fin : a.Finite V) (o : ∀ i, B.Order (c i) (g i)) (d : Pairwise fun i j => ∀ w, g j w ≠ 0 → g i w = 0) (le : ∀ i, g i ≤ h) (s : Finset I)
    (l : ∑ i ∈ s, c i ≤ a) : ∑ i ∈ s, g i ≤ h ∧ ∑ i ∈ s, M.mult a (g i) ≤ M.mult a (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ => by simp, (M.zero fin).ge⟩
  | cons i s n ih =>
    simp only [Finset.sum_cons] at l ⊢
    obtain ⟨p, q⟩ := ih (le_add_self.trans l)
    have z (w) (e : g i w ≠ 0) : (∑ j ∈ s, g j) w = 0 := by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun j m => d (ne_of_mem_of_not_mem m n) w e
    have sum := Order.sum (s := s) fun i _ => o i
    have := M.add_le_of_disjoint fin sum (o i) (((o i).add sum).mono l) ((add_comm ..).trans_le l) (inf_eq_zero_iff.2 z)
      (fun _ => le_add_self) fun _ => le_self_add
    refine ⟨fun w => ?_, by linarith⟩
    by_cases e : g i w = 0
    · rw [Pi.add_apply, e, zero_add]; exact p w
    · rw [Pi.add_apply, z w e, add_zero]; exact le i w

omit [Complete F] in
theorem isolated_mono {I : Type*} {a b} {s : Finset I} {g g'} (z : B.Isolated a b s g) (l : ∀ i ∈ s, g' i ≤ g i) : B.Isolated a b s g' :=
  let ⟨e, G, o, d, h⟩ := z
  ⟨e, G, o, d, fun i m => ⟨(h i m).1, (l i m).trans (h i m).2.1, fun w n => (h i m).2.2 w (n.bot_lt.trans_le (l i m w)).ne'⟩⟩

variable [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed] {a b : Letters F} {c d : ℝ}

structure Degree (a : Letters F) (d : ℝ) : Prop where
  finite : a.Finite v.variety
  le : v.H ⬝ a.cls v.variety ≤ d

variable {v}

theorem nef_letters (a : Letters F) : Variety.Nef (a.cls v.variety) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa using (Variety.nef_cls (V := v.variety) 1).smul le_rfl
  | add _ _ a b => rw [map_add]; exact a.add b
  | single X t => simpa [Letters.cls, NNReal.smul_def] using (Variety.nef_cls (V := v.variety) X).smul t.2

namespace Degree

theorem of_finite (h : a.Finite v.variety) : ∃ d > 0, Degree v a d := ⟨max _ 1, by positivity, h, le_max_left ..⟩

theorem mono (h : Degree v a c) (l : c ≤ d) : Degree v a d := ⟨h.finite, h.le.trans l⟩

theorem add (h : Degree v a c) (k : Degree v b d) : Degree v (a + b) (c + d) := ⟨h.finite.add k.finite, by simpa using add_le_add h.le k.le⟩

theorem smul (h : Degree v a c) (t : ℝ≥0) : Degree v (t • a) (t * c) :=
  ⟨h.finite.smul t, by rw [map_smul, NNReal.smul_def, dot_smul]; exact mul_le_mul_of_nonneg_left h.le t.2⟩

theorem exists_smul (h : a.Finite v.variety) (p : 0 < c) : ∃ t > (0 : ℝ≥0), Degree v (t • a) c :=
  let ⟨d, q, k⟩ := of_finite h; ⟨⟨c / d, by positivity⟩, div_pos p q, (k.smul _).mono (div_mul_cancel₀ _ q.ne').le⟩

theorem map {τ} (h : Degree v Γ.letters d) (c : Cell.Carries σ v v τ) : Degree v (Γ.map σ).letters (τ.scale * d) := by
  rw [Cell.letters_map]
  refine ⟨c.finite_letters h.finite, le_of_mul_le_mul_left ?_ τ.scale_pos⟩
  have := (c.toMap.hom v.tower v.tower).cl_dot v.H (Γ.letters.cls v.variety)
  rw [Surface.Var.Map.cl_H, Surface.Var.Map.scale_hom, smul_dot] at this
  grw [c.cls_letters h.finite, this, h.le, sq, mul_assoc]

theorem mult_le (h : Degree v a d) (M : Multiplicity v.variety) {B : Fibre v.variety.const} {g} (o : B.Order a g) : M.mult a g ≤ d ^ 2 := by
  have p : 0 ≤ v.H ⬝ a.cls v.variety := by simpa using v.tower.nef_H.dot_le (nef_letters a).nonneg
  grw [M.le_volume h.finite o, ← h.le]; simpa using v.tower.timelike_H.index (a.cls v.variety)

end Degree

theorem exists_follows (top : v.field = ⊤) (s : Finset (F.Sub Unit)) (e : 0 < ε) {U : Set G} (u : U ∈ 𝓝 1) :
    ∃ (ψ : Profile G) (Γ : Cell F), 0 < ψ 1 ∧ tsupport ψ ⊆ U ∧ S.nhd ∈ 𝓝ˢ (tsupport ψ) ∧ Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v ψ ∧
      ∀ A ∈ s, Follows v.variety.const Γ A ε := by
  have near : ∀ᶠ u in 𝓝 (1 : G), ∀ A ∈ s, exc A (v.act u A) ≤ ε / 2 := s.eventually_all.2 fun A _ =>
    ((continuous_excess₃ continuous_const (v.act.continuous (top.ge trivial))).tendsto' 1 0 (by simp [v.act.one_apply (top.ge trivial)])).eventually_le_const (half_pos e)
  obtain ⟨V, mem, closed, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem u (inter_mem near (interior_mem_nhds.2 S.nhd_mem)))
  obtain ⟨ψ, one, inside, -⟩ := exists_profile_nhds mem
  have pos := one_pos.trans_eq one.self_of_nhds.symm
  replace sub : tsupport ψ ⊆ _ := (closure_minimal inside closed).trans sub
  simp only [Set.subset_inter_iff, subset_interior_iff_mem_nhdsSet] at sub
  obtain ⟨Γ, valid, van, C, c, loc⟩ := Cell.exists_local v top sub.2.2 s.finite_toSet.isCompact (half_pos e)
  obtain ⟨t, val⟩ : ∃ t : ℝ≥0, t = ε / C := ⟨⟨_, (div_pos e c).le⟩, rfl⟩
  have t₀ : (0 : ℝ) < t := val ▸ div_pos e c
  have same := Divisor.tsupport_smul_subset (t : ℝ) ψ
  refine ⟨(t : ℝ) • ψ, .smul t Γ, by simpa [t₀.le] using mul_pos t₀ pos, same.trans sub.1, nhdsSet_mono same sub.2.2, valid, van.smul t,
    fun A m B y w θ p l => ?_⟩
  obtain ⟨u, mem, h⟩ := loc y w θ p <| (ENNReal.mul_le_mul_iff_right (a := t) (mod_cast t₀.ne') ENNReal.coe_ne_top).1 <| by
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t₀.le, ENNReal.ofReal_coe_nnreal, ← mul_assoc, val, div_mul_cancel₀ _ c.ne']
  have k := (reducedExcess_le_excess _ _ p).trans (((w.j.toPoint.comp y.x).excess_spec_le ..).trans (sub.2.1 mem A m))
  exact (excMod_triangle (w.j (y.x A)) _ _ p).trans ((add_le_add k (h A m)).trans_eq (add_halves ε))

theorem not_triangular (M : Multiplicity v.variety) {B : Fibre v.variety.const} {I : Type*} {m : ℝ} (fin : a.Finite v.variety) (pos : 0 < m)
    (u : ℕ → B.Arc → ℝ≥0∞) (h : ∀ i, ∃ (c b : _) (s : Finset I) (g : _), Degree v c (d / 2 ^ i) ∧ b.Finite v.variety ∧ B.Order c (u i) ∧
      B.Isolated (a + c) b s g ∧ (∀ y ∈ s, B.Order c (g y) ∧ g y ≤ u i ∧ ∀ j < i, ∀ w, g y w ≠ 0 → u j w = 0) ∧
        ∀ a, a.Finite v.variety → c ≤ a → m ≤ ∑ y ∈ s, M.mult a (g y)) : False := by
  have key (i : ℕ) : ∃ c, Degree v c ((2 * |d| + 1) * (2 - 2 / 2 ^ i)) ∧ B.Order c (∑ j ∈ .range i, u j) ∧
      ∀ b, b.Finite v.variety → c + a ≤ b → i * m ≤ M.mult b (∑ j ∈ .range i, u j) := by
    induction i with
    | zero => exact ⟨0, ⟨.zero, by simp⟩, .zero, fun b f _ => le_of_eq_of_le (by simp) (M.zero f).ge⟩
    | succ i ih =>
      obtain ⟨c₀, d₀, o₀, ih⟩ := ih
      obtain ⟨c, b, s, g, deg, fb, o, iso, each, mass⟩ := h i
      obtain ⟨t, t₀, small⟩ := Degree.exists_smul fb (c := 1 / 2 ^ i) (by positivity)
      rw [Finset.sum_range_succ]
      replace deg := deg.mono (d := |d| / 2 ^ i) (by gcongr; exact le_abs_self d)
      refine ⟨_, ((d₀.add deg).add (deg.add small)).mono (le_of_eq (by ring)), (o₀.add o).mono le_self_add, fun e f l => ?_⟩
      have l' : c₀ + c ≤ e := le_self_add.trans (le_self_add.trans l)
      have layer := M.sum_layer_le f iso (fun y m => (each y m).1) t₀ o₀ ((o₀.add o).mono l') (fun _ => le_self_add) (le_of_eq_of_le (by abel) l)
      have := (mass e f (le_add_self.trans l')).trans <| le_trans (Finset.sum_le_sum fun y m => ?_) layer
      · push_cast; linarith [ih e f (le_trans (add_le_add (le_self_add.trans le_self_add) le_rfl) l)]
      obtain ⟨p, q, z⟩ := each y m
      have := M.add_le_of_disjoint f o₀ p ((o₀.add p).mono l') l'
        (inf_eq_zero_iff.2 fun w n => (Finset.sum_apply w _ u).trans (Finset.sum_eq_zero fun j l => z j (Finset.mem_range.1 l) w n))
        (fun _ => le_self_add) fun _ => le_add_self
      rw [inf_eq_right.2 (add_le_add le_rfl q)]; linarith
  obtain ⟨e, -, deg⟩ := Degree.of_finite fin
  obtain ⟨i, big⟩ := exists_nat_gt (((2 * |d| + 1) * 2 + e) ^ 2 / m)
  obtain ⟨c, k, o, l⟩ := key i
  have k := (k.mono (d := (2 * |d| + 1) * 2) (by gcongr; exact sub_le_self _ (by positivity))).add deg
  exact big.not_ge ((le_div_iff₀ pos).2 ((l _ k.finite le_rfl).trans (k.mult_le M (o.mono le_self_add))))

end SteinbergRankThree.Gauss.Parabolic
