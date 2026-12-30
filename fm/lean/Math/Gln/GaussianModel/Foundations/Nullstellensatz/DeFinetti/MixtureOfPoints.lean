import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.TypeSpace
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.HahnBanachMeasures

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv Filter Topology GaussianFoundations.Flag Set MeasureTheory Lin.Sub

variable {P : Shape} {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {J : Set (Option ℕ)}

inductive IsExpr (J : Set (Option ℕ)) : ∀ {ι : Type} [Finite ι], (∀ M : Model P K, M.N.Sub ι) → Prop
  | const {ι : Type} [Finite ι] (X : K.Sub ι) : IsExpr J fun M => M.i X
  | var {o} (t) : o ∈ J → IsExpr J fun M => M.Y o t
  | inf {ι : Type} [Finite ι] {e e' : ∀ M : Model P K, M.N.Sub ι} : IsExpr J e → IsExpr J e' → IsExpr J fun M => e M ⊓ e' M
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {e : ∀ M : Model P K, M.N.Sub ι} : IsExpr J e → IsExpr J fun M => (e M).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {e : ∀ M : Model P K, M.N.Sub ι} : IsExpr J e → IsExpr J fun M => (e M).comap f
  | copy {ι : Type} [Finite ι] (g) {e : ∀ M : Model P K, M.N.Sub ι} : IsExpr J e → IsExpr J fun M => perm g (e M)

namespace IsExpr
variable {e : ∀ M : Model P K, M.N.Sub ι} {e' : ∀ M : Model P K, M.N.Sub κ}

theorem inter {e : κ → ∀ M : Model P K, M.N.Sub ι} (h : ∀ k, IsExpr J (e k)) : IsExpr J fun M => inter (e · M) := by
  unfold Lin.Sub.inter
  induction (@Finset.univ κ (.ofFinite κ)) using Finset.cons_induction with
  | empty => simpa using const (P := P) (J := J) (⊤ : K.Sub ι)
  | cons a s _ ih => simpa using (h a).inf ih

theorem tens (h : IsExpr J e) (k : IsExpr J e') : IsExpr J fun M => (e M).tens (e' M) := (inter fun _ => h.comap _).inf (inter fun _ => k.comap _)

theorem univ (h : IsExpr J e) : IsExpr univ e := by
  induction h
  exacts [.const _, .var _ trivial, .inf ‹_› ‹_›, .map _ ‹_›, .comap _ ‹_›, .copy _ ‹_›]

theorem continuous (h : IsExpr J e) : Continuous fun M => rk (e M) := by
  obtain ⟨t, k⟩ : ∃ t : Term _ _, ∀ M : Model P K, t.eval ((Family.ofEmb M.i.toEmb).join M.family) = toFin (e M) := by
    induction h with
    | const X => exact ⟨.var (.inl (toFin X)), by simp⟩
    | @var o t _ => exact ⟨.var (.inr (o, t)), fun M => (pow_reindex _ (Finite.equivFin Unit)).symm.trans (by rw [pow_unit]; rfl)⟩
    | inf _ _ a b => exact let ⟨t, a⟩ := a; let ⟨u, b⟩ := b; ⟨t.inf u, by simp [a, b, toFin_inf]⟩
    | map f _ a => exact let ⟨t, a⟩ := a; ⟨t.map (finMat f), by simp [a, toFin_map]⟩
    | comap f _ a => exact let ⟨t, a⟩ := a; ⟨t.comap (finMat f), by simp [a, toFin_comap]⟩
    | copy g _ a => exact let ⟨t, a⟩ := a; ⟨t.copy g, by simp [a]⟩
  exact (continuous_pi_iff.1 Model.inducing.continuous.fst ⟨_, t⟩).congr fun M => (congrArg rk (k M)).trans (rk_toFin _)

theorem exists_on (h : IsExpr J e) : ∃ S : Set Site, S.Countable ∧ ∀ M, On S (e M) := by
  induction h with
  | const X => exact (GaussianFoundations.exists_on X).imp fun _ o => ⟨o.1, fun M => M.i.on o.2⟩
  | var t _ => exact ⟨_, P.countable_sites _, fun M => M.on _ t⟩
  | inf _ _ a b => exact let ⟨_, c, a⟩ := a; let ⟨_, d, b⟩ := b; ⟨_, c.union d, fun M => Class.inf _ (On.inl (a M)) (On.inr (b M))⟩
  | map f _ a => exact a.imp fun _ o => ⟨o.1, fun M => Class.map _ (o.2 M)⟩
  | comap f _ a => exact a.imp fun _ o => ⟨o.1, fun M => Class.comap _ (o.2 M)⟩
  | copy g _ a => exact let ⟨_, c, a⟩ := a; ⟨_, c.image g, fun M => On.image (a M) g⟩

end IsExpr

namespace Model
variable (M : Model P K)

def defect (t : ℝ) : ℝ := (M.y (some 1)).meanOn (P.copy 1 (M.Y (some 1) t)) - rk (M.Y (some 1) t)

def IsModule : Prop := ∀ t, 0 ≤ M.defect t

def IsPoint : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃e : ∀ M : Model P K, M.N.Sub ι⦄ ⦃e' : ∀ M : Model P K, M.N.Sub κ⦄,
  IsExpr univ e → IsExpr {some 1} e' → (∀ M, Indep (e M) (e' M)) → rk ((e M).tens (e' M)) = rk (e M) * rk (e' M)

theorem isClosed_point : IsClosed {M : Model P K | M.IsPoint} := by
  simp only [IsPoint, ofPred_forall]
  iterate 6 refine isClosed_iInter fun _ => ?_
  exact isClosed_iInter fun h => isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (h.tens k.univ).continuous (h.continuous.mul k.continuous)

theorem on_Y (t) : On (P.sites {0}) (M.Y (some 1) t) := P.on_mono (M.on (some 1) t)

theorem defect_nonpos (t) : M.defect t ≤ 0 := by simpa [defect] using M.thin _ (P.on_compl (P.on_copy (M.on_Y t) 1))

theorem rising_defect (t) : Rising fun M : Model P K => M.defect t := by
  simpa [defect, sub_eq_add_neg] using (Rising.pair (P := P) (K := K) (.var (some 1)) (.copy (P.move (swap 0 1)) (.step t))).add (.neg_mean (.step t))

theorem isModule_norm (h : (M.y (some 1)).mean = 1) (k : 1 ≤ pair (M.y (some 1)) (img (P.copy 1) (M.y (some 1)))) : M.norm.IsModule := by
  let y := M.y (some 1)
  have := (integrates_pair y (img (P.copy 1) y)).ae_eq y.integrates_mean
    (fun t => by simpa [y, h] using M.thin _ (P.on_compl (P.on_copy (M.on_one t) 1))) (h.trans_le k)
  exact y.in_of_ae (P := fun X => 0 ≤ y.meanOn (P.copy 1 X) - rk X) (isClosed_le continuous_const (by fun_prop))
    (this.mono fun t e => sub_nonneg.2 (Eq.ge (by simpa [y, h] using e)))

namespace IsModule
variable {M} (h : M.IsModule)
include h

theorem mean : (M.y (some 1)).mean = 1 := by
  have e : M.Y (some 1) 0 = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 (M.modelLawSupportedInIcc _)).1.ge.trans (M.near _ (P.pos _)).1)
  simpa [defect, e, sub_eq_zero] using (M.defect_nonpos 0).antisymm (h 0)

variable [FlatTheory]

theorem submodule {e : ∀ M : Model P K, M.N.Sub ι} (x : IsExpr {some 1} e) : M.thin.submodules h.mean (e M) := by
  have off {T : Set Site} {g : Perm Site} (f : ∀ s ∈ T, g s ∉ P.sites {0}) : Disjoint (P.sites {0}) (g '' T) := by grind
  induction x with
  | @const ι _ X =>
    obtain ⟨T, c, o⟩ := exists_on (M.i X)
    refine ⟨T, c, fun g f => ?_⟩
    replace o := On.compl (On.image o g) (off f)
    refine ⟨o, le_trans (by simp [h.mean]) (((integrates_mean (M.y (some 1))).mul (rk X)).le (integrates_weight ..) fun t => ?_)⟩
    rw [inf_comm, ← tens_unit, rk_reindex, (FlatTheory.free X M.flat).perm g (On.indep_compl (M.on_one t) o).symm]; simp [mul_sub]
  | var t m =>
    subst m
    have c := P.countable_sites {0}
    refine ⟨_, c, fun g f => ⟨On.compl (On.image (M.on_Y t) g) (off f), ?_⟩⟩
    obtain ⟨k, fix, e⟩ := Site.exists_glue₂ c (P.countable_sites {1}) 1 (g * P.move (swap 0 1)) (P.disjoint_sites (by simp))
      (by rw [Perm.coe_mul, image_comp]; simpa using off f)
    have := Shadow.meanOn_perm M.on_one fix (P.copy 1 (M.Y (some 1) t))
    rw [On.congr (P.on_copy (M.on_Y t) 1) e, perm_mul, P.move_move] at this
    simpa [defect, ← this] using h t
  | inf _ _ a b => exact Class.inf _ a b
  | map f _ a => exact Class.map _ a
  | comap f _ a => exact Class.comap _ a
  | copy k _ a => exact let ⟨_, c, a⟩ := a; ⟨_, c.image k, fun g f => by simpa [perm_mul] using a (g * k) fun s m => f _ ⟨s, m, rfl⟩⟩

variable [Complete K]

theorem exists_cut (rich : Rich K) {X : M.N.Sub κ} (x : M.thin.submodules h.mean X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) {A : M.N.Sub ι} (i : Indep A X) :
    ∃ c : M.Cut, rk (A.tens X) = rk (c.ψ true A) * rk X := by
  obtain ⟨U, R, -, r, d, oa, ox⟩ := i.exists_countable
  obtain ⟨T, t, x⟩ := x
  obtain ⟨g, off⟩ := Site.exists_disjoint (r.union t) (P.countable_sites univ)
  have away A : Disjoint (g '' R) (P.sites A) := off.symm.mono (image_mono subset_union_left) (P.sites_mono (subset_univ A))
  obtain ⟨o, l⟩ := x g fun s m k => disjoint_left.1 off (P.sites_mono (subset_univ _) k) ⟨s, .inr m, rfl⟩
  replace ox := On.image ox g
  let S (b : Bool) : Subquot M.N κ := bif b then ⟨⊥, perm g X, bot_lt_iff_ne_bot.2 fun e => hb ((perm g).eq_iff.1 (by simpa))⟩
    else ⟨perm g X, ⊤, lt_top_iff_ne_top.2 fun e => ht ((perm g).eq_iff.1 (by simpa))⟩
  have p b := (nonempty_piece rich M.flat (r.image g) (S b) (by cases b; exacts [ox, Class.bot _]) (by cases b; exacts [Class.top _, ox])).some
  have pos : (0 : ℝ) < Nat.card κ := (rk_bot.symm.trans_lt (rk_strictMono hb.bot_lt)).trans_le (rk_le_card X)
  refine ⟨⟨fun b => ⟨(p b).N, (p b).i, (p b).flat, fun o => (M.y o).map (p b).χ, fun o t => (p b).χ (M.Y o t),
    fun o _ _ l => ⟨(p b).χ.mono (M.near o l).1, (p b).χ.mono (M.near o l).2⟩, fun o t => (p b).on (On.inr (M.on o t)), fun o => (M.modelLawSupportedInIcc o).map _,
    fun r => by simpa using Flag.map_mono (p b).χ (M.rel r), fun Y y => ?_⟩, fun b => (S b).size / Nat.card κ, fun b => (p b).ψ,
    fun b => div_pos (S b).size_pos pos, fun C => ?_, fun b => (p b).ψ_perm, fun b => (p b).const,
    fun b o t => ((p b).off (On.compl (M.on_y o t) (away _))).symm, fun b o t => ((p b).off (On.compl (M.on o t) (away _))).symm⟩, ?_⟩
  · refine ((p b).meanOn_le (P.countable_sites _) (away _) (fun t => On.inr (M.on_one t)) (fun Z z _ _ => ?_) y).trans (one_mul _).le
    rw [one_mul]; exact sub_le_sub (M.thin.le z) (by cases b; exacts [l, by simp [S]])
  · obtain ⟨k, o⟩ := exists_on_compl (r.image g) C
    have e b := (p b).rk_ψ o; simp only [Piece.ψ_perm, Emb.rk_eq] at e
    simp only [Fintype.sum_bool, div_mul_eq_mul_div, e, ← add_div]; simp [S, pos.ne']
  have e := (p true).rk_ψ (On.compl (On.image oa g) ((disjoint_image_iff g.injective).2 d.symm))
  rw [Piece.ψ_perm, Emb.rk_eq, mul_comm] at e
  simpa [S, Subquot.size, ← perm_tens] using e.symm

end IsModule

def cut (M M₁ M₂ : Model P K) (s : ℝ) : Prop := ∃ c : M.Cut, c.Q true = M₁ ∧ c.Q false = M₂ ∧ c.w true = s

variable {M}

theorem Cut.w_false (c : M.Cut) : c.w false = 1 - c.w true := by simp [← c.sum]

theorem isFace_module : IsFace cut {M : Model P K | M.IsModule} := by
  refine ⟨by simpa only [IsModule, ofPred_forall] using isClosed_iInter fun t => isClosed_le continuous_const (rising_defect t).1, ?_⟩
  rintro M _ _ _ ⟨c, rfl, rfl, rfl⟩ h
  refine forall_and.1 fun t => ?_
  have := (h t).trans ((rising_defect t).le c); rw [Fintype.sum_bool] at this
  constructor <;> nlinarith [c.pos true, c.pos false, (c.Q true).defect_nonpos t, (c.Q false).defect_nonpos t]

variable [FlatTheory] [Complete K]

theorem IsModule.exists_point (rich : Rich K) (h : M.IsModule) {f : Model P K → ℝ} (r : Rising f) : ∃ M' : Model P K, (M'.IsModule ∧ M'.IsPoint) ∧ f M ≤ f M' := by
  obtain ⟨Z, l, ⟨M₀, m₀, le⟩, face, min⟩ := isFace_module.exists_minimal (f := f)
    (by rintro _ _ _ _ ⟨c, -, -, rfl⟩; exact ⟨c.pos _, by linarith [c.pos false, c.w_false]⟩)
    ⟨r.1, by rintro _ _ _ _ ⟨c, rfl, rfl, rfl⟩; simpa [c.w_false] using r.le c⟩ h
  have mem {M} (m : M ∈ Z) (c : M.Cut) b : c.Q b ∈ Z := by have := face.mem ⟨c, rfl, rfl, rfl⟩ m; cases b <;> tauto
  have key {ι : Type} [Finite ι] {e : ∀ M : Model P K, M.N.Sub ι} (x : IsExpr univ e) (s : ℝ)
      (k : ∀ M ∈ Z, ∀ (c : M.Cut) b, s * rk (c.ψ b (e M)) ≤ s * rk (e (c.Q b))) {M} (m : M ∈ Z) (c : M.Cut) b :
      s * rk (e (c.Q b)) ≤ s * rk (c.ψ b (e M)) := by
    have q b : s * rk (e (c.Q b)) = s * rk (e M) := min (fun M => s * rk (e M)) ⟨continuous_const.mul x.continuous, by
      rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
      rw [← c.rk_eq, Fintype.sum_bool, ← c.w_false]; nlinarith [k M m c true, k M m c false, c.pos true, c.pos false]⟩ _ (mem m c b) _ m
    refine (mul_left_cancel₀ (c.pos b).ne' ((Finset.sum_eq_sum_iff_of_le fun b _ => mul_le_mul_of_nonneg_left (k M m c b) (c.pos b).le).1 ?_ b (Finset.mem_univ b))).ge
    simp only [q, mul_left_comm _ s, ← Finset.mul_sum, c.rk_eq, ← Finset.sum_mul, c.sum, one_mul]
  have comm {ι : Type} [Finite ι] {e : ∀ M : Model P K, M.N.Sub ι} (x : IsExpr univ e) : ∀ M ∈ Z, ∀ (c : M.Cut) b, c.ψ b (e M) = e (c.Q b) := by
    have up {ι : Type} [Finite ι] {e : ∀ M : Model P K, M.N.Sub ι} (x : IsExpr univ e) (k : ∀ M ∈ Z, ∀ (c : M.Cut) b, c.ψ b (e M) ≤ e (c.Q b)) M m c b :=
      eq_of_le_of_rk_le (k M m c b) (by simpa using key x 1 (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)
    induction x with
    | const X => exact fun _ _ c b => c.const b X
    | var t _ => exact fun _ _ c b => c.Y b _ t
    | inf x x' a a' => exact up (x.inf x') fun M m c b => ((c.ψ b).inf_le _ _).trans (inf_le_inf (a M m c b).le (a' M m c b).le)
    | comap f x a => exact up (x.comap f) fun M m c b => ((c.ψ b).comap_le _ f).trans (Lin.Sub.comap_mono f (a M m c b).le)
    | copy g _ a => exact fun M m c b => by simp [c.map_perm, a M m]
    | map f x a =>
      have k M m c b := (Lin.Sub.map_mono f (a M m c b).ge).trans (Lax.map_le _ _ f)
      exact fun M m c b => (eq_of_le_of_rk_le (k M m c b) (by simpa using key (x.map f) (-1) (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)).symm
  refine ⟨M₀, ⟨l m₀, fun ι κ _ _ e e' x x' i => ?_⟩, le⟩
  by_cases hb : e' M₀ = ⊥; · simp [hb]
  by_cases ht : e' M₀ = ⊤; · simp [ht, mul_comm]
  obtain ⟨c, q⟩ := IsModule.exists_cut (l m₀) rich (IsModule.submodule (l m₀) x') hb ht (i M₀)
  rw [q, comm x _ m₀, min (fun M => rk (e M)) ⟨x.continuous, ?_⟩ _ (mem m₀ c true) _ m₀]
  rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
  simp [← c.rk_eq (e M), comm x M m, c.w_false]

end Model

theorem Law.exists_points [FlatTheory] [Complete K] (rich : Rich K) (ν : Law (Model P K)) (h : ∀ t, (ν.p t).norm.IsModule) :
    ∃ μ : Law (Model P K), (∀ t, (μ.p t).IsModule ∧ (μ.p t).IsPoint) ∧ ∀ f, Rising f → (∀ M, f M.norm = f M) → ν.mean f ≤ μ.mean f := by
  obtain ⟨μ, m, k⟩ := exists_law Model.inducing (Model.isFace_module.closed.inter Model.isClosed_point).isCompact
    (𝒞 := {f : Model P K → ℝ | Rising f ∧ (∀ M, f M.norm = f M) ∧ 0 ≤ ν.mean f})
    (fun f ⟨r, n, l⟩ g ⟨r', n', l'⟩ a b ha hb _ => ⟨(r.mul ha).add (r'.mul hb), by simp [n, n'], by
      simpa [Law.mean, integral_add ((ν.integrable r.1).const_mul a) ((ν.integrable r'.1).const_mul b), integral_const_mul] using
        add_nonneg (mul_nonneg ha l) (mul_nonneg hb l')⟩) ⟨.const 0, fun _ => rfl, by simp [Law.mean]⟩ fun f ⟨r, n, l⟩ => by
      obtain ⟨t, le⟩ := exists_integral_le (ν.integrable r.1)
      exact ⟨r.1, ((h t).exists_point rich r).imp fun M k => ⟨k.1, (l.trans le).trans ((n _).ge.trans k.2)⟩⟩
  refine ⟨μ, m, fun f r n => ?_⟩
  have e (μ : Law (Model P K)) : μ.mean (fun M => f M + -ν.mean f) = μ.mean f - ν.mean f := by
    rw [Law.mean, integral_add (μ.integrable r.1) (integrable_const _)]; simp [Law.mean, sub_eq_add_neg]
  simpa [e] using k _ ⟨r.add (.const (-ν.mean f)), by simp [n], by simp [e]⟩

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
