import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Secant
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.RiemannRoch

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {c l i : ℕ} {J S s t : Finset ℕ} {w : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {u v B : ℝ}

theorem Sym.add (h : Sym ψ) (k : Sym ψ') : Sym (ψ + ψ') := ⟨fun i j => add_nonneg (h.1 i j) (k.1 i j), by simp [h.2, k.2]⟩

def mergeDivisors (l c : ℕ) (z : Z) (ψ : ℕ → ℕ → Test Z) (i j : ℕ) : Test Z :=
  ψ i j + ((if j = c then sh z (ψ i l) else 0) + star (if i = c then sh z (ψ j l) else 0))

theorem sym_add_star (h : ∀ i j, 0 ≤ ψ i j) : Sym fun i j => ψ i j + star (ψ j i) :=
  ⟨fun _ _ => add_nonneg (h _ _) (Test.star_nonneg (h _ _)), by simp [add_comm]⟩

theorem Sym.symmetric_mergeDivisors (h : Sym ψ) (l c z) : Sym (mergeDivisors l c z ψ) :=
  h.add (sym_add_star (ψ := fun i j => if j = c then sh z (ψ i l) else 0) fun _ _ => by split; exacts [shift_nonneg (h.1 _ _) z, le_rfl])

namespace Leaves
variable (P : Leaves L T)

theorem m_nonneg : 0 ≤ P.m := (μ_nonneg P.nonneg).trans P.fits.le.1
theorem m'_nonneg : 0 ≤ P.m' := (ν_nonneg P.nonneg).trans P.fits.le.2

def couple (S t : Finset ℕ) (i j : ℕ) : Test Z := (if i ∈ S ∧ j ∈ t then P.f else 0) + star (if j ∈ S ∧ i ∈ t then P.f else 0)

theorem sym_couple (S t) : Sym (P.couple S t) :=
  sym_add_star (ψ := fun i j => if i ∈ S ∧ j ∈ t then P.f else 0) fun _ _ => by split; exacts [P.nonneg, le_rfl]

@[simp] theorem couple_empty (t) : P.couple ∅ t = 0 := by funext i j; simp [couple]
@[simp] theorem couple_empty' (S) : P.couple S ∅ = 0 := by funext i j; simp [couple]

theorem couple_insert (h : l ∉ S) (t) : P.couple (insert l S) t = P.couple {l} t + P.couple S t := by
  funext i j; simp only [couple, Pi.add_apply]; rw [add_add_add_comm, ← star_add]
  congr 2 <;> grind

theorem couple_insert' (h : c ∉ t) (S) : P.couple S (insert c t) = P.couple S t + P.couple S {c} := by
  funext i j; simp only [couple, Pi.add_apply]; rw [add_add_add_comm, ← star_add]
  congr 2 <;> grind

def corank (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := ∑ S ∈ J.powerset, (-1) ^ S.card * T.χ s w (ψ + P.couple S P.C)

def χJ (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ :=
  ∑ S ∈ J.powerset, ((if S = ∅ then 1 else 0) - (-1) ^ S.card) * T.χ s w (ψ + P.couple S P.C)

def WeightedIntersectionRank (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := (∏ i ∈ s, w i) * rk (P.N none w J ⊓ P.D s w ψ)

theorem χJ_eq (J s w ψ) : P.χJ J s w ψ = T.χ s w ψ - P.corank J s w ψ := by simp [χJ, corank, sub_mul]

theorem χJ_insert (h : l ∉ J) (s w ψ) :
    P.χJ (insert l J) s w ψ = P.χJ J s w ψ + T.χ s w (ψ + P.couple {l} P.C) - P.χJ J s w (ψ + P.couple {l} P.C) := by
  suffices P.corank (insert l J) s w ψ = P.corank J s w ψ + -P.corank J s w (ψ + P.couple {l} P.C) by simp only [χJ_eq]; linarith
  simp only [corank, sum_powerset_insert h, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun S hS => ?_)
  have : l ∉ S := by grind
  simp [this, P.couple_insert this, add_assoc, pow_succ]

structure Widths (u : ℝ) (w : ℕ → ℝ) : Prop where
  centre {c : ℕ} : c ∈ P.C → u ≤ w c
  leaf {l : ℕ} : l ∉ P.C → w l = P.width

structure Cls (J : Finset ℕ) (B : ℝ) (ψ : ℕ → ℕ → Test Z) : Prop where
  sym : Sym ψ
  free {i j : ℕ} : i ∉ P.C → (j ∈ P.C → i ∈ J) → ψ i j = 0
  leaf {l c : ℕ} : l ∉ P.C → c ∈ P.C → T.Fits (ψ l c) P.m P.m'
  centre {i j : ℕ} : i ∈ P.C → j ∈ P.C → T.Fits (ψ i j) B B

variable {P}

theorem Widths.pos (h : P.Widths u w) (p : 0 < u) (i) : 0 < w i := by
  by_cases e : i ∈ P.C
  exacts [p.trans_le (h.centre e), h.leaf e ▸ (mul_nonneg (Nat.cast_nonneg _) P.m_nonneg).trans_lt P.small]

theorem Widths.update {u'} (h : P.Widths u' w) (k : u ≤ u') (hc : c ∈ P.C) (l : u ≤ v) : P.Widths u (update w c v) :=
  ⟨fun i => by have := h.centre i; grind, fun i => by have := h.leaf i; grind⟩

theorem Cls.mono {J'} (h : P.Cls J B ψ) (l : J' ⊆ J) : P.Cls J' B ψ := ⟨h.1, fun a b => h.2 a fun c => l (b c), h.3, h.4⟩

theorem Cls.couple (h : P.Cls (S ∪ J) B ψ) (d : ∀ l ∈ S, l ∉ P.C ∧ l ∉ J) (ht : t ⊆ P.C) : P.Cls J B (ψ + P.couple S t) where
  sym := h.sym.add (P.sym_couple ..)
  free {i j} a b := by simp [Leaves.couple, h.free (j := j) a (by grind), show i ∉ t by grind]; grind
  leaf {l c} a b := by
    by_cases e : l ∈ S ∧ c ∈ t
    · simpa [Leaves.couple, h.free (j := c) a (by grind), show l ∉ t by grind, e] using P.fits
    · simpa [Leaves.couple, show l ∉ t by grind, e] using h.leaf a b
  centre {i j} a b := by simpa [Leaves.couple, show i ∉ S by grind, show j ∉ S by grind] using h.centre a b

theorem Cls.wide (h : P.Cls J B ψ) (p : 0 ≤ B) (k : P.Widths u w) (l : P.C.card * B + ((s \ P.C) \ J).card * P.m' < u) : T.Wide s w ψ := by
  have m := P.m_nonneg; have m' := P.m'_nonneg
  have sum (r t : Finset ℕ) {x : ℝ} (p : 0 ≤ x) : ∑ j ∈ r, (if j ∈ t then x else 0) ≤ t.card * x := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]; gcongr; exact inter_subset_right
  let M (i j) := if i ∈ P.C then (if j ∈ P.C then B else 0) + if j ∈ (s \ P.C) \ J then P.m' else 0 else if j ∈ P.C then P.m else 0
  have leaf {i} (j) (hi : i ∈ s) (a : i ∉ P.C) : T.Fits (ψ i j) (M i j) (M j i) := by
    by_cases! b : j ∈ P.C → i ∈ J
    · exact h.free a b ▸ T.fits_zero (by positivity) (by positivity)
    · simpa [M, a, b, hi] using h.leaf a b.1
  refine ⟨h.sym, M, fun i hi j hj _ => ?_, fun i _ => ?_⟩ <;> by_cases a : i ∈ P.C
  · by_cases b : j ∈ P.C
    exacts [by simpa [M, a, b] using h.centre a b, h.sym.star j i ▸ (leaf i hj b).star]
  · exact leaf j hi a
  · simp only [M, a, ↓reduceIte, sum_add_distrib]; grw [sum _ _ p, sum _ _ m', ← k.centre a]; exact l
  · simp only [M, a, ↓reduceIte]; exact (sum _ _ m).trans_lt (k.leaf a ▸ P.small)

theorem Cls.class_mergeDivisors {B'} {z : Z} (h : P.Cls J B ψ) (hl : l ∉ P.C) (hc : c ∈ P.C) (x : P.m' ≤ B') (y : Z.exp z * P.m ≤ B') :
    P.Cls J (B + (B' + B')) (mergeDivisors l c z ψ) := by
  have e {i} (a : i ∉ P.C) (j) : ThetaDivisorTraces.mergeDivisors l c z ψ i j = ψ i j := by simp [ThetaDivisorTraces.mergeDivisors, h.free a (absurd · hl), show i ≠ c by grind]
  have k {i} (a : i ∈ P.C) (j) : T.Fits (if j = c then sh z (ψ i l) else 0) B' B' := by
    split
    exacts [h.sym.star l i ▸ ((h.leaf hl a).star.shift z).mono x y, T.fits_zero (P.m'_nonneg.trans x) (P.m'_nonneg.trans x)]
  exact ⟨h.sym.symmetric_mergeDivisors .., fun a b => e a _ ▸ h.free a b, fun a b => e a _ ▸ h.leaf a b, fun a b => (h.centre a b).add ((k a _).add (k b _).star)⟩

variable (P)

theorem VJ_insert_eq_prod_mul_h0 {w' : ℕ → ℝ} {f : ℕ → Test Z} (hc : c ∈ P.C) (d : ∀ j ∈ J, j ∉ P.C) (n : c ∉ s) (h : Sym ψ') (p : 0 < w' c)
    (hw : ∀ i ≠ c, w' i = w i) (e : ∀ i ≠ c, ∀ j ≠ c, ψ' i j = ψ i j) (hf : ∀ i ≠ c, ψ' i c = f i) :
    P.WeightedIntersectionRank J (insert c s) w' ψ' = (∏ i ∈ s, w i) * h0 ⊥ (P.N c w J ⊓ P.F s w ψ f) (w' c) := by
  have k (i) (hi : i ∈ s) := ne_of_mem_of_not_mem hi n
  rw [WeightedIntersectionRank, P.N_eq_Γ hc d p hw, P.rk_sections n h (fun i hi => hw i (k i hi)) (fun i hi j hj => e i (k i hi) j (k j hj))
    (fun i hi => hf i (k i hi)) p (P.alg_N ..) (P.free_N w (d c · hc) fun _ => rfl)]

def Large (J : Finset ℕ) : Prop :=
  ∀ s, P.C ⊆ s → J ⊆ s → ∀ B ≥ 0, ∀ᶠ u in atTop, ∀ w ψ, P.Widths u w → P.Cls J B ψ → P.WeightedIntersectionRank J s w ψ = P.χJ J s w ψ

theorem stage (ih : P.Large J) (n : l ∉ J) (d : ∀ j ∈ insert l J, j ∉ P.C) (hC : P.C ⊆ s) (hJ : insert l J ⊆ s) (p : 0 ≤ B) (hc : c ∈ P.C) :
    ∀ᶠ u in atTop, ∀ w ψ, P.Widths u w → P.Cls J B ψ → ψ l c = 0 → P.WeightedIntersectionRank (insert l J) s w ψ - P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} {c}) ≤
      P.χJ J s w ψ - P.χJ J s w (ψ + P.couple {l} {c}) := by
  obtain ⟨hl, d'⟩ := (forall_mem_insert ..).1 d
  have ne : c ≠ l := ne_of_mem_of_not_mem hc hl
  obtain ⟨r, nc, nl, rfl⟩ : ∃ r, c ∉ r ∧ l ∉ r ∧ insert c (insert l r) = s := ⟨(s.erase c).erase l, by grind⟩
  have nc' : c ∉ insert l r := by simp [ne, nc]
  obtain ⟨K, hK⟩ := P.f.bdd.compact.bddAbove_image (f := fun z => Z.exp z * P.m) (by fun_prop)
  have := P.m'_nonneg
  obtain ⟨v, ih, pv⟩ := ((ih (insert c r) (by clear * - hC hl; grind) ((subset_insert_iff_of_notMem n).1 (insert_comm c l r ▸ (subset_insert ..).trans hJ)) (B + (max P.m' K + max P.m' K)) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_gt_atTop (0 + P.m' + v)] with u hu w ψ k h zero
  have pw := k.pos (by linarith)
  have e₁ (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, ∀ j ≠ c, (ψ + P.couple {l} {c}) i j = ψ i j := by simp +contextual [couple]
  have e₂ (ψ : ℕ → ℕ → Test Z) (i) (_ : i ≠ c) : (ψ + P.couple {l} {c}) i c = update (ψ · c) l (ψ l c + P.f) i := by
    by_cases e : i = l <;> simp [couple, e, ne]
  have e₃ (z) (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, ∀ j ≠ c, mergeDivisors l c z ψ i j = ψ i j := by simp +contextual [mergeDivisors]
  have e₄ (z) (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, mergeDivisors l c z ψ i c = ψ i c + sh z (ψ i l) := by simp +contextual [mergeDivisors]
  have euler {s} {w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} (n : c ∉ s) (h : Sym ψ') (hw : ∀ i ≠ c, w' i = w i)
      (e : ∀ i ≠ c, ∀ j ≠ c, ψ' i j = ψ i j) (hf : ∀ i ≠ c, ψ' i c = f i) : T.χ (insert c s) w' ψ' = T.euler s w ψ f (w' c) := by
    apply T.χ_eq_euler n h <;> clear * - n hw e hf <;> grind
  have nS {S} (hS : S ∈ J.powerset) : l ∉ S := fun h => n (mem_powerset.1 hS h)
  have falls := Falls.sum (s := J.powerset) (Λ := T.hgt (w l) (ψ l c + P.f) - T.hgt (w l) (ψ l c)) (fun S hS =>
    (congrArg (fun A => Falls P.f (T.hgt (w l) (A + P.f) - T.hgt (w l) A) _ _) (show (ψ + P.couple S P.C) l c = ψ l c by simp [couple, nS hS, hl])).mp
      (T.falls nl (h.sym.add (P.sym_couple S P.C)) w ((ψ + P.couple S P.C) · c) P.f)) fun S => (if S = ∅ then 1 else 0) - (-1) ^ S.card
  have key := P.impose (N := P.N c w (insert l J)) (w := w) (f := (ψ · c)) nl h.sym (fun _ _ => h.sym.1 _ _) P.nonneg (zero ▸ T.fits_zero le_rfl le_rfl) P.fits
    (by rw [k.leaf hl, zero_add]; exact (le_mul_of_one_le_left P.m_nonneg (by exact_mod_cast card_pos.2 ⟨c, hc⟩)).trans_lt P.small)
    (hu.trans_le (k.centre hc)) (prod_pos (s := r) fun i _ => pw i) (P.isBundle_layer c w J) (P.free_N w n (absurd · hl))
    (by simpa only [zero, zero_add, k.leaf hl] using P.N_insert_le w hc n hl) falls fun z hz v' le => by
      have x := ih _ _ (k.update (by linarith) hc le) (h.class_mergeDivisors hl hc le_sup_left (le_sup_of_le_right (hK ⟨z, hz, rfl⟩)))
      rw [P.VJ_insert_eq_prod_mul_h0 hc d' nc (h.sym.symmetric_mergeDivisors ..) (by simp; linarith) (fun _ h => update_of_ne h ..) (e₃ z ψ) (e₄ z ψ), update_self] at x
      refine x.trans (sum_congr rfl fun S hS => congrArg _ ?_)
      rw [show mergeDivisors l c z ψ + P.couple S P.C = mergeDivisors l c z (ψ + P.couple S P.C) by
          have : ∀ i, P.couple S P.C i l = 0 := by simp [couple, nS hS, hl]
          funext i j; simp only [mergeDivisors, Pi.add_apply, this, add_zero]; exact add_right_comm ..,
        euler nc ((h.sym.add (P.sym_couple ..)).symmetric_mergeDivisors ..) (fun _ h => update_of_ne h ..) (e₃ z _) (e₄ z _), update_self]
  rw [P.VJ_insert_eq_prod_mul_h0 hc d nc' h.sym (pw c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
    P.VJ_insert_eq_prod_mul_h0 hc d nc' (h.sym.add (P.sym_couple ..)) (pw c) (fun _ _ => rfl) (e₁ ψ) (e₂ ψ), ← mul_sub, prod_insert nl, χJ, χJ, ← sum_sub_distrib]
  refine key.trans_eq (sum_congr rfl fun S _ => ?_)
  have sym := h.sym.add (P.sym_couple S P.C)
  rw [add_right_comm ψ, euler nc' (sym.add (P.sym_couple ..)) (fun _ _ => rfl) (e₁ _) (e₂ _),
    euler nc' sym (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, mul_sub]

theorem D_add_le (s w) (h : Sym ψ) (k : Sym ψ') : P.D s w (ψ + ψ') ≤ P.D s w ψ :=
  inf_mono_fun fun j _ => inf_mono_fun fun i _ => P.Γ_mono _ _ (P.alg_K ..) (P.alg_K ..)
    (P.K_anti _ _ (isBoundedProfile_of_nonneg (h.1 _ _)) (isBoundedProfile_of_nonneg ((h.add k).1 _ _)) (le_add_of_nonneg_right (a := ψ i j) (k.1 i j)))

theorem large (d : ∀ j ∈ J, j ∉ P.C) : P.Large J := by
  induction J using Finset.induction_on with
  | empty => simp [Large, WeightedIntersectionRank, χJ, rk_bot]
  | insert l J n ih =>
    intro s hC hJ B p
    obtain ⟨hl, d'⟩ := (forall_mem_insert ..).1 d
    obtain ⟨m, hJ'⟩ := insert_subset_iff.1 hJ
    filter_upwards [ih d' s hC hJ' B p, P.C.eventually_all.2 fun c => P.stage (ih d') n d hC hJ p, eventually_gt_atTop 0,
      eventually_gt_atTop (P.C.card * B + ((s \ P.C) \ J).card * P.m')] with u ih stage pu hu w ψ k h
    have cls {t} : t ⊆ P.C → P.Cls J B (ψ + P.couple {l} t) := Cls.couple (by simpa) (by simp [n, hl])
    have zero (c) : ψ l c = 0 := h.free hl (by simp)
    have upper (t) (ht : t ⊆ P.C) : P.WeightedIntersectionRank (insert l J) s w ψ - P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} t) ≤
        P.χJ J s w ψ - P.χJ J s w (ψ + P.couple {l} t) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert c t nc x =>
        obtain ⟨hc, ht⟩ := insert_subset_iff.1 ht
        rw [P.couple_insert' nc, ← add_assoc]
        linarith [x ht, stage c hc w _ k (cls ht) (by simp [couple, zero, nc, ne_of_mem_of_not_mem hc hl])]
    have inside : P.D s w (ψ + P.couple {l} P.C) ≤ P.N none w (insert l J) := P.le_N_insert J fun c hc => by
      simpa [sec, couple, zero, hc, hl, k.leaf hl] using
        (P.le_D (ψ := ψ + P.couple {l} P.C) (w := w)).1 le_rfl c (hC hc) l m (ne_of_mem_of_not_mem hc hl).symm
    have full : P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} P.C) = P.V s w (ψ + P.couple {l} P.C) := by rw [WeightedIntersectionRank, inf_eq_right.2 inside]; rfl
    have lower : P.WeightedIntersectionRank J s w ψ + P.V s w (ψ + P.couple {l} P.C) ≤ P.WeightedIntersectionRank (insert l J) s w ψ + P.WeightedIntersectionRank J s w (ψ + P.couple {l} P.C) := by
      have le := P.D_add_le s w h.sym (P.sym_couple {l} P.C)
      simp only [WeightedIntersectionRank, PointEnsembleRules.V, ← mul_add]
      rw [← rk_sup_add_inf, inf_assoc, inf_eq_right.2 le]
      exact mul_le_mul_of_nonneg_left (add_le_add (rk_mono (sup_le (inf_le_inf_right _ (P.N_le_insert _ _ n)) (le_inf inside le))) le_rfl)
        (prod_nonneg fun i _ => (k.pos pu i).le)
    linarith [upper _ subset_rfl, P.χJ_insert n s w ψ, ih w ψ k (h.mono (subset_insert ..)), ih w _ k (cls subset_rfl),
      P.volume_eq ((cls subset_rfl).wide p k hu)]

end Leaves
end GaussianFoundations.Zeros.ThetaDivisorTraces
