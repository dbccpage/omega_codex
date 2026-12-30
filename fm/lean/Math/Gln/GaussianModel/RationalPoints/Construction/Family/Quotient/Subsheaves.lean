import Gln.GaussianModel.RationalPoints.Construction.Family.SpecialLineBundles
import Gln.GaussianModel.RationalPoints.Construction.Family.Descent

noncomputable section
namespace GaussianFoundations.Points.Construction.FibreDeg
open Filter Topology Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ β J : Type} [Finite ι] [Finite κ] [Finite β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  [Ranked L] [Complete L] {τ : Type*} [Fintype τ] {t : J → ℤ} {w : β → M k → k} {a e : ℤ} {Y Y' : (Fam (J → M k) L).Sub ι} {r : ℝ} (B : FibreDeg k L)

structure All (Y : (Fam (J → M k) L).Sub ι) : Prop where
  fam : B.C.fam _ Y
  le : Y ≤ (const _ B.amb).pow ι
  fin (t : J → ℤ) : Fam.Fin t Y

structure Good (Y : (Fam (J → M k) L).Sub ι) : Prop where
  all : B.All Y
  sections (t : J → ℤ) {β : Type} [Finite β] {w : β → M k → k} {a : ℤ} : IsBasis w a → B.All (Γ t w Y)

variable {B}

omit [Complete L] in
theorem deg_add_le_kfibre (f : Matrix κ ι k) {Y' : (Fam (J → M k) L).Sub κ} (h : B.C.fam _ Y) (h' : B.C.fam _ Y') :
    B.deg Y + B.deg Y' ≤ B.deg (Y ⊓ Y'.scalarComap f) + B.deg (Y.scalarMap₂ f ⊔ Y') := eventually_const (f := Construction.general (J → M k)).1 <| by
  filter_upwards [h, h', fibre_deg h, fibre_deg h', fibre_deg (Class.inf _ h (Class.kcomap _ (f := f) h')), fibre_deg (Class.sup _ (Class.kmap _ (f := f) h) h'),
    fibre_inf Y (Y'.scalarComap f), fibre_sup (Y.scalarMap₂ f) Y', fibre_kcomap Y' f, eventually_fibre_scalarMap_eq Y f] with p h h' a b c d e₁ e₂ e₃ e₄
  rw [← a, ← b, ← c, ← d, e₁, e₂, e₃, e₄]; exact B.kfibre f h h'

private theorem mem_Γ {T : Vectors J τ} (h : (B.mix ι T).Bounded Y) (b : IsBasis w a) : B.Mem T (Γ t w Y) := by
  classical
  obtain ⟨K, y, pos, p⟩ := h
  obtain ⟨A, top, sub⟩ : ∃ A, B.Mem T A ∧ Γ t w Y ≤ A :=
    ⟨(const _ B.amb).pow _, ⟨Class.pow _ (Class.fam_const.2 B.mem_ambient), le_rfl, fun _ => Class.pow _ (fin_const _)⟩,
      (Γ_le_Γ y.2).trans (by rw [← Lax.map_pow, Γ_const t b]; intro x; simp)⟩
  have mem (S) : B.Mem T (A ⊓ cut t w S Y) :=
    ⟨Class.inf _ top.1 (Class.finsetInf _ fun u _ => Class.kcomap _ (Mem.shift y t u).1), inf_le_left.trans top.2,
      fun i => Class.inf _ (top.3 i) (Class.finsetInf _ fun u _ => Class.kcomap _ ((Mem.shift y t u).3 i))⟩
  have low (S) : (B.mix _ T).d A - K * rk A ≤ (B.mix _ T).d (A ⊓ cut t w S Y) - K * rk (A ⊓ cut t w S Y) := by
    induction S using Finset.induction with
    | empty => simp [cut, Curve.cut]
    | insert u S _ ih =>
      have n := mem S
      have e := Curve.rk_cut_insert w (A) S (shift t · Y) u
      simp only [cut, Curve.inf_cut_insert] at *
      generalize A ⊓ Curve.cut w S (shift t · Y) = N at n e ih ⊢
      have s := Mem.shift y t u
      have i : B.Mem T (N.scalarMap₂ (evalAt ι w u) ⊔ shift t u Y) :=
        (B.mix ι T).sup ⟨Class.kmap _ n.1, scalarMap_le_iff_le_scalarComap.2 (n.2.trans (pow_le_scalarComap ..)), fun i => Class.kmap _ (n.3 i)⟩ s
      have p := p (i.shift t (-u))
      rw [mix_shift i, ← (shift t u).dist_eq, shift_shift, neg_add_cancel, shift_zero, dist_comm, dist_of_le le_sup_right, ← e,
        ← mix_shift (t := t) (u := u) y] at p
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (Fam.deg_kfibre (evalAt ι w u) (n.3 i) (s.3 i)) (T.pos i).le
      simp only [mul_add, Finset.sum_add_distrib, mix_d] at this p ih ⊢; linarith [deg_add_le_kfibre (evalAt ι w u) n.1 s.1]
  have l := (tendsto_const_nhds (x := A)).inf_nhds <| tendsto_cut t Y b.inSystem (S := fun n => (Finset.range n).map (Infinite.natEmbedding _))
    (fun _ _ => by simp) (by simpa using tendsto_id (x := atTop (α := ℕ)) |>.congr fun _ => id_eq _)
  rw [inf_eq_right.2 sub] at l
  exact (((B.mix _ T).closed _).mem_of_tendsto l (.of_forall fun _ => ⟨mem _, (low _).trans (sub_le_self _ (mul_nonneg pos (rk_nonneg _)))⟩)).1

theorem good_of_bounded [CharZero k] {T : Vectors J τ} (h : (B.mix ι T).Bounded Y) (s : ∀ t, ∃ n : ℤ, n ≠ 0 ∧ n • t ∈ Submodule.span ℤ (.range T.v)) : B.Good Y :=
  have a {ι : Type} [Finite ι] {Y : (Fam (J → M k) L).Sub ι} (h : B.Mem T Y) : B.All Y :=
    ⟨h.1, h.2, fun t => let ⟨_, n, m⟩ := s t; fin_of_span t (Set.forall_mem_range.2 h.3) n m⟩
  ⟨a h.mem, fun _ _ _ _ _ b => a (mem_Γ h b)⟩

theorem All.shift (h : B.All Y) (t u) : B.All (shift t u Y) :=
  ⟨Class.fam_pull _ _ h.1, by simpa using (Fam.shift t u).mono h.2, by simpa using h.3⟩

theorem Good.cut (y' : B.Good Y') (y : B.All Y) (h : IsBasis w a) (t S) : B.All (Γ t w Y' ⊓ Fam.cut t w S Y) :=
  have s := y'.sections t h
  ⟨Class.inf _ s.1 (Class.finsetInf _ fun u _ => Class.kcomap _ (y.shift t u).1), inf_le_left.trans s.2,
    fun v => Class.inf _ (s.3 v) (Class.finsetInf _ fun u _ => Class.kcomap _ ((y.shift t u).3 v))⟩

variable [CharZero k]

private theorem descent (y : B.All Y) (y' : B.All Y') (h : ∀ S, B.All S → Y ≤ S → S ≤ Y' → Fam.deg t S + e * rk S ≤ r) {T} (m : B.All T)
    (lo : Fam.lift Y ≤ T) (hi : T ≤ Fam.lift Y') : Fam.deg (twisted t 1) T + e * rk T ≤ r := by
  classical
  have := Fintype.ofFinite J
  let D := B.mix ι (J := Option J) ⟨1, (Pi.single · 1), by simp⟩
  obtain ⟨c, bdd⟩ := D.bdd
  suffices ∀ K > 0, K * (Fam.deg (twisted t 1) T + e * rk T - r) ≤ c - D.d T from le_of_not_gt fun l =>
    let ⟨K, p, b⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (sub_pos.2 l)).eventually_gt_atTop _)).exists; (this K p).not_gt b
  intro K pos
  let V : Vectors (Option J) (Option (Option J)) := ⟨(·.elim K 1), (·.elim (twisted t 1) (Pi.single · 1)), by simpa [Option.forall]⟩
  have d (S) : (B.mix ι V).d S = D.d S + K * Fam.deg (twisted t 1) S := by simp [V, D]; ring
  have up {Y : (Fam (J → M k) L).Sub ι} (y : B.All Y) : B.Mem V (Fam.lift Y) := ⟨Class.fam_lift.2 y.1, by simpa using Fam.lift.mono y.2,
    fun i => (fin_pull (t := fun j : J => V.v i j) _ _ fun _ _ => rfl).2 (y.3 _)⟩
  let Q := B.mix ι V
  have := HarderNarasimhanLattice.isComplete_of_closed Q.hn Q.closed
  have pair : HarderNarasimhanLattice.Pair Q.C (Fam.lift Y) (Fam.lift Y') := ⟨up y, up y', lo.trans hi⟩
  obtain ⟨G, g, l, l', best, large⟩ : ∃ G, B.Mem V G ∧ Fam.lift Y ≤ G ∧ G ≤ Fam.lift Y' ∧ Q.d T + K * e * rk T ≤ Q.d G + K * e * rk G ∧
      ∀ S, B.Mem V S → Fam.lift Y ≤ S → S ≤ Fam.lift Y' → Q.d S = Q.d G → rk S = rk G → S ≤ G :=
    have z := Q.hn.h0_step pair (-(K * e))
    ⟨_, Q.hn.step_mem pair (-(K * e)), Q.hn.le_step pair _, Q.hn.step_le pair _, by linarith [Q.hn.le_h0 pair ⟨m.1, m.2, fun _ => m.3 _⟩ lo hi (- -(K * e))],
      fun S m l l' a b => Q.hn.le_step_of_max pair m l l' (by rw [z, a, b])⟩
  obtain ⟨S, rfl⟩ := exists_lift (S := G) fun u => by
    have fix (Y : (Fam (J → M k) L).Sub ι) : Fam.shift (twisted 0 1) u (Fam.lift Y) = Fam.lift Y := by simp [pull_pull, move, twisted]
    exact eq_of_le_of_rk_le (large _ (g.shift ..) ((fix Y).ge.trans (Lax.mono _ l)) ((Lax.mono _ l').trans (fix Y').le) (mix_shift g) (by simp)) (by simp)
  have := h S ⟨Class.fam_lift.1 g.1, Fam.lift.le_iff.1 (by simpa using g.2), fun v => (fin_lift (φ := 0)).1 (fin_of_basis (fun j => g.3 (some j)) _)⟩
    (by simpa using l) (by simpa using l')
  simp only [Q, d, deg_lift, Emb.rk_eq] at best
  nlinarith [bdd _ ⟨g.1, g.2, fun j => g.3 (some j)⟩]

theorem Good.h0_le (y' : B.Good Y') (y : B.All Y) (l : Y ≤ Y') (n : e ≠ 0)
    (h : ∀ S, B.All S → Y ≤ S → S ≤ Y' → Fam.deg t S - Fam.deg t Y + e * (rk S - rk Y) ≤ r) : Fam.h0 t Y Y' e ≤ r :=
  Fam.h0_le fun w S b => le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨T, lo, hi, c, f, k⟩ := exists_generated b n (y.3 t) l le_rfl pos
    have s := y'.cut y b t S
    have := descent (t := t) (e := e) (r := r + Fam.deg t Y + e * rk Y) y y'.all (fun S a b c => by linarith [h S a b c])
      ⟨c _ y.1 s.1, hi.trans (by simpa using Fam.lift.mono y'.all.2), fun v => by
        convert f (fun j => v j) (v none) (y.3 _) (s.3 _); ext (_ | _) <;> rfl⟩ lo hi
    linarith

end GaussianFoundations.Points.Construction.FibreDeg
