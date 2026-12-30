import Gln.Reciprocity.FontaineMazur.Extension.NearlySlopePreserving
import Gln.Reciprocity.FontaineMazur.Extension.Splitting

noncomputable section

open Set MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Naming

open Bundle

variable {Λ : DepthSpace} {M N Q E F P : Bundle Λ} {t : Tensor E F P} {s : Splitting P} {V' V : E.Sub} {W' W : F.Sub}
  {p η : ℝ}

def block (t : Tensor E F P) (X : P.Sub) (V' V : E.Sub) (W' W : F.Sub) : ℝ :=
  val (t.left V ⊓ t.right W ⊓ X) - val (t.left V' ⊓ t.right W ⊓ X) - val (t.left V ⊓ t.right W' ⊓ X) +
    val (t.left V' ⊓ t.right W' ⊓ X)

section

variable (l' : s.Splits (t.left V')) (l : s.Splits (t.left V)) (r' : s.Splits (t.right W')) (r : s.Splits (t.right W))
  (hV : V' ≤ V) (hW : W' ≤ W)

include l' l r' r hV hW

theorem val_hook : val ((t.left V' ⊓ t.right W ⊔ t.left V ⊓ t.right W') ⊓ s.fst) =
    val (t.left V ⊓ t.right W ⊓ s.fst) - block t s.fst V' V W' W := by
  have := (l'.inf r).val_modular (l.inf r')
  rw [t.inf_inf_inf, inf_eq_left.2 hV, inf_eq_right.2 hW] at this
  unfold block; linarith

theorem block_le : block t s.fst V' V W' W ≤ (val V - val V') * (val W - val W') := by
  have h₁ := ((l'.inf r).sup (l.inf r')).val_add
  have h₂ := (l.inf r).val_add
  rw [val_hook l' l r' r hV hW, t.val_inf_sup_inf, inf_eq_left.2 hV, inf_eq_right.2 hW] at h₁
  rw [t.val_inf] at h₂
  linarith [val_mono (inf_le_inf_right s.snd (sup_le (inf_le_inf_right (t.right W) (t.left_mono hV))
    (inf_le_inf_left _ (t.right_mono hW))))]

end

section

variable {e : Subquotient M E} {f : Subquotient N F} {g : Subquotient Q P} {t' : Tensor M N Q}
  (h : Subquotient.Induces t e f g t') (l : ∀ V, s.Splits (t.left V)) (r : ∀ W, s.Splits (t.right W))

include h l r

theorem val_inf_res (X Y) : g.ratio * val (t'.left X ⊓ t'.right Y ⊓ g.res s.fst) =
    block t s.fst (e.sub ⊥) (e.sub X) (f.sub ⊥) (f.sub Y) := by
  have hook (X Y) := val_hook (l (e.sub X)) (l (e.sub ⊤)) (r (f.sub Y)) (r (f.sub ⊤)) (by simp) (by simp)
  have splits (X Y) := ((l (e.sub X)).inf (r (f.sub ⊤))).sup ((l (e.sub ⊤)).inf (r (f.sub Y)))
  have := (splits X ⊥).val_modular (splits ⊥ Y)
  rw [sup_sup_sup_comm, ← t.left_sup_inf_right, ← t.left_inf_right_sup, ← map_sup, ← map_sup, sup_bot_eq, bot_sup_eq,
    hook, hook, hook] at this
  rw [Splitting.ratio_mul_val_inf_res, map_inf, h.left, h.right, h.bot, hook]
  unfold block at this ⊢; linarith

theorem indep_of_densest (hM : M.dim = 1) (hN : N.dim = 1)
    (max : ∀ {V' V W' W}, FinLE V' V → FinLE W' W → block t s.fst V' V W' W ≤ p * ((val V - val V') * (val W - val W')))
    (dense : (p - η) * g.ratio ≤ block t s.fst (e.sub ⊥) (e.sub ⊤) (f.sub ⊥) (f.sub ⊤)) (X Y) :
    |val (t'.left X ⊓ t'.right Y ⊓ g.res s.fst) - p * (val X * val Y)| ≤ η := by
  refine (M.dense_finDeg.prod N.dense_finDeg).induction (P := fun x =>
    |val (t'.left x.1 ⊓ t'.right x.2 ⊓ g.res s.fst) - p * (val x.1 * val x.2)| ≤ η) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (X, Y)
  rintro ⟨X, Y⟩ ⟨hX : X.FinDeg, hY : Y.FinDeg⟩
  have key {X' X Y' Y} (a : FinLE X' X) (b : FinLE Y' Y) :
      block t s.fst (e.sub X') (e.sub X) (f.sub Y') (f.sub Y) ≤ p * g.ratio * ((val X - val X') * (val Y - val Y')) :=
    (max ⟨e.sub_le_sub.2 a.1, e.finDeg_sub.2 a.2, e.finDeg_sub.2 a.3⟩
      ⟨f.sub_le_sub.2 b.1, f.finDeg_sub.2 b.2, f.finDeg_sub.2 b.3⟩).trans_eq (by
      rw [e.val_sub X, e.val_sub X', f.val_sub Y, f.val_sub Y', h.ratio]; ring)
  have h₁ := key (.bot hX) (.bot hY)
  have h₂ := key (.top hX) .bot_top
  have h₃ := key (.bot hX) (.top hY)
  have v := val_inf_res h l r X Y
  simp only [block, val_top, val_bot, hM, hN] at h₁ h₂ h₃ v dense
  dsimp only
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ g.ratio_pos <;> linarith

end

theorem ratio_eq (e : Subquotient M E) (h : M.dim = 1) : e.ratio = val (e.sub ⊤) - val (e.sub ⊥) := by
  simp [e.val_sub ⊤, h]

theorem exists_thin (L : Substructure E) {g : E.Sub → ℝ} (cont : Continuous g) (le : FinLE V' V) (m' : V' ∈ L.subs)
    (m : V ∈ L.subs) (lt : g V' < g V) (pos : 0 < η) :
    ∃ (M : Bundle Λ) (e : Subquotient M E), M.NearNeutral η ∧ e.sub ⊥ ∈ L.subs ∧ e.sub ⊤ ∈ L.subs ∧
      g (e.sub ⊥) < g (e.sub ⊤) := by
  obtain ⟨a, lt⟩ : ∃ a, g (harderNarasimhanStep Sub.deg V' V (a + η)) < g (harderNarasimhanStep Sub.deg V' V a) := by
    by_contra! h
    have key (a) (n : ℕ) : g (harderNarasimhanStep Sub.deg V' V a) ≤ g (harderNarasimhanStep Sub.deg V' V (a + n * η)) := by
      induction n with
      | zero => simp
      | succ n ih => simpa [add_mul, add_assoc] using ih.trans (h _)
    exact lt.not_ge (le_of_tendsto' ((cont.tendsto _).comp (tendsto_harderNarasimhanStep_atBot Sub.deg le)) fun a =>
      ge_of_tendsto' ((cont.tendsto _).comp ((tendsto_harderNarasimhanStep_atTop Sub.deg le).comp
        (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const pos)))) (key a))
  have up := slopesLE_harderNarasimhanStep_harderNarasimhanStep Sub.deg le (lt_add_of_pos_right a pos).le
  have low := (slopesGE_harderNarasimhanStep_harderNarasimhanStep Sub.deg le (lt_add_of_pos_right a pos).le).le_deg
  have m₁ := L.harderNarasimhanStep_mem m' m le (a + η)
  have m₂ := L.harderNarasimhanStep_mem m' m le a
  generalize harderNarasimhanStep Sub.deg V' V (a + η) = A' at *
  generalize harderNarasimhanStep Sub.deg V' V a = A at *
  have ratio : 0 < val A - val A' := sub_pos.2 (val_strictMono (up.le.lt_of_ne fun e => lt.ne (e ▸ rfl)))
  obtain ⟨M, e, rfl, rfl, hr, hs⟩ := exists_subquotient up.1 up.2 up.3 ratio ((A.deg - A'.deg) / (val A - val A'))
  have dim : M.dim = 1 := by rw [e.dim_eq, hr, div_self ratio.ne']
  have ge : a ≤ e.shift := hs ▸ (le_div_iff₀ ratio).2 low
  refine ⟨M, e, ⟨dim, ?_, slopeExcess_le .bot_top fun X fin _ _ => ?_⟩, m₁, m₂, lt⟩
  · have := e.deg_sub .top
    rw [val_top, dim] at this
    rw [← hr, eq_div_iff e.ratio_pos.ne'] at hs
    exact mul_left_cancel₀ e.ratio_pos.ne' (by linarith)
  · have := ((e.slopesLE_iff (a := η)).2 (up.mono (by linarith))).bound fin bot_le le_top
    simp only [val_bot, sub_zero, zero_mul] at this ⊢
    exact this.trans (mul_le_of_le_one_right pos.le ((val_mono le_top).trans_eq dim))

end FontaineMazurTheory.Naming
