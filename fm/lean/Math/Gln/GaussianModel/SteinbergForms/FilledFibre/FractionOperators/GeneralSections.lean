import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c G y : Bop K} {θ ε δ r s t : ℝ} {R S T : Set Site} {α : Type}

def Through (θ ε : ℝ) (a b : Bop K) : Prop := ∃ m, Deep 0 m ∧ Small θ ε (a - m * b)

protected theorem Through.refl (θ) (a : Bop K) : Through θ 0 a a := ⟨1, .one, by simpa using Deep.zero.small le_rfl⟩

theorem Through.mul (h : Through θ ε a b) (k : Deep 0 c) : Through θ ε (a * c) (b * c) :=
  h.imp fun _ h => ⟨h.1, (h.2.mul_right (θ := θ) k).of_eq (by rw [sub_mul, mul_assoc])⟩

theorem Through.len_le (h : Through θ ε a b) (x : Deep 0 a) (y : Deep 0 b) (p : 0 ≤ θ) : a.len θ ≤ b.len θ + θ * ε := by
  obtain ⟨m, d, h⟩ := h
  linarith [len_le_add θ a (m * b), d.len_mul_left (θ := θ) (t := θ) b, h.len_le (x.sub (d.mul y)) p]

def IsGeneral (T : Set Site) (G : Bop K) (θ ε : ℝ) (a : Bop K) : Prop :=
  ∃ y : Bop K, y.On Tᶜ ∧ Deep 0 y ∧ G.rank * y.colen θ + (a * y).len θ ≤ (a * G).len θ + ε

theorem len_preact (a b : Bop K) (θ) : len b.lattice ((val a).submodulePreimage (ball θ)) = (a * b).len θ := by
  have w := (a * b).lattice_within_ball θ
  have v : b.lattice ≲ (val a).submodulePreimage (ball θ) := w.imp fun t l => act_le_iff.1 (by simpa [lattice_mul] using l)
  have k : sub (val a).ker ≤ (val a).submodulePreimage (ball θ) := by simpa only [preact_sub, Lax.map_bot] using (preact_sub (val a) ⊥).ge.trans (preact_mono _ (by simp))
  have e := act_inf_preact (val a) ⊤ (ball θ)
  rw [top_inf_eq] at e
  rw [← sup_eq_left.2 k, ← len_act_act _ _ _ (by within), e, inf_comm, len_inf_of_le (act_mono _ le_top), ← lattice_mul]; rfl

theorem exists_general [Finite α] {β : Type} [Finite β] (W : α → K.Map Unit β) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r) (hi : r ≤ 1) (e : 0 < ε) :
    ∃ (G : Bop K) (Q : Set Site), Q.Countable ∧ Disjoint R Q ∧ G.On (T ∪ Q) ∧ IsProj G ∧ G.rank = r ∧ ∀ j {Y} {a : Bop K} {θ},
      (W j).submodulePreimage Y = (val a).submodulePreimage (ball θ) → Lies (R \ T) Y → Deep 0 a → 0 < θ → IsGeneral T G θ (θ * ε) a := by
  let Ψ (j) : K.Sub (β ⊕ Unit × Unit) := (W j).graph.comap (.pull (Sum.elim (fun _ => .inr ((), ())) .inl))
  obtain ⟨X, Q, cQ, d, o, -, rfl, h⟩ := exists_generalFor (S := (ball 0 : K.Mod Unit)) (r := r) Ψ cT cR (by simpa) (half_pos e) (by sites) (by within) lo
  obtain ⟨G, oG, n, i, rfl⟩ := exists_proj_off (X := X) (cR.mono (Set.sdiff_subset (t := T))) (by sites)
  obtain ⟨P, s, cP, oP⟩ := oG.exists_countable
  have p : IsProj G := ⟨by simpa, i⟩
  refine ⟨G, P \ T, cP.mono Set.sdiff_subset, by grind, oP.mono (by grind), p, rfl, fun j Y a θ ha om dm pos => ?_⟩
  let J := (val a).submodulePreimage (ball θ)
  have k : ball θ ≤ J := act_le_iff.1 (by simpa using (norm_le_iff.1 dm).act_le θ)
  have pen : IsPencil T (ball 0) (ball 0) J := ⟨cT, ⟨θ, by simpa⟩, by sites, by sites⟩
  have := h j (ball 0) Y (J.left Unit) θ ⊤ (by sites) (by sites) (by
      ext x
      have e (y) : (sub (Ψ j)).Rel y x ↔ sub.onMap (W j) (fun i => x (i, ())) = y := by simp [Ψ, Lin.Sub.Rel, Hom.map_graph, Lin.Map.mem_graph]
      simp only [mem_relImage, e]; simp [J, ← ha, mem_preact, Unique.forall_iff]) pos.le
    (by rw [Hall.product_eq_left]; simp only [ball_smul, twist_zero, Lax.map_left, twist_ball, add_zero]; exact fun x m => mem_left.2 fun u => k (mem_left.1 m u))
    (by sites) (by sites) (by simp) (by simp)
  have l (b : Bop K) : b.lattice ≲ J := b.lattice_within.trans ⟨θ, by simpa⟩
  rw [inf_comm, ← lat, ← p.lattice, Hall.len_product_unit (by simpa [← mul_eq_smul] using l G), ← mul_eq_smul, mul_ball_eq, twist_zero, len_preact] at this
  obtain ⟨Y, M⟩ := pen.exists_isHallMin _ lo
  obtain ⟨y, oy, rfl⟩ := exists_lattice_off cT M.off (.of_le M.le)
  have q := M.eq
  rw [ball_smul, twist_zero, len_preact, hallLen] at q
  refine ⟨y, oy, deep_iff.2 M.le, ?_⟩
  have := mul_le_mul_of_nonneg_left (len_mono_right (ball 0) (le_sup_left (b := ball θ)) M.within) lo
  simp only [rk_top, Nat.card_unique, Nat.cast_one, mul_one] at *
  rw [rank, colen]; linarith [mul_pos pos e]

theorem colen_nonneg (θ) (a : Bop K) : 0 ≤ a.colen θ := len_nonneg ..

theorem Deep.len_le_tensor (h : Deep 0 a) (o : a.On T) (k : y.On Tᶜ) (θ) : a.len θ ≤ (a * y).len θ + a.rank * y.colen θ := by
  have := a.lattice_within; have := (a * y).lattice_within; have := o.lattice; have := k.lattice
  have w : (ball 0 : K.Mod Unit) ≲ y.lattice ⊔ ball θ := by within
  have e := ValuedField.len_mul_right a.lattice _ _ w
  rw [mul_sup_eq, ← o.lattice_mul k disjoint_compl_right, mul_ball_eq, mul_ball_eq, twist_zero, freeRk_eq _ a.lattice_within, span_lattice] at e
  have l : twist θ a.lattice ≤ ball θ := by simpa using (twist θ).toLax.mono (deep_iff.1 h)
  have m := len_mono_right a.lattice (sup_le_sup_left l (a * y).lattice)
  have k := len_triangle a.lattice ((a * y).lattice ⊔ ball θ) (ball θ)
  rw [len_sup] at k
  rw [Bop.len, Bop.len, rank, Bop.colen]; linarith

theorem IsGeneral.len_le (h : IsGeneral T G θ ε b) (g : Deep 0 G) (o : a.On T) (r : a.rank ≤ G.rank) (x : Deep 0 a) (z : Deep 0 b) (p : 0 ≤ θ)
    (u : Through θ δ a b) (v : Through θ δ b a) : a.len θ ≤ (a * G).len θ + ε + 2 * θ * δ := by
  obtain ⟨y, k, d, h⟩ := h
  linarith [x.len_le_tensor o k θ, (u.mul d).len_le (x.mul d) (z.mul d) p, (v.mul g).len_le (z.mul g) (x.mul g) p,
    mul_le_mul_of_nonneg_right r (y.colen_nonneg θ)]

theorem exists_common (F : Finset α) {y : α → Bop K} (c : T.Countable) (o : ∀ j, (y j).On Tᶜ) (θ : α → ℝ) :
    ∃ z : Bop K, z.On Tᶜ ∧ Deep 0 z ∧ (∀ t, z.colen t ≤ ∑ j ∈ F, (y j).colen (θ j)) ∧
      ∀ j ∈ F, ∀ a, Deep 0 a → (a * z).len (θ j) ≤ (a * y j).len (θ j) := by
  have l := fun j => (o j).lattice
  have w (j) (_ : j ∈ F) : (ball 0 : K.Mod Unit) ≲ (y j).lattice ⊔ ball (θ j) := by within
  obtain ⟨z, k, e⟩ := exists_lattice_off (M := ball 0 ⊓ F.inf fun j => (y j).lattice ⊔ ball (θ j)) c
    (Class.inf _ (by sites) (Class.finsetInf _ fun j _ => Class.sup _ (l j) (by sites)))
  refine ⟨z, k, deep_iff.2 (e ▸ inf_le_left), fun t => ?_, fun j m a d => ?_⟩
  · refine (len_mono_right _ le_sup_left (by rw [e]; exact .inf (.of_le le_rfl) (within_finsetInf_iff.2 w))).trans ?_
    rw [e, inf_comm, len_inf']; exact len_finsetInf_le F _ _ w
  · have := (a * y j).lattice_within
    rw [Bop.len, Bop.len, ← len_sup (a * y j).lattice]
    refine len_mono_left ?_ _
    rw [lattice_mul, lattice_mul, e]
    refine (act_mono _ (inf_le_right.trans (Finset.inf_le m))).trans ?_
    rw [act_sup]; exact sup_le_sup_left (by simpa using (norm_le_iff.1 d).act_le (θ j)) _

end SteinbergRankThree.Bop
