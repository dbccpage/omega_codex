import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Regions

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology MeasureTheory SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le one_lt_p sum_le add_le)
variable [SteinbergRankThree.Datum] {n k a : ℕ} [NeZero n] {G : Type} [Group G] [TopologicalSpace G] [MeasureSpace G] {P : CellParameters G} {S : Shape} {D : Discs S}
  {U V V' : Set (Pt n)} {z z' : Pt n} {f h : Pt n → Cl} {N j j' b b' t t' : ℝ}

variable (P D) in
def height (J : Option (Eqn n) →₀ ℕ) : ℝ := wt (S.expo P.depth D.inner) J

variable (P D) in
theorem exists_degree (p : 0 < S.thick) (J : Option (Eqn n) →₀ ℕ) : ∃ x ≥ 0, P.depth * x ≤ height P D J ∧
    ∀ t, wt (S.expo t S.wide) J = t * x ∧ wt (S.expo (P.depth - t) D.inner) J = height P D J - t * x :=
  ⟨(∑ i, (J (some i) : ℝ)) / S.thick, by positivity, by have := D.log_pos; simp only [height, S.weight_equationValuation, le_add_iff_nonneg_left]; positivity,
    fun t => ⟨by simp [S.weight_equationValuation, D.wide_pos.ne'], by simp only [height, S.weight_equationValuation]; ring⟩⟩

variable (P D) in
theorem exists_lt_of_height (p : 0 < S.thick) (b : ℝ) : ∃ A : ℕ, ∀ N > 0, ∀ J : Option (Eqn n) →₀ ℕ, height P D J ≤ b * (N : ℕ) → ∀ i, J i < A * N := by
  have o (i) : 0 < S.expo (n := n) P.depth D.inner i := by cases i; exacts [D.log_pos, div_pos P.depth_pos p]
  obtain ⟨A, l⟩ := (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.const_mul_atTop (o i)).eventually_gt_atTop b).exists
  exact ⟨A, fun N q J h i => (Nat.cast_lt (α := ℝ)).1 <| lt_of_mul_lt_mul_left (((Finset.single_le_sum (fun i _ => mul_nonneg (o i).le (J i).cast_nonneg)
    (Finset.mem_univ i)).trans h).trans_lt (by rw [Nat.cast_mul, ← mul_assoc]; gcongr; exact l i)) (o i).le⟩

variable (P D) in
theorem exists_low (p : 0 < S.thick) (b : ℝ) : ∃ F : Finset (Option (Eqn n) →₀ ℕ), ∀ J, J ∈ F ↔ height P D J ≤ b :=
  let ⟨A, h⟩ := exists_lt_of_height (n := n) P D p b
  ((finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => A * 1)).subset (t := {J | height P D J ≤ b}) fun J m i => (h 1 one_pos J (by simpa) i).le).exists_finset

variable (P D k z j b t f) in
def Faint : Prop := ∃ g ∈ ofLevel k univ, Val (S.tube z (j * P.loss) S.wide) t g ∧ Val (S.tube z (P.depth + (j - 5) * P.loss) D.inner) (t + b) (f - g)

theorem Faint.mono (h : Faint k P D z f j b t) (s : ∀ x ∈ ({0, P.depth - 5 * P.loss} : Set ℝ), ∀ r ≥ D.inner, S.tube z' (x + j' * P.loss) r ⊆ S.tube z (x + j * P.loss) r)
    (l : t' ≤ t) (o : b' ≤ b) : Faint k P D z' f j' b' t' := h.imp fun _ ⟨m, x, y⟩ =>
  ⟨m, fun w i => x.mono l w (by simpa using s 0 (.inl rfl) _ D.inner_lt.le (by simpa using i)),
    fun w i => y.mono (add_le_add l o) w (by convert s _ (.inr rfl) _ le_rfl (a := w) (by convert i using 2; ring) using 2; ring)⟩

theorem Faint.weaken (h : Faint k P D z f j (b * N) (t * N)) (p : 0 < S.thick) (q : 0 ≤ N) (s : j ≤ j' := by linarith) (l : t' ≤ t := by linarith)
    (o : b' ≤ b := by linarith) : Faint k P D z f j' (b' * N) (t' * N) :=
  h.mono (fun _ _ _ _ _ m => ⟨antitone_shell _ _ (by have := P.loss_pos; gcongr) m.1, m.2⟩) (by gcongr) (by gcongr)

variable (P D z V) in
structure Between (Z : Option (Eqn n) → Pt n → Cl) : Prop where
  thick_pos : 0 < S.thick
  loss_le : 10 * P.loss ≤ P.depth
  subset : V ⊆ S.tube z 0 S.wide
  inner : ∀ t ≤ P.depth, ∀ r ∈ Icc D.inner S.wide, depths V Z (S.expo t r) ⊆ S.tube z t r
  outer : ∀ t ∈ Icc 0 P.depth, ∀ r ∈ Icc D.inner S.wide, S.tube z (t + P.loss) r ⊆ depths V Z (S.expo t r)

theorem Between.val {ν : Type} [Fintype ν] {Z m c C} {β : ν → _} (B : Between P D V z Z) (X : IsSplit V Z k m β c C) (i : f ∈ ofLevel k V) {F : Finset _}
    (e : ∀ J, J ∈ F ↔ height P D J ≤ b) (crude : ∀ a J, ‖c a J f‖ ≤ (ℓ : ℝ) ^ (P.depth * N - t - b))
    (h : ∀ a J, height P D J ≤ 2 * P.depth * N → ‖c a J f‖ ≤ (ℓ : ℝ) ^ (max 0 (height P D J - b) - t - 10 * P.loss * N)) (p : 0 ≤ N) (l : b ≤ P.depth * N) :
    let g := ∑ a, ∑ J ∈ F, c a J f • (power Z J * β a)
    Val (S.tube z P.loss S.wide) t g ∧ Val (S.tube z (P.depth - 4 * P.loss) D.inner) (t + b) (f - g) := by
  obtain ⟨δ, Θ, _⟩ := And.intro P.loss_pos (And.intro P.depth_pos B.loss_le)
  refine ⟨fun w m => ?_, fun w m => ?_⟩
  · replace m := (B.outer 0 ⟨le_rfl, Θ.le⟩ _ ⟨D.inner_lt.le, le_rfl⟩ (by simpa using m)).1
    simp only [Finset.sum_apply]; refine sum_le (p_rpow_pos _).le fun a _ => sum_le (p_rpow_pos _).le fun J j => ?_
    rw [e] at j
    grw [Pi.smul_apply, _root_.norm_smul, h a J (by nlinarith), max_eq_left (by linarith), Pi.mul_apply, norm_mul, X.β_le a w m, show ‖power Z J w‖ ≤ 1 by
      simpa [power, -Fintype.prod_option] using Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => pow_le_one₀ (norm_nonneg _) (X.Z_le j w m)]
    simp only [mul_one, p_rpow_le]; nlinarith
  replace m := B.outer (P.depth - 5 * P.loss) ⟨by linarith, by linarith⟩ _ ⟨le_rfl, D.inner_lt.le⟩ (a := w) (by convert m using 2; ring)
  simpa [power] using X.rest F i (p_rpow_pos (-(t + b))).le w m.1 fun a J j => by
    obtain ⟨x, x₀, x₁, E⟩ := exists_degree P D B.thick_pos J
    rw [e, not_le] at j
    grw [power_le m, (E _).2]
    obtain o | o := le_total (height P D J) (2 * P.depth * N)
    · grw [h a J o, max_eq_right (by linarith), ← Real.rpow_add p_pos, p_rpow_le]; nlinarith [show x ≤ 2 * N by nlinarith]
    · grw [crude, ← Real.rpow_add p_pos, p_rpow_le]; nlinarith

theorem ofLevel_anti (l : U ⊆ V) (m : f ∈ ofLevel k V) : f ∈ ofLevel k U := Eventually.mono m fun _ h => h.subset l

variable (P D k V V') in
structure Patch where
  piece : Pt n → Set (Pt n)
  Z : Option (Eqn n) → Pt n × Pt n → Cl
  X : Charts V (integral V) piece Z k
  subset : ∀ z ∈ V, ∀ t, ∀ r ≤ S.wide, S.tube z t r ⊆ V'
  between : ∀ z ∈ V, Between P D (piece z) z fun i w => Z i (z, w)
  snd : ∀ g ∈ ofLevel k V', (g ·.2) ∈ regular (total V piece) (coords n (integral V) k)

theorem Cuts.eventually_patch (c : Cuts U a) (l : 10 * P.loss ≤ P.depth) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ S, S = Shape.mk a η ((ℓ : ℝ) ^ (-M : ℝ)) →
    ∀ (D : Discs S) V V', Affinoid V → Affinoid V' → V ⊆ U → (∀ z ∈ V, ∀ t, ∀ r ≤ S.wide, S.tube z t r ⊆ V') → ∀ᶠ k in atTop, Nonempty (Patch k P D V V') := by
  filter_upwards [c.eventually_depths P.depth P.loss_pos, self_mem_nhdsWithin] with η H p
  filter_upwards [H, eventually_ge_atTop c.M] with M H big
  rintro _ rfl D V V' v v' s t
  have pc := c.pieces big (moving_integral v) s (Shtuka.family_base (moving_integral v).family) (by simp)
  obtain ⟨ε, H, e⟩ := ((H _ D.inner_pos).and self_mem_nhdsWithin).exists
  obtain ⟨Z, ag, X⟩ := pc.exists_charts e one_pos
  filter_upwards [X, pc.regular_snd v' fun z m => piece_subset.trans (t z m 0 _ le_rfl)] with k ⟨X, _⟩ r
  refine ⟨_, Z, X, t, fun z m => ?_, r⟩
  replace H := H z (s m) z.base _ (by simp) fun i w k => ag z m i w (.inl k)
  exact ⟨p, l, piece_subset, fun t i r j => (H t i r j).1, fun t i r j => (H t i.2 r j).2 i.1⟩

namespace Patch
variable (p : Patch k P D V V')

variable (N) in
structure Large : Prop where
  one_le : 1 ≤ P.loss * N
  coef {z : Pt n} {f h : Pt n → Cl} {b t t₁ : ℝ} : z ∈ V → h ∈ ofLevel k V' → Val V' (t₁ * N) (f - h) → Faint k P D z f 5 (b * N) (t * N) → 0 ≤ b → t + b ≤ t₁ →
    ∀ a J, height P D J ≤ 2 * P.depth * N → ‖p.X.c z a J h‖ ≤ (ℓ : ℝ) ^ (max 0 (height P D J - b * N) - (t - 11 * P.loss) * N)
  faint {z : Pt n} {f h : Pt n → Cl} {b t t₀ t₁ : ℝ} : z ∈ V → h ∈ ofLevel k V' → Val V' (t₁ * N) (f - h) → Val (S.tube z 0 S.wide) (t₀ * N) f → t₀ ≤ t₁ → t + b ≤ t₁ →
    b ≤ P.depth → t + b + P.loss ≤ t₀ + P.depth → (∀ a J, height P D J ≤ 2 * P.depth * N → ‖p.X.c z a J h‖ ≤ (ℓ : ℝ) ^ ((P.loss - t₀) * N) →
      ‖p.X.c z a J h‖ ≤ (ℓ : ℝ) ^ (max 0 (height P D J - b * N) - t * N - 10 * P.loss * N)) → Faint k P D z f 1 (b * N) (t * N)

theorem eventually_large : ∀ᶠ N in atTop, p.Large N := by
  let _ := p.X.fintype
  obtain ⟨δ, Θ⟩ := And.intro P.loss_pos P.depth_pos
  have C (u : Option (Eqn n) → ℝ) := eventually_imp_distrib_left.2 (exists_cauchy (n := n) (u := u) p.X.C)
  filter_upwards [(tendsto_id.const_mul_atTop δ).eventually ((eventually_ge_atTop 1).and ((C 0).and ((C (S.expo (5 * P.loss) S.wide)).and (C (S.expo P.depth D.inner))))),
    eventually_ge_atTop 0] with N ⟨one, c₀, c₁, c₂⟩ q
  refine ⟨one, fun {z f h b t t₁} m i near ⟨g, j, x, y⟩ b₀ l a J o => ?_, fun {z f h b t t₀ t₁} m i near x l₀ l₁ lb l H => ?_⟩ <;>
    obtain ⟨B, X⟩ := And.intro (p.between z m) (p.X.split z m) <;> have s := B.subset.trans (p.subset z m _ _ le_rfl) <;> replace i := ofLevel_anti s i
  · obtain ⟨e, e₀, e₁, E⟩ := exists_degree P D B.thick_pos J
    replace j := ofLevel_anti (subset_univ (p.piece z)) j
    rw [← sub_add_cancel h g, map_add]
    refine add_le ((c₂ (Shape.equationValuation_nonneg B.thick_pos Θ.le D.inner_pos D.inner_lt.le) (t := t * N + b * N) X (sub_mem i j) (fun w k => ?_) a J).trans (p_rpow_le.2 ?_))
      ((c₁ (Shape.equationValuation_nonneg B.thick_pos (by linarith) D.wide_pos le_rfl) X j (fun w k => x w (B.inner _ (by linarith [B.loss_le]) _ ⟨D.inner_lt.le, le_rfl⟩ k)) a J).trans
        (p_rpow_le.2 ?_))
    · simpa using Local.sub_le (y w (by simpa using B.inner _ le_rfl _ ⟨le_rfl, D.inner_lt.le⟩ k)) (near.mono (by nlinarith) w (s k.1))
    · grw [← le_max_right, height, id]; nlinarith
    · grw [← le_max_left, (E _).1, id]; nlinarith [show e ≤ 2 * N by nlinarith]
  replace c₀ (a J) : ‖p.X.c z a J h‖ ≤ (ℓ : ℝ) ^ ((P.loss - t₀) * N) := by
    simpa [wt, sub_mul] using c₀ le_rfl (t := t₀ * N) X i (fun w k => by simpa using Local.sub_le (x w (B.subset k.1)) (near.mono (by nlinarith) w (s k.1))) a J
  obtain ⟨F, e⟩ := exists_low (n := n) P D B.thick_pos (b * N)
  obtain ⟨x, y⟩ := B.val X i e (fun a J => (c₀ a J).trans (p_rpow_le.2 (by nlinarith))) (fun a J o => H a J o (c₀ a J)) q (by gcongr)
  refine ⟨_, ring_le_ofLevel _ (sum_mem fun a _ => sum_mem fun J _ => Subalgebra.smul_mem _ (mul_mem (prod_mem fun i _ => pow_mem (X.Z_mem i) _) (X.β_mem a)) _),
    (one_mul P.loss).symm ▸ x, fun w k => ?_⟩
  simpa only [Pi.sub_apply, sub_add_sub_cancel, power] using add_le (near.mono (by nlinarith) w (p.subset z m _ _ D.inner_lt.le k)) (y w (by convert k using 2; ring))

variable {p}

theorem Large.pos (h : p.Large N) : 0 < N := pos_of_mul_pos_right (one_pos.trans_le h.one_le) P.loss_pos.le

theorem Large.rough (h : p.Large N) {ν : Type} [Fintype ν] {f g : ν → Pt n → Cl} {F : Pt n → Pt n → Cl} {σ lo : Pt n → ℝ} {R E : ℝ} (s : U ⊆ V)
    (an : ∀ i, Analytic V (f i) ∧ g i ∈ ofLevel k V') (near : ∀ z ∈ V, Val V' (t * N) (F z - ∑ i, f i z • g i)) (b₀ : 0 ≤ b) (R₀ : 0 ≤ R)
    (l : b + R + P.loss ≤ P.depth) (e : 50 * P.loss ≤ E) (floor : Rough U lo (E / 2))
    (H : ∀ z ∈ U, lo z ∈ Icc (b - t) (σ z) ∧ Val (S.tube z 0 S.wide) (-(lo z + R) * N) (F z) ∧
      ∀ c, (σ z < c → Faint k P D z (F z) 3 (b * N) (-c * N)) ∧ (lo z ≤ c → Faint k P D z (F z) 3 (b * N) (-c * N) → σ z ≤ c)) : Rough U σ E := fun x m I _ W c w => by
  obtain ⟨δ, q⟩ := And.intro P.loss_pos h.pos
  obtain o | o := le_or_gt (σ x - E / 2) (lo x)
  · exact (floor x m I W c fun i => ⟨(w i).1, (w i).2.1, fun z o => (H z ((w i).2.1 o)).1.2.trans ((w i).2.2 z o)⟩).imp fun f ⟨a, k, p, b, c⟩ =>
      ⟨a, k, p, le_trans (negPower_anti (by nlinarith)) b, fun i z m => (c i z m).trans (negPower_anti (by nlinarith))⟩
  have lev (z) : ∑ i, f i z • g i ∈ ofLevel k V' := sum_mem fun i _ => Subalgebra.smul_mem _ (an i).2 _
  obtain ⟨⟨_, -⟩, out, sup⟩ := H x m
  obtain ⟨a, J, low, big⟩ : ∃ a J, height P D J ≤ 2 * P.depth * N ∧
      (ℓ : ℝ) ^ (max 0 (height P D J - b * N) - -(σ x - E / 2) * N - 10 * P.loss * N) < ‖p.X.c x a J (∑ i, f i x • g i)‖ := by
    by_contra! k
    linarith [(sup _).2 o.le ((h.faint (s m) (lev x) (near x (s m)) out (by linarith) (by linarith) (by linarith) (by linarith) fun a J l _ => k a J l).weaken
      (p.between x (s m)).thick_pos q.le)]
  obtain ⟨d, d₀, d₁⟩ := Local.exists_norm_btwn Cl (p_rpow_pos (-max 0 (height P D J - b * N))) ((Real.rpow_lt_rpow_left_iff one_lt_p).2 (lt_add_one _))
  simp only [← le_rpow_iff, ← rpow_le_iff]
  refine ⟨fun y => d * p.X.c y a J (∑ i, f i y • g i), (analytic U).smul_mem ?_ d, N, q, ?_, fun i y m => ?_⟩
  · refine ((regular_integral V).le (p.X.regular (sum_mem (t := .univ) fun i _ => mul_mem (regular_fst ((regular_integral V).ge (an i).1) _ k)
      (p.snd _ (an i).2)) a J)).imp fun _ a => (a.subset s).congr fun z _ => congrArg _ (by ext; simp)
  · grw [norm_mul, ← d₀, ← big, ← Real.rpow_add p_pos, p_rpow_le]; nlinarith
  have u := (w i).2.1 m
  obtain ⟨⟨_, _⟩, -, sup⟩ := H y u
  replace m := (w i).2.2 y m
  grw [norm_mul, d₁, h.coef (s u) (lev y) (near y (s u)) (((sup (c i + P.loss)).1 (by linarith)).weaken (p.between y (s u)).thick_pos q.le (by norm_num) le_rfl le_rfl)
    b₀ (by linarith) a J low, ← Real.rpow_add p_pos, p_rpow_le]
  linarith [h.one_le, mul_le_mul_of_nonneg_right e q.le]

end Patch
end SteinbergForms.Filling.Cells
