import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.LatticeTransport
import Gln.GaussianModel.RankTwo.Descent.Frames.RoofEmbedding
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Cost
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.OperatorSums

noncomputable section
namespace RankTwoForms.Same.Twist.Solve
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Sys
open GaussianFoundations.Laurent (Op)
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {T S : Set Site} {Γ B N A A' J : Ω.Sub Unit} {X Y M W : Sys Ω} {σ η ε Λ : ℝ}

variable (k) in
def raw (J A : Ω.Sub Unit) (M : Sys Ω) (Λ : ℝ) : ℝ := rawHull k Λ (sys J A * M).source (sys J A * M).kernel / M.rank

theorem raw_sys_eq_rawHull_div {C D} (j : On S J) (a : On S A) (c : On Sᶜ C) (d : On Sᶜ D) : raw k J A (sys C D) Λ = rawHull k Λ (J ⊓ C) (A ⊔ D) / exc C D := by
  obtain ⟨g, p, q⟩ := exists_perm (J ⊓ C) (A ⊔ D)
  rw [raw, sys_mul j a c d, p, q, unnormalisedHull_perm, rank_sys]

theorem raw_eq_exc_mul_hull (j : k J) (m : M.Over k F) (l : 0 ≤ Λ) : raw k J A M Λ = exc J A * (sys J A * M).hull k Λ := by
  have := m.pos
  obtain z | p := (exc_nonneg J A).eq_or_lt; swap
  · simp [raw, hull]; field_simp
  obtain ⟨S, s, o, a⟩ := exists_sites J A
  obtain ⟨C, D, U, -, d, c, e, rfl⟩ := M.exists_off s
  rw [raw_sys_eq_rawHull_div o a (On.compl c d) (On.compl e d), ← z,
    unnormalisedHull_eq_zero (k.inf j (over_sys.1 m).1) l (inf_le_left.trans ((excess_eq_zero₂.1 z.symm).trans le_sup_left))]
  simp

theorem abs_raw_sub_le_mul_dist (j : k J) (m : M.Over k F) (l : 0 ≤ Λ) (A A') : |raw k J A M Λ - raw k J A' M Λ| ≤ Λ * dist (J ⊓ A) (J ⊓ A') := by
  obtain ⟨S, s, o, a, a'⟩ := Site.exists_large ((eventually_on J).and ((eventually_on A).and (eventually_on A')))
  obtain ⟨C, D, U, -, d, c, e, rfl⟩ := M.exists_off s
  replace c := On.compl c d; replace e := On.compl e d
  obtain ⟨kc, -, p⟩ := over_sys.1 m
  have {A A'} (a : On S A) (a' : On S A') : raw k J A (sys C D) Λ ≤ raw k J A' (sys C D) Λ + Λ * dist (J ⊓ A') (J ⊓ A) := by
    have h : J ⊓ C ⊓ (A' ⊔ D) ≤ J ⊓ A' ⊓ C ⊔ D := by
      calc _ ≤ (C ⊓ D ⊔ J ⊓ A') ⊓ C := by rw [← inf_inf_sup o a' c e, sup_comm]; order
        _ ≤ _ := by rw [sup_inf_assoc_of_le _ inf_le_left]; order
    have h : exc (J ⊓ C ⊓ (A' ⊔ D)) (A ⊔ D) ≤ dist (J ⊓ A') (J ⊓ A) * exc C D := by
      grw [h, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right : D ≤ A ⊔ D), add_zero, excess_inf_sup_of_on_compl₂ (Class.inf _ o a') a c e, ← excess_le_dist₂, excess_inf_right_of_le₂ inf_le_left]
    rw [raw_sys_eq_rawHull_div o a c e, raw_sys_eq_rawHull_div o a' c e, div_add' _ _ _ p.ne']
    grw [unnormalisedHull_le_add_inf (k.inf j kc) l _ (A' ⊔ D), h, mul_assoc]
  rw [abs_sub_le_iff]
  exact ⟨by rw [dist_comm]; linarith [this a a'], by linarith [this a' a]⟩

theorem excess_sup_le_add_dist (i : J ≤ N) (n : On Tᶜ N) (a : On Tᶜ A) (b : On T B) (A') : exc J (B ⊔ A') ≤ exc J (B ⊔ A) + dist (N ⊓ A) (N ⊓ A') := by
  have e := inf_inf_sup (A' := B) n a (Class.top _) (by rwa [compl_compl])
  simp only [inf_top_eq, top_inf_eq] at e
  grw [excess_triangle₄ J (N ⊓ A ⊔ B), ← excess_inf_right_of_le₂ i (_ ⊔ B), e, excess_inf_right_of_le₂ i, sup_comm A, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left : B ≤ B ⊔ A'), add_zero,
    ← excess_le_dist₂]
  gcongr; order

theorem hull_mem (m : M.Over k F) (l : 0 ≤ Λ) : M.hull k Λ ∈ Set.Icc 0 Λ :=
  ⟨div_nonneg (unnormalisedHull_nonneg l) m.pos.le, (div_le_iff₀ m.pos).2 (unnormalisedHull_le_mul m.source l)⟩

variable (k Γ B) in
structure IsSolution (N A J : Ω.Sub Unit) (Y : Sys Ω) (σ η ε : ℝ) : Prop where
  const : k J
  le : J ≤ Γ ⊓ N
  excessSupLe₂ : exc J (B ⊔ A) ≤ (η + ε) * exc N A
  hull {M : Sys Ω} {Λ} : M.Over k ⊤ → 0 ≤ Λ → |raw k J A M Λ - σ * exc N A * (Y * M).hull k Λ| ≤ ε * Λ * exc N A

variable (k T Γ B) in
def Solvable (X Y : Sys Ω) (σ η ε : ℝ) : Prop := ∃ N A J, sys N A = X ∧ On Tᶜ N ∧ On Tᶜ A ∧ IsSolution k Γ B N A J Y σ η ε

theorem IsSolution.perm (h : IsSolution k Γ B N A J Y σ η ε) {g : Equiv.Perm Site} (fix : ∀ s ∈ S, g s = s) (o : On S Γ ∧ On S B ∧ On S N ∧ On S A) :
    IsSolution k Γ B N A (perm g J) Y σ η ε := by
  obtain ⟨c, b, n, a⟩ := o
  refine ⟨k.perm_mem g h.const, ((GaussianFoundations.perm g).mono h.le).trans_eq (On.fixed (Class.inf _ c n) fix), ?_, fun m l => ?_⟩
  · rw [← On.fixed (Class.sup _ b a) fix, Emb.excess_hom_eq]; exact h.excessSupLe₂
  · rw [raw, show sys (GaussianFoundations.perm g J) A = sys J A by rw [← sys_perm g J A, On.fixed a fix]]; exact h.hull m l

theorem Solvable.exists (h : Solvable k T Γ B (sys N A) Y σ η ε) (t : T.Countable) (c : On T Γ) (b : On T B) (n : On Tᶜ N) (a : On Tᶜ A) :
    ∃ J, IsSolution k Γ B N A J Y σ η ε := by
  obtain ⟨N', A', J, e, n', a', h⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨S, s, n₀, a₀⟩ := exists_sites N' A'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (T := S ∩ Tᶜ ∩ g ⁻¹' Tᶜ) t (s.mono fun _ h => h.1.1) 1 g (Set.disjoint_right.2 fun _ h => h.1.2)
    (Set.disjoint_right.2 (by rintro _ ⟨x, h, rfl⟩; simpa using h.2))
  rw [on_perm] at n a
  rw [← On.congr (On.inter (On.inter n₀ n') n) q, ← On.congr (On.inter (On.inter a₀ a') a) q, ← On.fixed c p, ← On.fixed b p]
  exact ⟨GaussianFoundations.perm u J, k.perm_mem u h.const, by simpa using h.le, by simpa only [← Hom.map_sup, Emb.excess_hom_eq] using h.excessSupLe₂,
    fun m l => by simpa only [raw, sys_perm, Emb.excess_hom_eq] using h.hull m l⟩

theorem Solvable.mul (h : Solvable k T Γ B X Y σ η ε) (t : T.Countable) (m : W.Over k ⊤) : Solvable k T Γ B (X * W) (Y * W) σ η ε := by
  obtain ⟨N, A, J, rfl, n, a, h⟩ := h
  obtain ⟨S, s, ⟨n', a'⟩, j, b⟩ := Site.exists_large (((eventually_on N).and (eventually_on A)).and ((eventually_on J).and (eventually_on B)))
  obtain ⟨C, D, U, -, d, c, e, rfl⟩ := W.exists_off (s.union t)
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨kc, -, p⟩ := over_sys.1 m
  have c' := On.compl c d; have e' := On.compl e d
  refine ⟨_, _, J ⊓ C, (sys_mul n' a' c' e').symm, by sites, by sites, k.inf h.const kc, by have := h.le; order, ?_, fun {M Λ} o l => ?_⟩
  · grw [← sup_assoc, excess_inf_sup_of_on_compl₂ j (Class.sup _ b a') c' e', excess_inf_sup_of_on_compl₂ n' a' c' e', h.excessSupLe₂, mul_assoc]
  have := mul_le_mul_of_nonneg_right (h.hull (m.mul o) l) (abs_nonneg (exc C D))
  rw [← abs_mul, abs_of_pos p, raw_eq_exc_mul_hull h.const (m.mul o) l] at this
  rw [raw_eq_exc_mul_hull (k.inf h.const kc) o l, ← sys_mul j a' c' e', excess_inf_sup_of_on_compl₂ j a' c' e', excess_inf_sup_of_on_compl₂ n' a' c' e', mul_assoc Y, mul_assoc (sys J A)]
  exact le_of_eq_of_le (congrArg _ (by ring)) (this.trans_eq (by ring))

variable [Complete Ω]

theorem solvable_one (r : k.Rich) (j : k J) (a : old k A) (n : On Tᶜ N) (o : On Tᶜ A) (le : J ≤ N ⊓ Γ) (p : 0 < σ * exc N A) (lo : σ * exc N A ≤ exc J A)
    (hi : exc J (A ⊔ B) ≤ η * exc N A) : Solvable k T Γ B (sys N A) 1 σ η 0 := by
  obtain ⟨C, c, i, -, e, f⟩ := Descent.Frames.exists_section r j a Set.countable_empty (by simpa using on_univ _) (by simpa using on_univ _) p.le lo
  refine ⟨_, _, C, rfl, n, o, c, by order, by grw [i, sup_comm, hi, add_zero], fun {M Λ} m l => ?_⟩
  have z : C ⊓ A = ⊥ := rk_eq_zero.1 (by linarith [excess_eq_rank_sub_rank_inf₂ C A])
  have := abs_raw_sub_le_mul_dist c m l A ⊥
  rw [raw_eq_exc_mul_hull (A := ⊥) c m l, mul_comm _ M, hull_mul_const r m.source (over_const c (by rintro rfl; simp [← e] at p)) l] at this
  simpa [z, e] using this

theorem Solvable.embeds (h : Solvable k T Γ B X Y σ η 0) (r : k.Rich) (t : T.Countable) (oΓ : On T Γ) (oB : On T B) (x : X.Over k ⊤) (y : Y.Over k ⊤)
    (emb : Embeds k ε X W) (thin : 2 * W.rank ≤ X.rank) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2) (σ0 : 0 ≤ σ) (η0 : 0 ≤ η) :
    Solvable k T Γ B W Y σ η ((1 + 2 * σ + 2 * η) * ε) := by
  obtain ⟨N, A, J, rfl, n, a, h⟩ := h
  obtain ⟨N', A', rfl, ⟨emb⟩⟩ := emb.exists_right t n a
  obtain ⟨emb, top⟩ := emb.exists_top r t e1 (over_sys.1 x).2.2 (by simpa using thin)
  have ranks := emb.abs_rank_sub
  obtain ⟨Q, Q', Θ, packing, ⟨q, _, kΘ⟩, ⟨q0, _⟩, ⟨⟨S, _, _⟩, ⟨S', _, _⟩, _⟩, ⟨_, _, oQ, n', a', _, oΘ⟩, le, near, _⟩ := emb
  obtain rfl : Q' = ⊤ := top
  obtain ⟨U, u, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on Q)))
  obtain ⟨R, c, oR, _, _, _, _⟩ : ∃ R : Set Site, R.Countable ∧ On Rᶜ Q ∧ On R Γ ∧ On R B ∧ On R N ∧ On R A :=
    ⟨T ∪ U ∩ (S ∪ S'), t.union (u.mono Set.inter_subset_left), by sites, by sites, by sites, by sites, by sites⟩
  obtain ⟨g, fix, oJ⟩ := Slopes.exists_keeping c u J
  replace h := h.perm fix ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  generalize GaussianFoundations.perm g J = J at h oJ
  obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := Op.exists_unit packing
  let φ := Op.turnEmb θ⁻¹.isUnit
  have back (Y : Ω.Sub Unit) : φ (turn θ.1.graph Y) = Y := by ext; simp [φ, Op.mem_turn_graph, ← Op.mul_apply]
  have keep {Y : Ω.Sub Unit} (o : On T Y) : φ Y = Y := by nth_rw 1 [← Anchored.turn_of_indep θ.isUnit (On.indep_compl o oΘ), back]
  have symm : θ⁻¹.1.graph = θ.1.graph.relSymm := by
    ext v
    rw [mem_iff_rel, mem_iff_rel, rel_relSymm, Op.rel_graph, Op.rel_graph]
    constructor <;> intro e <;> rw [← e, ← Op.mul_apply] <;> simp
  have kθ : k θ⁻¹.1.graph := symm ▸ Class.relSymm _ kΘ
  have const : k (φ (J ⊓ Q)) := Class.pack _ (Class.packAlong _ kθ) (Class.left _ (k.inf h.const q))
  have i : φ (J ⊓ Q) ≤ φ (N ⊓ Q) := φ.mono (by have := h.le; order)
  rw [← φ.le_iff, back, inf_top_eq] at le
  rw [← φ.dist_eq, φ.map_inf _ A, φ.map_inf (N ⊓ Q), back] at near
  simp only [rk_top, Nat.card_unique, Nat.cast_one, mul_one] at near ranks
  have near' : dist (φ (J ⊓ Q) ⊓ φ A) (φ (J ⊓ Q) ⊓ A') ≤ ε * exc N' A' := by
    refine le_trans ?_ near
    have u (U V) : exc (φ (J ⊓ Q) ⊓ U) (φ (J ⊓ Q) ⊓ V) ≤ exc (φ (N ⊓ Q) ⊓ U) (φ (N ⊓ Q) ⊓ V) := by
      rw [excess_inf_right_of_le₂ inf_le_left, excess_inf_right_of_le₂ inf_le_left]; exact excess_mono₃ (inf_le_inf_right _ i) le_rfl
    simp only [dist_eq_excess_add_excess]; exact add_le_add (u ..) (u ..)
  have w0 := exc_nonneg N' A'
  refine ⟨_, _, _, rfl, n', a', const, le_inf (keep oΓ ▸ φ.mono (by have := h.le; order)) (i.trans le), ?_, fun {M Λ} m l => ?_⟩
  · have a : exc (φ (J ⊓ Q)) (B ⊔ φ A) ≤ (η + 0) * exc N A * rk Q := by
      nth_rw 1 [← keep oB]; grw [← φ.map_sup, φ.excess_hom_eq, SysEmbedding.excess_inf_eq_mul_rk (by sites) (by sites), h.excessSupLe₂]
    have off {Y : Ω.Sub Unit} (y : On Tᶜ Y) : On Tᶜ (φ Y) := Class.pack _ (Class.packAlong _ (symm ▸ Class.relSymm _ oΘ)) (Class.left _ y)
    linarith [excess_sup_le_add_dist i (off (Class.inf _ n oQ)) (off ‹On Tᶜ A›) oB A', mul_le_mul_of_nonneg_left (le_of_abs_le ranks) η0,
      show 0 ≤ σ * ε * exc N' A' by positivity]
  have turns : Turns k (sys (J ⊓ Q) A) (sys (φ (J ⊓ Q)) (φ A)) := ⟨_, _, _, kθ, Op.isPacking_graph.2 θ⁻¹.isUnit, rfl, rfl⟩
  have e : raw k (φ (J ⊓ Q)) (φ A) M Λ = σ * (exc N A * rk Q) * (Y * M).hull k Λ := by
    have z := abs_nonpos_iff.1 ((h.hull m l).trans (by simp))
    have forth (Y : Ω.Sub Unit) : turn θ.1.graph (φ Y) = Y := by ext; simp [φ, Op.mem_turn_graph, ← Op.mul_apply]
    have turns' : Turns k (sys (φ (J ⊓ Q)) (φ A)) (sys (J ⊓ Q) A) := ⟨_, _, _, kΘ, packing, rfl, by rw [forth, forth]⟩
    have s : sys (J ⊓ Q) A = sys J A * sys Q ⊥ := by rw [sys_mul oJ (by sites) (by sites) (by sites), sup_bot_eq]
    rw [raw_eq_exc_mul_hull h.const m l] at z
    rw [raw_eq_exc_mul_hull const m l, ((turns.mul_right M).hull_le l).antisymm ((turns'.mul_right M).hull_le l), s, mul_right_comm,
      hull_mul_const r (source_mem_mul (by obtain ⟨g, e, -⟩ := exists_perm J A; exact e ▸ k.perm_mem g h.const) m.source)
      (over_const q (by rintro rfl; simp at q0)) l, φ.excess_hom_eq, SysEmbedding.excess_inf_eq_mul_rk (by sites) (by sites)]
    linear_combination rk Q * z
  have ⟨h0, h1⟩ := hull_mem (y.mul m) l
  grw [abs_sub_le _ (raw k (φ (J ⊓ Q)) (φ A) M Λ), abs_raw_sub_le_mul_dist const m l, dist_comm, near', e, ← sub_mul, ← mul_sub, abs_mul, abs_mul, ranks,
    abs_of_nonneg σ0, abs_of_nonneg h0, h1]
  linarith [show 0 ≤ η * ε * Λ * exc N' A' by positivity]

end RankTwoForms.Same.Twist.Solve
