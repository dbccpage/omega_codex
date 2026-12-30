import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.VanishingJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.NearlySpanned
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {α φ : Z → ℝ} {δ ε : ℝ} {S : Set Site}

theorem exists_larger (p : IsProfile φ) (k : Continuous φ) (e : 0 < ε) {C : Set Z} (closed : IsClosed C) (d : Disjoint (tsupport φ) C) :
    ∃ ψ, Within φ ψ ∧ IsOpenProfile ψ ∧ mass ψ ≤ mass φ + ε ∧ ∀ σ ∈ C, ψ σ = 0 := by
  obtain ⟨f, one, zero, c, l⟩ := exists_continuous_one_zero_of_isCompact p.3 closed d
  have q : IsProfile f := ⟨(l · |>.1), f.continuous.integrable_of_hasCompactSupport c, c⟩
  obtain ⟨t, z, small⟩ := exists_pos_mul_lt e (mass f)
  exact ⟨φ + t • ⇑f, ⟨p, k, fun σ m => by simpa [one m]⟩, .of_continuous (p.add (q.smul z.le)) (by fun_prop), by rw [mass_add p (q.smul z.le), mass_smul]; linarith,
    fun σ m => by simp [zero m, image_eq_zero_of_notMem_tsupport (d.notMem_of_mem_right m)]⟩

variable [Sheaves L] [Places L] [RegularDivisors L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c]

theorem HasTriangle.exists_pad {F : Factor c.square} (tri : HasTriangle F) (diag : c.square.Diagonal δ α) (le : mass α ≤ F.width) {X : L.Sub Unit} (Y : L.Sub Unit) (x : c.Alg X)
    (off : On F.sitesᶜ X) (s : S.Countable) (e : 0 < ε) : letI m := 1 - rk (F.K α)
    ∃ U V D z q r, U.Countable ∧ Disjoint S U ∧ 0 < r ∧ (c.C V ∧ c.C D ∧ c.C q) ∧ c.Alg z ∧ Thick F.sites U m r (ε * (m * r)) V D (F.K α) z ∧ q ≤ V ∧ On (F.sites ∪ U) q ∧
      rk q = m * r ∧ (F.K α ⊔ z ⊔ D) ⊓ q = ⊥ ∧ (F.Γ X ⊔ D) ⊓ z ≤ F.Γ X ∧
      exc (F.Γ X ⊓ V) (Y ⊔ (F.K α ⊔ z ⊔ D)) ≤ r * ((ε + rk X) * m - exc (F.Γ X) (F.K α) + exc (F.Γ X) (Y ⊔ F.K α)) := by
  have γ := half_pos (mul_pos e diag.mass_pos)
  have hm : F.width * (1 - rk (F.K α)) = mass α := by simp [mul_sub, F.rk_K diag.thin.1, le]
  obtain ⟨ψ, w, o, light, -⟩ := exists_larger diag.thin.1 diag.continuous γ isClosed_empty (Set.disjoint_empty _)
  obtain ⟨η, t, z⟩ := ((eventually_triangle c w o).and self_mem_nhdsWithin).exists
  replace tri := tri t w.profile w.continuous pullback_one.ge diag.mass_pos le
  obtain ⟨β, thin, b⟩ := ((c.square.eventually_diagonal z).and (c.square.eventually_diagonal γ)).exists
  obtain ⟨⟨R, r, oX⟩, R', r', oY⟩ := And.intro (exists_on X) (exists_on Y)
  obtain ⟨G, wide, d⟩ := c.square.exists_factor ((F.countable.union s).union (r.union r')) (mass ψ + mass β)
  obtain ⟨⟨d, dS⟩, dX, dY⟩ : (Disjoint F.sites G.sites ∧ Disjoint S G.sites) ∧ Disjoint R G.sites ∧ Disjoint R' G.sites := by simpa using d
  replace oX := On.mono oX dX.subset_compl_right; replace oY := On.mono oY dY.subset_compl_right
  have pos := diag.mass_pos.trans_le (mass_mono w.profile o.profile (w.le o)); have ρ := b.mass_pos
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, G.width * r = mass β := ⟨_, div_pos ρ G.width_pos, mul_div_cancel₀ _ G.width_pos.ne'⟩
  have cancel {a} (h : G.width * a = mass β) : a = r := mul_left_cancel₀ G.width_pos.ne' (h.trans hr.symm)
  have out {A : L.Sub Unit} (o : On G.sites A) := On.mono o d.subset_compl_left
  have meet {A B : L.Sub Unit} (a : On G.sites A) (b : On F.sites B) : rk (A ⊓ B) = rk B * rk A := by simpa using rk_meet_pow (On.indep a b d.symm)
  have jets {v} (l : mass β ≤ v) (k : v ≤ G.width) : exc (G.T v) (G.K β) = r := cancel (by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, G.rk_jets b.thin.1 l k, mul_div_cancel₀ _ G.width_pos.ne'])
  set V := G.T (mass ψ + mass β); set p := G.T (mass β); set D := F.Γ (G.K β ⊓ V); set Q := F.K α ⊔ G.K ψ ⊓ V ⊔ D
  have pV : p ≤ V := G.T_mono (by linarith)
  have rp : rk p = r := cancel (by rw [G.rk_T (by linarith), max_eq_left ρ.le])
  have oB : On G.sites (G.K β ⊓ V) := Class.inf _ (G.on_K _) (G.on_T _)
  have large {X v} (x : c.Alg X) (f : On F.sitesᶜ X) (g : On G.sitesᶜ X) (l : mass β ≤ v) (k : v ≤ G.width) : (1 - rk (F.K α)) * ((1 - rk X) * r) ≤ exc (G.T v) (F.Γ X ⊔ Q) := by
    grw [← jets l k, ← exc_sup_pow_of_indep (On.indep_compl (G.on_T _) g) (On.indep_compl (G.on_K _) g), pow_unit,
      tri G d.symm thin.thin (G.const_T _) (out (G.on_T _)) (Class.sup _ (G.alg_K β) x) (Class.sup _ (out (G.on_K _)) f) le_sup_left]
    have := F.Γ_mono (le_sup_right (a := G.K β) (b := X)); have : D ≤ F.Γ (G.K β ⊔ X) := F.Γ_mono (inf_le_left.trans le_sup_left)
    exact excess_mono₃ le_rfl (by unfold Q; order)
  have sat {X : L.Sub Unit} (g : On G.sitesᶜ X) : (F.Γ X ⊔ D) ⊓ (G.K ψ ⊓ V) ≤ F.Γ X := by
    have k : c.square.Const ((F.Γ X ⊔ D) ⊓ V) := Class.inf _ (Class.sup _ (F.const_Γ _) (F.const_Γ _)) (G.const_T _)
    have fix {A : L.Sub Unit} (a : c.square.Const A) := (c.square.eventually_dom (c.square.const_alg a)).and (c.square.val_const a)
    obtain ⟨y, ⟨a, a'⟩, ⟨u, u'⟩, v⟩ := ((fix k).and ((fix (F.const_Γ X)).and G.val_K)).exists
    obtain ⟨v, v'⟩ := v ψ o.profile
    rw [inf_comm _ V, ← inf_assoc, ← excess_eq_zero₂, ← (c.square.val y).exc_apply_apply (Class.inf _ a v) u, (c.square.val y).map_inf a v, a', u', v', excess_eq_zero₂, inf_assoc]
    have on : On G.sites (V ⊓ G.van (c.square.graph y ψ)) := Class.inf _ (G.on_T _) (G.on_van _)
    have zero : G.van (c.square.graph y ψ) ⊓ G.K β ⊓ V = ⊥ := by
      simpa [c.square.degree_graph y o.profile, G.width_pos.ne'] using G.rk_van_K (c.square.graph y ψ) b.thin.1 wide
    have eq := join_pow_inf (On.indep_compl oB g).symm (On.indep_compl on g).symm
    rw [bot_unique (a := G.K β ⊓ V ⊓ _) (by order)] at eq; simp only [pow_unit, sup_bot_eq] at eq
    conv_rhs => rw [← eq, F.Γ_inf]
    exact inf_le_inf (sup_le (F.Γ_mono le_sup_left) (F.Γ_mono le_sup_right)) ((F.Γ_const (Class.inf _ (G.const_T _) (G.const_van _)) (out on)).ge.trans (F.Γ_mono le_sup_right))
  have DV : D ≤ V := (F.Γ_mono inf_le_right).trans_eq (F.Γ_const (G.const_T _) (out (G.on_T _)))
  have thick : Thick F.sites G.sites (1 - rk (F.K α)) r (ε * ((1 - rk (F.K α)) * r)) V D (F.K α) (G.K ψ ⊓ V) := by
    refine ⟨d, G.on_T _, F.on_Γ le_sup_left (On.mono oB le_sup_right), F.on_K _, Class.inf _ (G.on_K _) (G.on_T _), DV, inf_le_right,
      by simpa [inf_comm D] using sat (Class.bot _), cancel (by simp [V, G.rk_K_T o.profile wide, ρ.le]), by ring, ?_,
      by simpa using large (Class.bot _) (Class.bot _) (Class.bot _) (by linarith) wide⟩
    have a := G.ht_K_T b.fin (by linarith) wide; have j := jets (by linarith) wide
    have h : ht (G.K β ⊓ V) ≤ (1 + ε) * mass α * r := le_of_mul_le_mul_left (by
      rw [b.comass] at a; linear_combination a + b.E_le + mass β * light - (1 + ε) * mass α * hr) G.width_pos
    have k := le_h0_bot (Class.inf _ (G.bundle_kernel_of_finite b.fin) (c.square.subbundle_of_const (G.const_T (mass ψ + mass β)))) le_rfl F.width
    rw [← F.rk_Γ _ ⟨Class.inf _ (G.reg_K _) (c.square.const_reg (G.const_T _)), out oB⟩] at k; rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at j; rw [excess_of_ge₂ DV]
    exact le_of_mul_le_mul_left (by linear_combination k + h + F.width * j - (1 + ε) * r * hm) F.width_pos
  have unit : p ⊓ Q = p ⊓ F.K α := .symm <| eq_of_le_of_rk_le (inf_le_inf_left _ (le_sup_of_le_left le_sup_left)) <| by
    have := large (Class.bot _) (Class.bot _) (Class.bot _) le_rfl (by linarith)
    rw [F.Γ_bot, bot_sup_eq, rk_bot, excess_eq_rank_sub_rank_inf₂, rp] at this; rw [meet (G.on_T _) (F.on_K _), rp]; linarith
  refine ⟨_, V, D, _, p ⊓ F.T (mass α), r, G.countable, dS, r0, ⟨G.const_T _, F.const_Γ _, Class.inf _ (G.const_T _) (F.const_T _)⟩,
    Class.inf _ (G.alg_K _) (c.alg_of_const (G.const_T _)), thick, inf_le_left.trans pV, Class.inf _ (G.on_T' le_sup_right) (F.on_T' le_sup_left), ?_,
    by rw [← inf_assoc, inf_comm Q, unit, inf_assoc, F.K_inf_T_eq_bot w.profile le le_rfl, inf_bot_eq], sat oX, ?_⟩
  · rw [meet (G.on_T _) (F.on_T _), rp, mul_left_cancel₀ F.width_pos.ne' (((F.rk_T le).trans (max_eq_left diag.mass_pos.le)).trans hm.symm)]
  have oK := On.mono (F.on_K α) d.subset_compl_right
  have a := exc_inf_pow_of_indep (P := p) (On.indep_compl (G.on_T (mass β)) (Class.inf _ (F.on_Γ d.subset_compl_right oX) (Class.sup _ oY oK))).symm (On.indep_compl (G.on_T _) oK).symm
  rw [pow_unit, rp, excess_eq_rank_sub_rank_inf₂, inf_assoc _ p, ← unit, ← inf_assoc, ← excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ _ (F.K α), inf_assoc _ _ (F.K α), inf_of_le_right (le_sup_right (a := Y))] at a
  have h := large x off oX (by linarith) wide; have k : exc V Q ≤ _ := thick.le
  have KQ : F.K α ≤ Q := le_sup_of_le_left le_sup_left
  change exc _ (Y ⊔ Q) ≤ _; change _ ≤ exc V _ at h
  clear_value Q V p
  clear * - a h k KQ pV
  grw [excess_mono₃ le_rfl (show F.Γ X ⊓ (Y ⊔ F.K α) ⊓ p ⊔ Q ≤ Y ⊔ Q by order), excess_eq_rank_sub_rank_inf₂ (F.Γ X), excess_eq_rank_sub_rank_inf₂ (F.Γ X)]
  grw [excess_mono₃ le_rfl (show F.Γ X ⊓ V ⊔ Q ≤ F.Γ X ⊔ Q by order)] at h
  simp only [exc] at a h k ⊢
  linarith [rk_mono (show V ⊔ (F.Γ X ⊓ V ⊔ Q) ≤ V ⊔ Q by order), rk_mono (show F.Γ X ⊓ V ⊔ (F.Γ X ⊓ (Y ⊔ F.K α) ⊓ p ⊔ Q) ≤ F.Γ X ⊓ V ⊔ Q by order)]

end FormsAsCovers.Summit.Prime
