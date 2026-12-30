import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.ThinLayers
import Gln.GaussianModel.Foundations.CurveSquare.Curve.Factor
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass Frame)
open Sheaf Places Graphs
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c]
  {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {ψ φ χ : Z → ℝ} {ε : ℝ}
variable (f : Frame c) {n : ℕ} {U V : L.Sub (Fin (f.k + n) × ι)}

def down (U : L.Sub (Fin (f.k + n) × ι)) : L.Sub ι :=
  pack (packAlong ι f.Φ) ((U.comap ((Mat.widen (f.k.le_add_right n)).left ι)).reindex (.prodComm _ _))

def rems (ψ : Z → ℝ) (X : L.Sub ι) (n : ℕ) : L.Sub ι := down f (c.σ.Γ (f.k + n) (sheaf X) ⊔ (c.K _ ψ).left ι)

def reduce (ψ : Z → ℝ) (X : L.Sub ι) : L.Sub ι := limUnder atTop (rems f ψ X)

abbrev Off : Class L := c.Alg ⊓ On f.sitesᶜ

abbrev Good : Class L := Off f ⊓ Bdl

theorem down_inf : down f (U ⊓ V) = down f U ⊓ down f V := by simp only [down, Lin.Sub.comap_inf, reindex_inf, (f.packing.along ι).pack_inf]

theorem down_mono (l : U ≤ V) : down f U ≤ down f V := by rw [← inf_eq_left, ← down_inf, inf_eq_left.2 l]

theorem down_K : down f ((c.K (f.k + n) φ).left ι) = (f.K φ).pow ι := by
  rw [down, ← left_comap, c.comap_widen_K, Frame.K, ← f.packing.pack_right]; congr 1; ext; simp

theorem le_down (o : On f.sitesᶜ X) : X ≤ down f (X.right (Fin (f.k + n))) := by
  refine (f.packing.pack_left (f.indep (On.mono o f.sub_S))).ge.trans (pack_mono fun x m => right_le_comap (X := X) _ ?_)
  simpa using m

theorem down_comap (g : Mat κ ι) : down f (U.comap (g.right _)) = (down f U).comap g := by
  rw [down, down, ← f.packing.pack_comap]; congr 1; ext x
  simp only [mem_reindex, Lin.Sub.mem_comap]; congr! 1; ext ⟨a, i⟩
  by_cases h : a.1 < f.k <;> simp [h, ← Pi.zero_def]

theorem rk_down (o : On f.Sᶜ U) : f.k * rk (down f U) = rk (U.comap ((Mat.widen (f.k.le_add_right n)).left ι)) := by
  rw [down, f.packing.rk_packAlong (f.indep (by in_class)), rk_reindex, Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']

theorem mul_exc_down_le (u : On f.Sᶜ U) (v : On f.Sᶜ V) : f.k * exc (down f U) (down f V) ≤ exc U V := by
  rw [excess_eq_rank_sub_rank_inf₂, ← down_inf, mul_sub, rk_down f u, rk_down f (Class.inf _ u v), Lin.Sub.comap_inf, ← excess_eq_rank_sub_rank_inf₂]; exact excess_comap_le₄ ..

theorem Good.dom {f : Frame c} (h : Good f X) : c.σ.Dom (sheaf X) := c.σ.dom_sheaf (c.reg_of_alg h.1.1) (On.mono h.1.2 f.sub_σ)

theorem Good.off {f : Frame c} (h : Good f X) (k) : On f.Sᶜ (c.σ.Γ k (sheaf X)) :=
  On.mono (c.σ.on_Γ (lies_sheaf h.1.2)) (Set.union_subset f.disjoint.subset_compl_left f.sub_S)

theorem remainders_mono : Monotone (rems f ψ X) := fun m n l => pack_mono <| Lin.Sub.comap_mono _ <| by
  have k := Nat.add_le_add_left l f.k
  have : c.σ.Γ _ (sheaf X) ⊔ (c.K _ ψ).left ι ≤ (c.σ.Γ _ (sheaf X) ⊔ (c.K _ ψ).left ι).comap ((Mat.widen k).left ι) := by
    rw [← c.σ.comap_widen k, ← c.comap_widen_K k, left_comap]; exact sup_le (Lin.Sub.comap_mono _ le_sup_left) (Lin.Sub.comap_mono _ le_sup_right)
  refine (Lin.Sub.comap_mono _ this).trans_eq ?_
  rw [← Mat.widen_comp (f.k.le_add_right m) k]; ext; simp [-Mat.widen_app]

theorem tendsto_remainders : Tendsto (rems f ψ X) atTop (𝓝 (reduce f ψ X)) := tendsto_nhds_limUnder (GaussianFoundations.Flag.exists_tendsto (.inl (remainders_mono f)))

theorem reduce_le_comap {Y : L.Sub κ} {g : Mat ι κ} (x : Good f X) (y : Good f Y) (l : X ≤ Y.comap g) : reduce f ψ X ≤ (reduce f ψ Y).comap g := by
  refine le_of_tendsto_of_tendsto' (tendsto_remainders f) (((continuous_comap g).tendsto _).comp (tendsto_remainders f)) fun n => ?_
  rw [Function.comp, rems, rems, ← down_comap]
  refine down_mono f (sup_le (.trans ?_ (Lin.Sub.comap_mono _ le_sup_left)) ((left_le_comap _ g).trans (Lin.Sub.comap_mono _ le_sup_right)))
  rw [← c.σ.Γ_comap _ _ (Good.dom y), ← sheaf_comap _ y.2]
  exact c.σ.Γ_mono (Good.dom x) (Good.dom ((Good f).comap y)) (sheaf_mono (Class.comap _ y.2) l)

theorem perm_reduce {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) : perm g (reduce f ψ X) = reduce f ψ (perm g X) := by
  have k s (m : s ∈ c.σ.sites) := h s (.inl m)
  refine tendsto_nhds_unique (((perm g).continuous.tendsto _).comp (tendsto_remainders f)) ((tendsto_remainders f).congr fun n => ?_)
  simp [rems, down, On.fixed f.on fun s m => h s (.inr m), On.fixed (c.on_K _ ψ) k, ← c.σ.Γ_move _ _ k]

theorem le_reduce (k : c.C X) (o : On f.sitesᶜ X) : X ≤ reduce f ψ X := ge_of_tendsto' (tendsto_remainders f) fun _ =>
  (le_down f o).trans (down_mono f (le_sup_of_le_left (c.σ.Γ_const _ k (On.mono o f.sub_σ)).ge))

variable (p : IsProfile ψ) (m : mass ψ = f.k)
include p m

theorem rk_ideal (q : IsProfile φ) (l : φ ≤ ψ) (n) : rk (c.K (f.k + n) φ) = f.k + n - mass φ := by
  rw [c.rk_K q, Nat.cast_add]; exact max_eq_left (sub_nonneg.2 (le_add_of_le_of_nonneg (m ▸ Rules.mass_mono q p l) n.cast_nonneg))

theorem rk_frame_K (q : IsProfile φ) (l : φ ≤ ψ) : f.k * rk (f.K φ) = f.k - mass φ := by
  rw [Frame.K, f.packing.rk_pack (f.indep (f.off (c.on_K ..))), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']; simpa using rk_ideal f p m q l 0

theorem rk_down_of_le (o : On f.Sᶜ U) (l : (c.K _ ψ).left ι ≤ U) : f.k * rk (down f U) = rk U - n * Nat.card ι := by
  have w := f.k.le_add_right n
  have r := c.σ.rk_T f.pos.le (Nat.cast_le.2 w)
  have top : c.K _ ψ ⊔ c.σ.T (f.k + n) f.k = ⊤ := eq_of_le_of_rk_le le_top <| by
    have := rk_sup_add_inf (c.K _ ψ) (c.σ.T (f.k + n) f.k)
    rw [c.rk_K_inf_T p (Nat.cast_le.2 w), rk_ideal f p m p le_rfl, r, ← mass, m] at this
    simp at this ⊢; linarith
  have : (c.σ.T _ f.k).left ι ⊔ U = ⊤ := top_unique (by grw [← l, ← left_sup, sup_comm, top, left_top])
  rw [rk_down f o, rk_comap, ← left_top, ← left_map, ← c.σ.T_nat w, exc, this]; simp; ring

theorem rk_le_reduce (x : Good f X) : rk X ≤ rk (reduce f ψ X) := by
  have t := (((continuous_rk.tendsto _).comp (tendsto_remainders (ψ := ψ) (X := X) f)).const_mul (f.k : ℝ)).add
    ((tendsto_H1 (bot_le (a := sheaf X))).comp tendsto_natCast_atTop_atTop)
  refine le_of_mul_le_mul_left ((ge_of_tendsto' t fun n => ?_).trans_eq (add_zero _)) f.pos
  have k := c.σ.const_Γ (f.k + n) (sheaf X)
  obtain ⟨y, fine, d⟩ := ((Curve.fine (c := c)).and (c.eventually_dom (c.alg_of_const k))).exists
  have h := c.σ.vanLaws.lenMod_le (Good.dom x) (fine.regular p) (f.k + n)
  have e := y.emb.exc_apply_apply d (Class.left (κ := ι) _ (fine.dom_K p _))
  rw [y.emb.map_left (fine.dom_K p _), fine.apply_K p, y.map_const k] at e
  rw [e, lenMod_sheaf (y.ae_graph_nonneg p) x.2, fine.integral_graph p.2.1, ← mass, m, exc, rk_left, rk_ideal f p m p le_rfl, m] at h
  simp only [Function.comp, rems]
  rw [rk_down_of_le f p m (Class.sup _ (Good.off x _) (Class.left _ (f.off (c.on_K ..)))) le_sup_right]
  simp at h; linarith

omit p m in
theorem sections_layer (x : Good f X) (pos : 0 < ε) : ∃ δ > 0, ∀ ⦃σ φ χ⦄, Layer ψ δ σ φ χ → ∀ k,
    exc (c.σ.Γ k (sheaf X) ⊓ (c.K k φ).left ι) ((c.K k χ).left ι ⊔ (c.tr σ X).right _) ≤ ε * mass (χ - φ) := by
  obtain ⟨δ, p, h⟩ := c.exists_drift_le x.1.1 pos
  refine ⟨δ / 2, half_pos p, fun σ φ χ l k => ?_⟩
  have thin := l.thin.shift σ⁻¹
  rw [mul_inv_cancel] at thin
  have n := c.σ.const_Γ k (sheaf X); have a := c.alg_tr σ x.1.1
  obtain ⟨y, fine, d, d', e⟩ := ((Curve.fine (c := c)).and <| (c.eventually_dom (c.alg_of_const n)).and <| (c.eventually_dom a).and <|
    c.eventually_smul (c.excMod_graph_le x.1.1 x.1.1 thin.1 fun z q =>
      h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [thin.3 q.ne']) _ (by linarith [thin.2 z]))).exists
  have u := fine.dom_K l.left k; have v := fine.dom_K l.right k; have r := fine.regular l.thin.1
  replace e : excMod (y.graph (χ - φ)) X (y (c.tr σ X)) ≤ ε * mass (Z.shift σ⁻¹ (χ - φ)) := by
    have := fine.graph_shift σ (Z.shift σ⁻¹ (χ - φ))
    rw [Flow.shift_shift, inv_mul_cancel, Flow.shift_one] at this
    rw [← excMod_congr this]; exact e σ
  rw [Rules.mass_shift, excMod_eq r.integrable r.nonneg x.2 (c.C.bundle_of_constant (y.const _)), y.graph_sub] at e
  rw [← y.emb.exc_apply_apply (Class.inf _ d (Class.left _ u)) (Class.sup _ (Class.left _ v) (Class.right _ d')), y.emb.map_inf d (Class.left _ u),
    y.emb.map_sup (Class.left _ v) (Class.right _ d'), y.emb.map_left u, y.emb.map_left v, y.emb.map_right d', fine.apply_K l.left, fine.apply_K l.right,
    y.map_const n]
  exact (c.σ.vanLaws.layer (Good.dom x) (y.const _) (y.on (c.on_tr _ (On.mono x.1.2 f.sub_σ))) (fine.regular l.left) (fine.regular l.right)
    (.of_forall (y.graph_mono l.left_le)) k).trans e

theorem down_sup (q : IsProfile φ) (l : φ ≤ ψ) (o : On f.sitesᶜ X) : down f ((c.K (f.k + n) φ).left ι ⊔ X.right _) = X ⊔ (f.K φ).pow ι := by
  refine (eq_of_le_of_rk_le (sup_le ((le_down f o).trans (down_mono f le_sup_right)) ((down_K f).ge.trans (down_mono f le_sup_left)))
    (le_of_mul_le_mul_left (le_of_eq ?_) f.pos)).symm
  rw [rk_down_of_le f p m (Class.sup _ (Class.left _ (f.off (c.on_K ..))) (Class.right _ (On.mono o f.sub_S)))
    (le_sup_of_le_left (left_mono (c.K_anti q p l _))), rk_left_sup_right (On.indep_compl (c.on_K ..) (On.mono o f.sub_σ)),
    rk_sup_pow (Q := f.K φ) (On.indep_compl (f.on_pack (c.on_K ..)) o).symm, rk_ideal f p m q l]
  simp only [Nat.card_fin, Nat.cast_add]; linear_combination (rk X - Nat.card ι) * rk_frame_K f p m q l

theorem reduce_layer (x : Good f X) (pos : 0 < ε) : ∃ δ > 0, ∀ ⦃σ φ χ⦄, Layer ψ δ σ φ χ →
    exc (reduce f ψ X ⊓ (f.K φ).pow ι) (c.tr σ X ⊔ (f.K χ).pow ι) ≤ ε * mass (χ - φ) := by
  refine (sections_layer (ψ := ψ) f x (mul_pos f.pos pos)).imp fun δ h => ⟨h.1, fun σ φ χ l => ?_⟩
  have co : Continuous fun J : L.Sub ι => exc (J ⊓ (f.K φ).pow ι) (c.tr σ X ⊔ (f.K χ).pow ι) := by fun_prop
  refine le_of_tendsto' ((co.tendsto _).comp (tendsto_remainders f)) fun n => le_of_mul_le_mul_left ?_ f.pos
  have o : On f.sitesᶜ (c.tr σ X) := c.on_tr _ x.1.2
  have := On.mono o f.sub_S; have := Good.off x (f.k + n); have off (φ) := f.off (c.on_K (f.k + n) φ)
  rw [Function.comp, rems, ← down_sup (n := n) f p m l.right l.le o, ← down_K (n := n), ← down_inf, ← mul_assoc]
  refine (mul_exc_down_le f (by in_class) (by in_class)).trans (.trans ?_ (h.2 l (f.k + n)))
  rw [sup_comm, sup_inf_assoc_of_le _ (left_mono (c.K_anti l.left p l.le' _))]
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_left (left_mono (c.K_anti l.right p l.le _))), zero_add]

end FormsAsCovers.Period.Pieces
