import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MinimalCohomology

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Frame

theorem quotRank_inf_triangle {α : Type} [Lattice α] [OrderBot α] [RankLattice α] (w a b c : α) : exc (w ⊓ a) c ≤ exc (w ⊓ a) b + exc (w ⊓ b) c :=
  (excess_triangle₄ _ (w ⊓ b) c).trans (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ _ b, ← inf_inf_distrib_left, inf_assoc])

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P K E : Type} [MulAction G P] [Finite K] {R : Set Site} {N Y : Ω.Sub Unit}
  {r ε : ℝ}

theorem exists_missing {C} {Y : K → Ω.Sub Unit} (c : R.Countable) (o : On Rᶜ C) (n : On Rᶜ N) (y : ∀ k, On Rᶜ (Y k)) (l : C ≤ N) (lo : rk C ≤ r)
    (hi : r ≤ rk N) (h : ∀ k, C ⊓ Y k = ⊥ ∧ r ≤ exc N (Y k)) : ∃ X, On Rᶜ X ∧ C ≤ X ∧ X ≤ N ∧ rk X = r ∧ ∀ k, X ⊓ Y k = ⊥ := by
  obtain ⟨X, -, a, b, e, d⟩ := rich_top.exists_general_between (Y := Y) (fun _ => auxiliaryOperator_top) trivial trivial l lo hi
  have z (k) : X ⊓ Y k = ⊥ := (d k).elim (fun m => by have := (h k).1; order) fun m => rk_eq_zero.1 <| le_antisymm (by
    have := rk_mono (sup_le m le_sup_left); have := (h k).2; rw [exc] at this; linarith [rk_sup_add_inf X (Y k), congrArg rk (sup_comm X (Y k))]) (rk_nonneg _)
  obtain ⟨g, f, o⟩ := exists_perm_off_family (X := Sum.elim Y ![C, N]) c (by simp [Fin.forall_fin_two, *]) fun _ : Unit => X
  exact ⟨_, o (), (f (.inr 0)).ge.trans ((perm g).mono a), ((perm g).mono b).trans_eq (f (.inr 1)), by simpa, fun k => by
    simpa [show perm g (Y k) = Y k from f (.inl k)] using congrArg (perm g ·) (z k)⟩

def Pure (T : Frame Ω G P) (W N : Ω.Sub Unit) : Prop := ∀ β ≠ 0, W ⊓ ⨅ x, N ⊔ T.K x β ≤ N

variable {S : Variety Ω G P} {W B : K → Ω.Sub Unit}

theorem exists_section {T L : Frame Ω G P} {α} (f : S.Fits L α) (c : R.Countable) (d : Disjoint R L.sites) (t : T.sites ⊆ R)
    (pure : ∀ k, Pure T (W k) (B k)) (y : On Rᶜ Y) (big : L.unit * α.area ≤ exc L.space Y) (e : 0 < ε) :
    ∃ X, On Rᶜ X ∧ X ≤ L.space ∧ rk X = L.unit * α.area ∧ X ⊓ Y = ⊥ ∧ ∀ k, On R (B k) → exc (W k ⊓ X ⊓ (B k ⊔ T.D L α)) (B k) ≤ ε := by
  obtain ⟨δ, near, δ₀ : 0 < δ⟩ := ((((α.tendsto_area_lower.const_mul L.unit).eventually_const_lt (sub_lt_self _ (half_pos e))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨β, i, z⟩ := ((α.thin_inGraphs δ₀).and Cell.thin_ne_zero).exists
  obtain ⟨s, small⟩ := (eventually_all.2 fun k => (((continuous_excess₃ (continuous_const.inf continuous_id) continuous_const).tendsto' _ 0
    (excess_eq_zero₂.2 (pure k β z))).comp (tendsto_finsetInf fun x => B k ⊔ T.K x β)).eventually_le_const (half_pos e)).exists
  have le := mul_le_mul_of_nonneg_left (Cell.area_mono (α.inside_lower δ₀).le) L.unit_pos.le
  have o := On.compl L.on_space d; have hi := big.trans (excess_le_rk₂ ..)
  obtain ⟨C, oC, -, l, r, m⟩ := exists_missing (C := ⊥) (Y := Option.elim' Y fun x : s => L.K x (α.lower δ)) c (by simp) o
    (Option.forall.2 ⟨y, fun _ => On.compl (L.on_K ..) d⟩) bot_le (rk_bot.trans_le (mul_nonneg L.unit_pos.le (Cell.area_nonneg _))) (le.trans hi)
    (Option.forall.2 ⟨⟨by simp, le.trans big⟩, fun _ => ⟨by simp, (S.exc_K (f.lower δ) _).ge⟩⟩)
  obtain ⟨X, oX, a, b, q, n⟩ := exists_missing (Y := fun _ : Unit => Y) c oC o (fun _ => y) l (r.trans_le le) hi fun _ => ⟨m none, big⟩
  refine ⟨X, oX, b, q, n (), fun k oB => ?_⟩
  have : C ⊓ (B k ⊔ T.D L α) ≤ s.inf fun x => B k ⊔ T.K x β := Finset.le_inf fun x h => by
    have u : On R (B k ⊔ T.K x β) := Class.sup _ oB (On.mono (T.on_K ..) t)
    have v := inf_sup_pow (On.indep_compl u oC).symm (On.indep u (L.on_K x (α.lower δ)) d).symm
    rw [Lin.Sub.pow_unit, show C ⊓ L.K x _ = ⊥ from m (some ⟨x, h⟩), bot_sup_eq] at v
    rw [v]; grw [T.D_le_box L x i]; unfold Frame.box; order
  have h := excess_inf_right_le X C (W k ⊓ (B k ⊔ T.D L α))
  rw [excess_of_ge₂ a, inf_left_comm X, inf_left_comm C, ← inf_assoc] at h
  grw [excess_triangle₄ _ (W k ⊓ (C ⊓ (B k ⊔ T.D L α))), h, this]
  have := small k; dsimp at this; linarith

theorem exists_product {T L : E → Frame Ω G P} {α : E → Cell G} (s : Finset E) (d : Pairwise fun a b => Disjoint (L a).sites (L b).sites) (c : R.Countable)
    (h : ∀ e ∈ s, S.Fits (L e) (α e) ∧ Disjoint R (L e).sites ∧ (T e).sites ⊆ R ∧ ∀ k, Pure (T e) (W k) (B k)) (y : On Rᶜ Y)
    (oB : ∀ k, On (R ∪ ⋃ e ∈ s, (L e).sites) (B k)) (one : Y = ⊥ ∨ #s = 1) (big : ∏ e ∈ s, (L e).unit * (α e).area ≤ exc (s.inf fun e => (L e).space) Y) (p : 0 < ε) :
    ∃ X, On Rᶜ X ∧ X ≤ s.inf (fun e => (L e).space) ∧ rk X = ∏ e ∈ s, (L e).unit * (α e).area ∧ X ⊓ Y = ⊥ ∧
      ∀ e ∈ s, ∀ k, On (L e).sitesᶜ (B k) → exc (W k ⊓ X ⊓ (B k ⊔ (T e).D (L e) (α e))) (B k) ≤ ε := by
  obtain rfl | one := one
  swap
  · obtain ⟨e, rfl⟩ := card_eq_one.1 one
    obtain ⟨f, d, t, k⟩ := h e (by simp)
    obtain ⟨X, a, b, r, z, k⟩ := exists_section f c d t k y (by simpa using big) p
    exact ⟨X, a, by simpa, by simpa, z, by simpa using fun j o => k j (by sites [show On (R ∪ (L e).sites) (B j) by simpa using oB j])⟩
  obtain ⟨Q, apart, q⟩ := exists_pairwise_disjoint (p := fun (e : s) Q => Disjoint (R ∪ ⋃ e ∈ s, (L e).sites) Q ∧ Q.Countable ∧ ∃ X, On ((L e).sites ∪ Q) X ∧
      X ≤ (L e).space ∧ rk X = (L e).unit * (α e).area ∧ ∀ k, On (L e).sitesᶜ (B k) → exc (W k ⊓ X ⊓ (B k ⊔ (T e).D (L e) (α e))) (B k) ≤ ε) fun e A cA => by
    obtain ⟨f, d, t, k⟩ := h e e.2
    have cZ := s.countable_toSet.biUnion fun e _ => (L e).countable
    simp only [mem_coe] at cZ
    generalize (⋃ e ∈ s, (L e).sites) = Z at oB cZ
    obtain ⟨X, a, b, r, -, k⟩ := exists_section (R := (A ∪ (R ∪ Z)) \ (L e).sites) (Y := ⊥) f ((cA.union (c.union cZ)).mono Set.sdiff_subset) (by sites)
      (by sites) k (by simp) ((S.exc_K f S.nonempty.some).ge.trans (excess_mono₃ le_rfl bot_le)) p
    obtain ⟨Q, l, cQ, o⟩ := On.exists_countable a
    exact ⟨Q \ (L e).sites, cQ.mono Set.sdiff_subset, by sites, by sites, cQ.mono Set.sdiff_subset, X, by sites, b, r, fun j _ => k j (by sites [oB j])⟩
  choose f cQ X o l r k using q
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at f
  refine ⟨univ.inf X, Class.finsetInf _ fun e _ => On.compl (o e) ((h e e.2).2.1.union_right (f e).1),
    Finset.le_inf fun e m => inf_le_of_le (mem_univ _) (l ⟨e, m⟩), ?_, by simp, fun e m j n => by grw [inf_le (mem_univ (⟨e, m⟩ : s))]; exact k _ j n⟩
  rw [Room.rk_inf ⟨fun e => (L e.1).countable.union (cQ e), fun a b n => ((d (by simpa using n)).union_right ((f b).2 a a.2)).union_left
    (((f a).2 b b.2).symm.union_right (apart n)), o⟩, ← prod_coe_sort s]
  simp only [r]

variable (Ω) in
structure Splitting (ρ : ℕ) (X : ℕ → Ω.Map Unit Unit) (U : Set Site) where
  Γ : ℕ → Ω.Sub Unit
  π : ℕ → Ω.Map Unit Unit
  on_Γ (c) : On U (Γ c)
  on_π (c) : (On U).HasMap (π c)
  mem (c v) : π c v ∈ Γ c
  left {c d v} : c < ρ → d < ρ → v ∈ Γ d → π c (X d v) = if c = d then v else 0

def Splitting.sum {ρ X} (s : Splitting Ω ρ X R) : Ω.Sub Unit := (range ρ).sup fun c => (X c).image (s.Γ c)

theorem Splitting.right {ρ X v} (s : Splitting Ω ρ X R) (m : v ∈ s.sum) : ∑ c ∈ range ρ, X c (s.π c v) = v := by
  have : s.sum ≤ (∑ c ∈ range ρ, X c * s.π c - 1).ker := Finset.sup_le fun d l => Lin.Map.image_le_iff.2 fun v m => by
    simpa [sub_eq_zero, apply_ite (X _), l] using sum_congr rfl fun c k => congrArg (X c) (s.left (mem_range.1 k) (mem_range.1 l) m)
  simpa [sub_eq_zero] using this m

theorem exists_splitting {X : ℕ → Ω.Map Unit Unit} {Q : Ω.Sub Unit → Prop} (c : R.Countable) (o : ∀ c, (On Rᶜ).HasMap (X c))
    (inj : ∀ c, ∀ v ∈ N, X c v = 0 → v = 0) (lo : 0 ≤ r) (ρ : ℕ) (hi : ρ * r ≤ rk N)
    (h : ∀ Y, On Rᶜ Y → Y = ⊥ ∨ 1 < ρ → r ≤ exc N Y → ∃ Γ, On Rᶜ Γ ∧ Γ ≤ N ∧ rk Γ = r ∧ Γ ⊓ Y = ⊥ ∧ Q Γ) (n : On Rᶜ N) :
    ∃ s : Splitting Ω ρ X Rᶜ, rk s.sum = ρ * r ∧ (∀ c, s.Γ c ≤ N) ∧ ∀ c < ρ, rk (s.Γ c) = r ∧ Q (s.Γ c) := by
  induction ρ with
  | zero => exact ⟨⟨⊥, 0, by simp, fun _ => .zero, by simp, by simp⟩, by simp [Splitting.sum]⟩
  | succ ρ ih =>
    push_cast at hi ⊢
    obtain ⟨s, e, le, q⟩ := ih (by linarith) fun Y y k => h Y y (k.imp_right (by omega))
    have oG : On Rᶜ s.sum := Class.finsetSup _ fun c _ => Class.relImage _ (o c) (s.on_Γ c)
    have same {Z} (l : Z ≤ N) : rk ((X ρ).image Z) = rk Z := by
      rw [← (X ρ).rk_exact Z, rk_eq_zero.2 (bot_unique fun v m => Lin.Sub.mem_bot.2 (inj ρ v (l m.1) (by simpa using m.2)) : Z ⊓ (X ρ).ker = ⊥), zero_add]
    obtain ⟨Γ, oΓ, l, rΓ, z, good⟩ := h (N ⊓ (X ρ).preimage s.sum) (Class.inf _ n (Class.relPreimage _ (o ρ) oG))
      (ρ.eq_zero_or_pos.imp (by rintro rfl; exact bot_unique fun v m => Lin.Sub.mem_bot.2 (inj 0 v m.1 (by simpa [Splitting.sum] using m.2))) (by omega))
      (by rw [excess_of_ge₂ inf_le_left, ← same inf_le_left]; linarith [rk_mono (Lin.Map.image_le_iff.2 (inf_le_right : N ⊓ (X ρ).preimage s.sum ≤ _))])
    let Z : Ω.Sub (Unit ⊕ Unit) := Γ.comap .snd ⊓ (Lin.Map.copair 1 (-X ρ)).preimage s.sum
    have rel {u v} : Z.Rel u v ↔ v ∈ Γ ∧ u - X ρ v ∈ s.sum := by simp [Z, Lin.Sub.Rel, sub_eq_add_neg]
    have oZ : On Rᶜ Z := Class.inf _ (Class.comap _ oΓ) (Class.relPreimage _ (Class.HasMap.copair .one (o ρ).neg) oG)
    obtain ⟨π, oπ, ext, mem⟩ : ∃ π : Ω.Map Unit Unit, (On Rᶜ).HasMap π ∧ Z ≤ π.graph ∧ π.range = Z.map .snd := by
      obtain ⟨π, -, a, b⟩ := rich_top.exists_extension (R := Z) trivial (bot_unique fun v m =>
        have k := rel.1 (mem_comap_inr.1 m); z.le ⟨k.1, l k.1, by simpa using k.2⟩)
      obtain ⟨g, f, k⟩ := exists_perm_off c oZ π.graph
      exact ⟨(perm g).onMap π, by rwa [← show ((perm g).onMap π).graph = perm g π.graph by simp] at k,
        by simpa [f] using (perm g).mono a, by simpa [f] using congrArg (perm g ·) b⟩
    have val {u v} (a : v ∈ Γ) (b : u - X ρ v ∈ s.sum) : π u = v := Lin.Map.rel_graph.1 (ext (rel.2 ⟨a, b⟩))
    refine ⟨⟨update s.Γ ρ Γ, update (s.π · * (1 - X ρ * π)) ρ π, fun c => ?_, fun c => ?_, fun c v => ?_, fun {c d v} a b m => ?_⟩, ?_, by grind, by grind⟩
    · rw [update_apply]; split; exacts [oΓ, s.on_Γ c]
    · rw [update_apply]; split; exacts [oπ, (s.on_π c).comp (.sub .one ((o ρ).comp oπ))]
    · simp only [update_apply]; split
      exacts [let ⟨_, k⟩ := mem_map_snd.1 (mem.le (by simp : π v ∈ π.range)); (rel.1 k).1, s.mem ..]
    · obtain rfl | ne := eq_or_ne d ρ
      · have := val (u := X d v) (v := v) (by simpa using m) (by simp)
        by_cases k : c = d <;> simp [k, this]
      rw [update_of_ne ne] at m
      have := val (u := X d v) (zero_mem _) (by
        rw [map_zero, sub_zero]; exact le_sup (f := fun c => (X c).image (s.Γ c)) (mem_range.2 (by omega : d < ρ)) (Lin.Map.mem_image.2 ⟨v, m, rfl⟩))
      by_cases k : c = ρ
      exacts [by simp [k, this, ne.symm], by simpa [k, this] using s.left (c := c) (by omega) (by omega) m]
    have k : (X ρ).image Γ ⊓ s.sum = ⊥ := by rw [← Lin.Map.image_inf_preimage, ← inf_of_le_left l, inf_assoc, z, Lin.Map.image_bot]
    have t := rk_sup_add_inf ((X ρ).image Γ) s.sum
    rw [k, rk_bot, same l] at t
    simp only [Splitting.sum, range_add_one, sup_insert, update_self] at t e ⊢
    rw [sup_congr rfl fun c m => by rw [update_of_ne (mem_range.1 m).ne]]; linarith

end SteinbergForms.Scalar
