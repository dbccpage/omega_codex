import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.InvariantSubspaces
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Tuples.Stable FormsAsCovers.Labels Lin.Sub Finset Filter Topology
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)

variable {L : Lin} [Tensor L] [Complete L] [Products L] (k₀ : SubField L) [Exact k₀] {R S T : Set Site} {r ε : ℝ} {p q : Op L} {Γ : AddSubgroup (Op L)}

theorem exists_generic_const (κ : Type) [Fintype κ] [Nonempty κ] (cR : R.Countable) (pos : 0 < ε) : ∃ c : κ → Op L, (∀ i, k₀ (c i).graph) ∧ Lies Rᶜ c ∧
    ∀ {ι : Type} [Fintype ι] (a : κ → ι → ι → Op L), (∀ k m i, Lies R (a k m i)) → ∃ X Y : L.Sub ι, (∀ k, ∀ x ∈ X, matMap (a k) x ∈ Y) ∧
      rk (Op.null fun m i => ∑ k, a k m i * c k) + rk Y ≤ rk X + ε * Fintype.card ι := by
  classical
  obtain ⟨G, const, o, r, H⟩ := Maass.exists_hall_matrix κ (Exact.rich k₀) cR zero_le_one (Nat.one_le_cast.2 Nat.card_pos) pos
  obtain ⟨c, mem, l, rfl⟩ : ∃ c : κ → Op L, (∀ i, k₀ (c i).graph) ∧ Lies Rᶜ c ∧ column c = G := by
    obtain ⟨G, rfl⟩ := k₀.exists_incl const
    obtain ⟨c, l, rfl⟩ := exists_column cR (k₀.incl.on_iff.1 o) ((k₀.incl.rk_eq G).symm.trans r)
    exact ⟨(up k₀.incl <| c ·), fun i => by rw [graph_ofFEmb]; exact k₀.incl_mem _, lies_pi.2 fun i => (up _).lies_iff.2 (l.apply i), by simp [column]⟩
  refine ⟨c, mem, l, fun {ι} _ a h => ?_⟩
  let Φ := matMap fun m (p : ι × κ) => a p.2 m p.1
  let T := matMap fun m i => ∑ k, a k m i * c k
  obtain ⟨X, -, -, -, b⟩ := H (X := (⊤ : L.Sub ι)) (J := Φ.ker) ⟨R, Class.top _, o⟩
    ⟨R, by rw [ker_matMap]; exact Op.null_mem fun _ _ => Op.lies_iff.1 (h ..), o⟩
  refine ⟨X, Φ.image (X.left κ), fun k x m => Lin.Map.mem_image.2 ⟨fun p => if p.2 = k then x p.1 else 0, mem_left.2 fun l => ?_, ?_⟩, ?_⟩
  · by_cases e : l = k <;> simp [e, m]
  · ext m; simp [Φ, Fintype.sum_prod_type, apply_ite]
  have le : Φ.image (tens ⊤ (column c)) ≤ T.range := Lin.Map.image_le_iff.2 fun v m => by
    choose x e using fun i => mem_column.1 ((mem_tens.1 m).2 i)
    exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨x, trivial, by ext m; simp [T, Φ, Fintype.sum_prod_type, e]⟩)
  have := rk_mono le; have := T.rk_ker_add_range
  rw [← Φ.rk_image, ← Φ.rk_image, rk_top] at b
  rw [← ker_matMap, ← Nat.card_eq_fintype_card]; linarith

theorem exists_greatest (A : Set (Op L)) (Y : L.Sub Unit) : ∃ Z, ∀ X, X ≤ Z ↔ ∀ a ∈ A, img a X ≤ Y := by
  have s : Maass.Supermodular (fun X => ∀ a ∈ A, X ≤ pre a Y) rk :=
    ⟨⟨⊥, by simp⟩, fun x y a m => sup_le (x a m) (y a m), fun x _ a m => inf_le_left.trans (x a m), fun _ _ => (rk_sup_add_inf ..).ge,
      fun c => IsClosed.and (by simp only [Set.ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_Iic)
        (isClosed_le continuous_const continuous_rk), 1, fun _ _ => rk_le_one _⟩
  obtain ⟨Z, z⟩ := s.exists_isMaximiser
  exact ⟨Z, fun X => ⟨fun l a m => img_le_iff.2 (l.trans (z.mem a m)),
    fun h => right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (z.le (s.sup (fun a m => img_le_iff.1 (h a m)) z.mem)))⟩⟩

theorem on_of_consts {X : L.Sub Unit} (c : S.Countable) (h : ∀ a : Op L, k₀ a.graph → Lies Sᶜ a → Keeps a X) : On S X := ⟨S, le_rfl, c, fun g f => by
  obtain ⟨θ, m, -, l, e⟩ := Exact.exchanges (k := k₀) {⟨X⟩} (by simp) (by simp) g S c f
  refine eq_of_le_of_rk_le ((e _ rfl).ge.trans fun _ y => ?_) (by simp)
  obtain ⟨v, x, rfl⟩ := Op.mem_turn_graph.1 y
  exact mem_pre.1 (img_le_iff.1 (h θ m l) x)⟩

theorem exists_shrunk_const (c : S.Countable) (stable : ∀ a ∈ Γ, ∀ b : Op L, k₀ b.graph → Lies Sᶜ b → a * b ∈ Γ) (h : ∀ x ∈ Γ, ‖q * x * p‖ ≤ r) (pos : 0 < ε) :
    ∃ B C : L.Sub Unit, (∀ x ∈ Γ, img (q * x * p) B ≤ C) ∧ 1 + rk C - rk B ≤ r + ε := by
  have finite (F : Finset Γ) : ∃ B C : L.Sub Unit, (∀ x ∈ F, img (q * x.1 * p) B ≤ C) ∧ 1 + rk C ≤ rk B + r + ε / 2 := by
    let a (x : Option F) : Γ := x.elim 0 (↑)
    obtain ⟨U, u, l⟩ := exists_lies ((fun x => q * (a x).1 * p), p)
    obtain ⟨l, o⟩ := lies_prod.1 (l.mono (Set.subset_union_right (s := S)))
    obtain ⟨b, const, far, H⟩ := exists_generic_const k₀ (Option F) (c.union u) (half_pos pos)
    obtain ⟨B, C, le, H⟩ := H (ι := Unit) (fun x _ _ => q * a x * p) fun x _ _ => l.apply x
    refine ⟨B, C, fun x m => img_le_iff.2 fun v b => mem_pre.2 (by convert le (some ⟨x, m⟩) v b; simp [a]), ?_⟩
    have h := h (∑ x, a x * b x) (sum_mem fun x _ => stable _ (a x).2 _ (const x) ((far.apply x).mono (by grind)))
    have e : q * (∑ x, a x * b x) * p = ∑ x, q * a x * p * b x := by
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun x _ => by rw [← mul_assoc]; exact ((Apart.commute ⟨_, o, far.apply x⟩).right_comm _).symm
    have null (y : Op L) : (Op.null fun _ _ : Unit => y) = y.ker := by ext; simp
    rw [null, ← e, Op.rk_ker, Fintype.card_unique, Nat.cast_one] at H
    linarith
  choose B C u w using finite
  obtain ⟨𝒱, l⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Γ))
  obtain ⟨n, b⟩ := exists_nat_gt (8 / ε)
  have p : 0 < n := Nat.cast_pos.1 (lt_trans (by positivity) b)
  let φ X (s : ℕ) := level (.univ : Set (Op L)) 𝒱 X ((s : ℝ) / n)
  obtain ⟨F, H⟩ := ((sum_level (.univ : Set (Op L)) 𝒱 B p).and (sum_level (.univ : Set (Op L)) 𝒱 C p)).exists
  obtain ⟨s, -, le⟩ : ∃ s ∈ range n, 1 + rk (φ C s) - rk (φ B s) ≤ r + ε := by
    refine exists_le_of_sum_le ⟨0, by simpa⟩ ?_
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, φ, abs_lt] at H ⊢
    linear_combination (n : ℝ) * w F + ((div_lt_iff₀ pos).1 b).le / 2 + H.1.1.le + H.2.2.le
  exact ⟨φ B s, φ C s, fun a k => img_level _ (Set.mem_univ _) <|
    Eventually.filter_mono l ((eventually_ge_atTop {⟨a, k⟩}).mono fun F b => u F ⟨a, k⟩ (b (mem_singleton_self _))), le⟩

theorem exists_rounding (M : Mod L) (t : T.Countable) (stable : ∀ a ∈ Γ, ∀ b : Op L, k₀ b.graph → Lies M.sitesᶜ b → a * b ∈ Γ ∧ b * a ∈ Γ)
    (spans : ∀ X Y, On (M.sites ∪ T) X → On (M.sites ∪ T) Y → (∀ a ∈ off Γ T, img a X ≤ Y) → ∀ a ∈ off (L := L) M.ring T, img a X ≤ Y) (X : L.Sub Unit)
    (pos : 0 < ε) : ∃ a ∈ off Γ T, ∃ Z, (∀ b ∈ off M.ring T, Keeps b Z) ∧ dist Z X ≤ exc (img a X) X + ε := by
  let Δ := Γ ⊓ (lying (Op L) Tᶜ).toAddSubgroup
  have c := M.countable.union t
  replace stable a (m : a ∈ Δ) (b : Op L) (k : k₀ b.graph) (l : Lies (M.sites ∪ T)ᶜ b) : a * b ∈ Δ ∧ b * a ∈ Δ :=
    have o : b ∈ lying (Op L) Tᶜ := l.mono (by grind)
    (stable a m.1 b k (l.mono (by grind))).imp (⟨·, Subring.mul_mem _ m.2 o⟩) (⟨·, Subring.mul_mem _ o m.2⟩)
  obtain ⟨p, i, rfl⟩ := exists_idem X
  have k : (1 - p).ker = p.range := by rw [← Op.range_one_sub (IsIdempotentElem.one_sub i), sub_sub_cancel]
  let φ (a : Δ) := ‖(1 - p) * a * p‖
  obtain ⟨a, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ a, φ a) (half_pos pos))
  obtain ⟨B, C, u, w⟩ := exists_shrunk_const k₀ c (fun a m b k l => (stable a m b k l).1)
    (fun x m => le_ciSup (f := φ) ⟨1, Set.forall_mem_range.2 fun _ => rank_le_one _⟩ ⟨x, m⟩) (half_pos pos)
  obtain ⟨Y, high⟩ := exists_greatest {b : Op L | k₀ b.graph ∧ Lies (M.sites ∪ T)ᶜ b} (pre (1 - p) C)
  obtain ⟨W, low⟩ := exists_greatest (Δ : Set (Op L)) Y
  have all := spans W Y (on_of_consts k₀ c fun b k l => (low _).2 fun a m => img_mul.ge.trans ((low W).1 le_rfl _ (stable a m b k l).1))
    (on_of_consts k₀ c fun b k l => (high _).2 fun a m => img_mul.ge.trans ((high Y).1 le_rfl _
      ⟨Op.graph_mul ▸ Class.relComp _ m.1 k, (lying (Op L) _).mul_mem m.2 l⟩)) ((low W).1 le_rfl)
  obtain ⟨Z, hi, keeps, lo⟩ := Steps.exists_core (M.ring ⊓ lying _ Tᶜ) Y
  have x := rk_mono (img_le_iff.2 (hi.trans (img_one.ge.trans ((high Y).1 le_rfl 1 ⟨(Grand.Volume.const_iff k₀).2 ⟨1, by simp⟩, .of_fixed smul_one⟩))))
  have y := (excess_mono₃ le_rfl (((low (img p B)).2 fun x m => (high _).2 fun b k => by
    rw [← img_le_iff, ← img_mul (a := b), ← img_mul, ← img_mul]; exact u _ (stable x m b k.1 k.2).2).trans (lo W all))).trans (exc_img_img_le p ⊤ B)
  have e : φ a = exc (img a.1 p.range) p.range := by simp only [φ]; rw [← Op.rk_range, ← img_range, img_mul, Stable.rk_img, k, excess_eq_rank_sub_rank_inf₂]
  rw [Stable.rk_img, k, ← excess_eq_rank_sub_rank_inf₂] at x
  rw [img_top, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at y
  exact ⟨a, a.2, Z, keeps, by rw [dist_eq_excess_add_excess]; linarith⟩

end FormsAsCovers.Summit.Closed
