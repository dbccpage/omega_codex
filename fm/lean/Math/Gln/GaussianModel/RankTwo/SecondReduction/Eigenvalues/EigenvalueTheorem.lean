import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeEigenvalue

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology GaussianFoundations.Nullstellensatz
open scoped ENNReal NNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site}

theorem poleLen_const {a : K.Map ι κ} (h : Data.const a.graph) : poleLen a.graph = 0 :=
  poleLen_eq_zero.2 (((hasConstants K).emb.map_map _ h).symm.trans (by rw [a.graph_total]; exact red.map_top))

theorem exists_swap (c : R.Countable) {g : Perm Site} (f : ∀ s ∈ R, g s = s) (a : K.Map ι κ) {ε : ℝ} (p : 0 < ε) :
    ∃ (u : K.Map κ κ) (v : K.Map ι ι), On Rᶜ u.graph ∧ On Rᶜ v.graph ∧ poleLen u.graph ≠ ∞ ∧ poleLen v.graph ≠ ∞ ∧
      rk (a - u.comp (((perm g).onMap a).comp v)).range < ε := by
  obtain ⟨Θ, k, o, pk, d⟩ := Constants.swaps_baseConstants (const_isRich (K := K)).swaps g⁻¹ R c (inv_fix f) (const_compatibility (perm g a.graph)) ε p
  have top : packBase Θ = ⊤ := eq_of_le_of_rk_le le_top (by simp [pk.rk_base])
  have ex (ι : Type) [Finite ι] : ∃ u : K.Map ι ι, Function.Bijective u ∧ (Data.const.toClass ⊓ On Rᶜ).HasMap u ∧
      ∀ x y, (∀ i, Sum.elim (fun _ => x i) (fun _ => y i) ∈ Θ) ↔ u x = y := by
    let G : K.Sub (ι ⊕ ι) := inter fun i : ι => Θ.comap (.pair (.pull fun _ => .inl i) (.pull fun _ => .inr i))
    choose t m using fun x : K.M => (pk.packs.source fun _ => x).2 (by simp [top])
    have e x y : Sum.elim (fun _ => x) (fun _ => y) ∈ Θ ↔ t x () = y :=
      ⟨fun n => congrFun ((pk.packs.eq_iff (m x) n).1 rfl) (), fun e => e ▸ m x⟩
    let u : K.Map ι ι := ⟨fun x i => t (x i) (), G, by simp [G, Lin.Sub.Rel, e, funext_iff]⟩
    have r x y : (∀ i, Sum.elim (fun _ => x i) (fun _ => y i) ∈ Θ) ↔ u x = y := by simp only [e, funext_iff]; rfl
    refine ⟨u, Function.Bijective.comp_left (g := (t · ())) ⟨fun x y h => congrFun ((pk.packs.eq_iff (m x) (m y)).2 (funext fun _ => h)) (),
      fun y => let ⟨x, n⟩ := pk.packs.target fun _ => y; ⟨x (), (e _ _).1 n⟩⟩, ?_, r⟩
    rw [Class.HasMap, show u.graph = G by ext; simp [G, Lin.Map.mem_graph, r]]
    exact Class.inter _ fun _ => Class.comap _ ⟨k, o⟩
  obtain ⟨u, -, hu, eu⟩ := ex κ
  obtain ⟨v, b, hv, ev⟩ := ex ι
  refine ⟨u, v.inv b, hu.2, (hv.inv b).2, by simp [poleLen_const hu.1], by simp [poleLen_const (hv.inv b).1], ?_⟩
  rw [perm_inv_perm, Hom.map_graph] at d
  generalize (perm g).onMap a = m at d
  rw [show turn Θ m.graph = (u.comp (m.comp (v.inv b))).graph from ?_, dist_comm, Lin.Map.dist_graph] at d; · linarith
  ext y; simp only [mem_turn, Sum.forall, eu, ev, Lin.Map.mem_graph]
  exact ⟨fun ⟨x, e, p, q⟩ => by simp [← p, ← q, e], fun e => ⟨Sum.elim (v.inv b fun i => y (.inl i)) (m (v.inv b fun i => y (.inl i))), rfl, by simp, e⟩⟩

variable {J : Type} [Countable J] {ι κ : J → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)] {a : ∀ j, K.Map (ι j) (κ j)} {c d : J → ℝ≥0} {ε : ℝ≥0∞}

omit [Countable J] in
theorem exists_space (r : R.Countable) (h : ∀ i j, Commuting R (a i).graph (a j).graph) : ∃ (x : Space K R) (P : OpRing K), P.HasCopies R ∧ (∀ j, P.Mem (a j)) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ}, (On Rᶜ a.graph → P.Mem a) ∧ (P.Mem a → ∀ c d, x.cost c d a = size c d a.graph) := by
  let p {ι : Type} [Finite ι] (X : K.Sub ι) := ∀ {μ : Type} [Finite μ] {Z : K.Sub μ}, (∀ j, Commuting R (a j).graph Z) → Commuting R X Z
  obtain ⟨P, comm, copies, mem⟩ := exists_ring r @p fun x y => x fun j => (y fun i => h i j).symm
  have off {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} (o : On Rᶜ a.graph) : P.Mem a := mem fun _ => .of_off o
  exact ⟨⟨⟨.refl K, P.id, fun f h => ⟨copies f h.1, by rw [h.2]⟩, fun o _ => ⟨off o, Lin.Map.graph_injective (Hom.map_graph (.id K))⟩, fun h z => h.2 ▸ z⟩,
    fun ⟨_, h⟩ ⟨_, k⟩ => comm h.1 k.1⟩, P, copies, fun j => mem fun h => h j, off, fun m _ _ => Space.eq_size_graph_of_rel_for_cost _ ⟨m, rfl⟩⟩

theorem exists_eigenvalue_of_pos (r : R.Countable) (inf : R.Infinite) (e0 : ε ≠ 0) (e1 : ε ≠ ∞) (c0 : ∀ j, c j ≠ 0)
    (top : ∑' j, size (c j) (d j) (a j).graph ≠ ∞) (h : ∀ i j, Commuting R (a i).graph (a j).graph) :
    ∃ (x : Eigenvalue K R) (b : ∀ j, x.Ω.Map (ι j) (κ j)), (∀ j, x.hom.Rel (a j) (b j)) ∧
      ∑' j, size (c j) (d j) (b j).graph ≤ ∑' j, size (c j) (d j) (a j).graph + (ε + ε) + ε := by
  have fin j := poleLen_ne_top (c0 j) (ENNReal.ne_top_of_tsum_ne_top top j)
  obtain ⟨x₀, P, copies, mem, cost⟩ := exists_space r h
  obtain ⟨S, s, o⟩ := exists_on_family fun j => (a j).graph
  obtain ⟨g, f, og⟩ := exists_freshPerm r (eventually_countable_forall.2 fun j => eventually_on_off R s (a j).graph)
  obtain ⟨η, η0, small⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable e0 (fun p : J × ℕ => p.2) (by simp)
  choose u v ou ov pu pv near using fun p : J × ℕ => exists_swap r f (a p.1) (NNReal.coe_pos.2 (η0 p))
  let err p := a p.1 - (u p).comp (((perm g).onMap (a p.1)).comp (v p))
  have m p : (P.inter (tame K)).Mem (err p) := OpRing.sub _ ⟨mem _, fin _⟩ (OpRing.comp _ ⟨cost.1 (ou p), pu p⟩
    (OpRing.comp _ ⟨copies f (mem _), (poleLen_onMap_perm ..).trans_ne (fin _)⟩ ⟨cost.1 (ov p), pv p⟩))
  obtain ⟨γ, γ0, small'⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable e0 (fun p => poleLen (err p).graph) fun p => (m p).2
  obtain ⟨x, ex, le⟩ := x₀.exists_best r (I := J ⊕ J × ℕ) (ι := fun i => ι (i.elim id Prod.fst)) (κ := fun i => κ (i.elim id Prod.fst)) (Sum.rec a err)
    (c := Sum.elim c γ) (Sum.rec c0 fun p => (γ0 p).ne') (Sum.elim d fun p => p.2)
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable] at le
  replace le : ∑' j, x.cost (c j) (d j) (a j) + ∑' p, x.cost (γ p) p.2 (err p) ≤ ∑' j, size (c j) (d j) (a j).graph + (ε + ε) := by
    refine le.trans (add_le_add (tsum_congr fun j => cost.2 (mem j) ..).le (le_trans ?_ (add_le_add small'.le small.le)))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => (cost.2 (m p).1 (γ p) p.2).trans_le ?_
    rw [size_graph, mul_comm, ENNReal.coe_natCast]; gcongr; exact ENNReal.ofReal_le_coe.2 (near p).le
  generalize eC : ∑' j, size (c j) (d j) (a j).graph + (ε + ε) = C at le
  have C1 : C ≠ ∞ := by simp [← eC, top, e1]
  have le₁ := le_self_add.trans le
  choose a' rel using fun j => x.cost_exists_hom_rel_of_ne_top (ENNReal.ne_top_of_tsum_ne_top (ne_top_of_le_ne_top C1 le₁) j)
  simp only [x.eq_size_graph_of_rel_for_cost (rel _)] at le₁
  have fin' j := poleLen_ne_top (c0 j) (ENNReal.ne_top_of_tsum_ne_top (ne_top_of_le_ne_top C1 le₁) j)
  have swap j : x.Swapped (a' j) := ⟨S, s, x.on_hom r (rel j) (On.inr (o j)), fun t p => by
    obtain ⟨n, l⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 p).ne' C1
    have k := x.map_perm f (rel j)
    refine ⟨u (j, n), v (j, n), _, ou _, ov _, x.hasCopies f ⟨⟨_, rel j⟩, fin' j⟩, x.on_hom r k (by rw [← Hom.map_graph]; exact og j), ?_⟩
    have := (ENNReal.le_tsum (j, n)).trans (le_add_self.trans le)
    rw [x.eq_size_graph_of_rel_for_cost ((rel j).sub (x.hom.comp (x.off (ou (j, n)) (pu _)) (x.hom.comp k (x.off (ov (j, n)) (pv _))))), size_graph] at this
    contrapose! l
    exact le_trans (by rw [ENNReal.coe_natCast]; gcongr) (le_add_self.trans this)⟩
  obtain ⟨δ, δ0, mesh⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable e0 (fun j => c j * Nat.card (ι j)) fun _ => by finiteness
  simp only [size_graph, ENNReal.tsum_add] at le₁ ⊢
  obtain ⟨y, b, k, ranks, poles⟩ := ex.exists_eigenvalue inf r rel fin' swap c0 δ0 (C := ∑' j, c j * poleLen (a' j).graph + ε)
    (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top C1 (le_self_add.trans le₁), e1⟩)
    (by grw [← mesh.le]; rw [← ENNReal.tsum_add]; exact (tsum_congr fun j => by ring).le)
  refine ⟨y, b, k, ?_⟩
  grw [poles, ← le₁]; rw [add_right_comm]; gcongr with j; exact ranks j

instance : Eigenvalues where
  out {K _ _ R J _ ι κ _ _} a c d ε r inf e0 fin h := by
    replace h i j : Commuting R (a i).graph (a j).graph := (Commuting.iff_eventually r).2 (by simpa only [Emb.rk_eq, Lin.Map.rk_graph] using h i j)
    simp only [← size_graph]
    wlog all : ∑' j, size (c j) (d j) (a j).graph + ε ≠ ∞ generalizing c d ε
    · obtain ⟨x, b, k, -⟩ := this 0 0 1 one_ne_zero (by simp [size])
      exact ⟨x, b, k, not_not.1 all ▸ le_top⟩
    obtain ⟨top, e1⟩ := ENNReal.add_ne_top.1 all
    obtain ⟨η, rfl⟩ : ∃ η, 4 * η = ε := ⟨_, ENNReal.mul_div_cancel (by simp) (by simp)⟩
    have η0 : η ≠ 0 := by simpa using e0
    have η1 : η ≠ ∞ := by rintro rfl; simp at e1
    obtain ⟨γ, γ0, small⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable η0 _ fin
    have le : ∑' j, size (c j + γ j) (d j) (a j).graph ≤ ∑' j, size (c j) (d j) (a j).graph + η := by
      grw [← small.le]; rw [← ENNReal.tsum_add]; exact (tsum_congr fun j => by simp only [size, ENNReal.coe_add]; ring).le
    obtain ⟨x, b, k, l⟩ := exists_eigenvalue_of_pos (c := fun j => c j + γ j) r inf η0 η1 (fun j => by simp [(γ0 j).ne'])
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨top, η1⟩) le) h
    refine ⟨x, b, k, le_trans (ENNReal.tsum_le_tsum fun j => by unfold size; gcongr; exact le_self_add) (l.trans ?_)⟩
    grw [le]; exact le_of_eq (by ring)

end RankTwoForms.Eigen
