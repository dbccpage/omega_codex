import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.HomologySupermodular
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.MonomialIdealSums
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes)
open SteinbergForms.Lam.Cross

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {t u top ε : ℝ} {f : σ → H → P → Cl}

section

variable [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun}

theorem times_mem_vanish (h : IsTimes f) {ρ} (o : IsWeight ρ) (m : s ∈ L.vanish ρ) : L.times f s ∈ L.vanish ρ := by
  classical
  obtain ⟨τ, w, l⟩ := m
  choose b le using fun R => (h.eventually_le R L.bounded).exists
  refine ⟨_, (isMetric_stair b).1.mul w, h.le_times (ρ := fun i g z => if g ∈ L.window then τ i g z * ρ i g z else 0)
    (l.mono fun _ => .of_forall (by simp +contextual))
    (.ite L.isOpen_window.measurableSet (w.mul o) (.const 0)) fun R g => ?_⟩
  by_cases m : g ∈ L.window; swap; · simp [m]
  filter_upwards [(Iic R).eventually_all.2 fun R _ => le R g (subset_closure m)] with i k z r
  simp only [m, ite_true, mul_assoc]; exact mul_le_mul_left (k _ (mem_Iic.2 (level_le.2 r)) z (level_le.1 le_rfl)) _

theorem times_mem_vanishTo (h : IsTimes f) {θ : P → ℝ≥0} (o : ∀ z, θ z ≤ 1) (m : s ∈ L.vanishTo θ t) : L.times f s ∈ L.vanishTo θ t :=
  times_mem_vanish h (isWeight_of_le_one fun _ z => pow_le_one' (o z) _) m

theorem only_times (h : IsTimes f) {Z} (m : MeasurableSet Z) (s) : L.only Z (L.times f s) = L.times f (L.only Z s) :=
  (LinearMap.congr_fun (h.commute_times_only m).eq s).symm

end

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J] [Fintype V] {X : Cross P Γ H V J} {Q O : Test P V J → H → Prop}

section

variable {L : Cuts K P H} {s : L.Fun}

variable (X L top Q t) in
def beyond : L.Sub := ⨆ u : Set.Ioi t, X.ker L fun x g => x.order top < u.1 ∧ Q x g

theorem mem_beyond : s ∈ beyond t top X Q L ↔ ∃ u > t, s ∈ X.ker L fun x g => x.order top < u ∧ Q x g :=
  (Submodule.mem_iSup_of_directed _ (Antitone.directed_le fun _ _ l => ker_anti fun _ _ _ => .imp_left (·.trans_le l))).trans
    ⟨fun ⟨u, h⟩ => ⟨u, u.2, h⟩, fun ⟨u, l, h⟩ => ⟨⟨u, l⟩, h⟩⟩

theorem beyond_le (l : t ≤ u) : beyond u top X ⊤ L ≤ beyond t top X Q L := fun _ m =>
  let ⟨v, a, b⟩ := mem_beyond.1 m; mem_beyond.2 ⟨v, l.trans_lt a, ker_anti (fun _ _ _ h => ⟨h.1, trivial⟩) b⟩

variable [OpensMeasurableSpace H]

omit [Fintype V] in
theorem times_mem_cross (h : IsTimes f) (m : s ∈ X.ker L O) : L.times f s ∈ X.ker L O := mem_ker_of fun x Z z k g o => by
  rw [only_times h z]
  exact map_mem_biSup _ (mem_ker.1 m x Z z k) fun n m s l => mem_biSup n m (times_mem_vanishTo h (X.le_one ((k g o).1.2 _ (mem_product.1 m).1) _) l)

theorem times_mem_beyond (h : IsTimes f) (m : s ∈ beyond t top X Q L) : L.times f s ∈ beyond t top X Q L :=
  mem_beyond.2 ((mem_beyond.1 m).imp fun _ => .imp_right (times_mem_cross h))

theorem vanish_mixed_le {M N : ℕ} (o : 0 < u) (le : M * u ≤ top) (lt : t < N * u) :
    (L.vanish fun i g z => X.mixed M N (fun _ => .univ) g z ^ expo u i) ≤ beyond t top X ⊤ L := fun s m => by
  classical
  refine mem_beyond.2 ⟨_, lt, mem_ker_of fun x Z z k g₀ y => ?_⟩
  have act (g y) (v : x.S) := (k g y).1.2 v v.2
  have one (n : x.S × J) (z) := pow_le_one' (X.le_one (act _ y n.1) n.2 z) (X.p n.1 n.2)
  have low : ∑ n : x.S × J, x.β n.1 n.2 < (N - #x.Sᶜ * M : ℕ) * u := by
    have a := (k g₀ y).2.1
    rw [Test.order, ← sum_add_sum_compl x.S, sum_ite_of_true (by simp), sum_ite_of_false (by simp), sum_const, nsmul_eq_mul] at a
    rw [Fintype.sum_prod_type, sum_coe_sort x.S fun v => ∑ j, x.β v j]
    have : (N : ℝ) ≤ (N - #x.Sᶜ * M : ℕ) + #x.Sᶜ * M := mod_cast le_tsub_add
    nlinarith [mul_le_mul_of_nonneg_left le (#x.Sᶜ).cast_nonneg]
  refine (vanishTo_sup (θ := fun (n : x.S × J) z => x.θ n.1 n.2 z ^ X.p n.1 n.2) (fun n => ⟨one n, _, _, X.twist_pos n.1,
    (X.nef_twist n.1).choose_spec.mono le_sup_left, (X.nef (act _ y n.1) n.2).choose_spec.mono le_sup_right⟩) (by positivity) low).trans
      (iSup_le fun n s h => mem_box n.1.2 n.2 (vanishTo_pow (L := L) (x.θ n.1 n.2) .. ▸ h)) ?_
  rw [← vanishTo_pow]
  refine only_mem_vanish_of_le z m (.of_forall fun i g y z => pow_le_pow_left' (Finset.sup_le fun k _ => ?_) _)
  have ⟨a, b⟩ := mem_mixes.1 k.2
  refine (prod_le_prod_of_subset_of_le_one x.S.subset_univ fun v _ _ => pow_le_one' (X.weight_le_one ..) _).trans
    (le_trans ?_ (pow_le_pow_right_of_le_one' (Finset.sup_le fun n _ => one n z) (show _ ≤ ∑ v ∈ x.S, k.1 v from ?_)))
  · rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun v m => pow_le_pow_left' ((X.weight_le (Set.mem_univ _) (act g y ⟨v, m⟩) z).trans
      (Finset.sup_le fun j _ => le_sup (f := fun n : x.S × J => x.θ n.1 n.2 z ^ X.p n.1 n.2) (mem_univ (⟨v, m⟩, j)))) _
  · have : ∑ v ∈ x.Sᶜ, k.1 v ≤ _ := sum_le_card_nsmul x.Sᶜ k.1 M fun v _ => a v
    rw [← sum_add_sum_compl x.S] at b; rw [smul_eq_mul] at this; omega

end

variable [Nonempty J] [IsLamination P Γ H] {p : Polarisation P Γ} (L : Label K P Γ H)

section

variable {j : Cocycle σ P Γ} {μ ρ : σ → H → P → ℝ≥0}

variable (X p) in
theorem exists_between_orders (o : 0 < top) {t'} (lt : t < t') : ∃ τ, IsWeight τ ∧ (1 : Cocycle σ P Γ).Keeps τ ∧
    (IsNef fun i g z => (∏ v, X.twist v z) ^ expo (5 * top) i * τ i g z) ∧ L.vanish τ ≤ beyond t top X ⊤ L.toCuts ∧
    ∀ {j μ ρ}, X.Room p j μ ρ top → (L.T j fun i g z => μ i g z * ρ i g z) ⊓ (X.ker L.toCuts fun x _ => x.order top < t') ≤
      L.T j fun i g z => μ i g z * ρ i g z * τ i g z := by
  lamination_instances P Γ H
  obtain ⟨M, N, u, q, eq, a, b⟩ : ∃ (M N : ℕ) (u : ℝ), 0 < u ∧ M * u = top ∧ t < N * u ∧ (N = 0 ∨ (N + Fintype.card V * Fintype.card J) * u ≤ t') := by
    obtain ⟨M, l, p⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat top).const_mul (1 + Fintype.card V * Fintype.card J : ℝ)).eventually_le_const
      (u := t' - t) (by simpa)).and (eventually_gt_atTop 0)).exists
    have q : 0 < top / M := by positivity
    obtain n | n := lt_or_ge t 0
    · exact ⟨M, 0, _, q, by field, by simpa, .inl rfl⟩
    refine ⟨M, ⌊t / (top / M)⌋₊ + 1, _, q, by field, (div_lt_iff₀ q).1 (Nat.lt_succ_floor _), .inr ?_⟩
    have := (le_div_iff₀ q).1 (Nat.floor_le (div_nonneg n q.le)); push_cast; linarith
  obtain ⟨v, ⟨v₀, l⟩, a⟩ := (Eventually.and (Ioo_mem_nhdsLT q) (nhdsWithin_le_nhds (((continuous_const_mul (N : ℝ)).tendsto u).eventually_const_lt a))).exists
  have tw : IsNef fun (_ : σ) (_ : H) z => ∏ v, X.twist v z := .prod fun v _ => (X.nef_twist v).choose_spec.isNef
  have mix := X.controlled_mixed_weight (σ := σ) M N fun _ => .univ
  have five : M * u ≤ 5 * top := by linarith
  have pay : IsNefTimesTwistPower (fun (i : σ) (_ : H) z => (∏ v, X.twist v z) ^ expo (5 * top) i) (fun z => ∏ v, X.twist v z) (5 * top) := by simpa using IsNefTimesTwistPower.of_nef .one tw _
  refine ⟨_, mix.1.power (.expo v), .of_invariant (by simp [mixed_smul]), ((pay.mono (by positivity) five).pow.mul mix v₀.le le_rfl (by linarith)).isNef,
    vanish_mixed_le v₀ (by grw [l.le, eq]) a, fun h s m => ?_⟩
  obtain ⟨C, bound⟩ := exists_le_mixed (M := M) h.across q b h.isMetric h.isSchwarz h.keeps m.1 (by rw [eq]; exact m.2)
  obtain ⟨Θ, wide, same⟩ := h.wide
  have W := h.isMetric.1.mul h.isSchwarz.1
  exact (Label.mem_T (W.mul (mix.1.power (.expo v)))).2 ⟨m.1.1, C, ((((IsNefTimesTwistPower.mk W tw ⟨Θ, wide.isNef p.ample, same⟩).mul_left (.size C)).mono (by positivity)
    five).pow.le_of_approx mix v₀.le l bound).trans fun _ _ _ => (mul_assoc ..).le⟩

variable {c : κ → V → (J → P → ℝ≥0) → H → Set (J → ℝ)}

variable (c) in
def SumProductTest (x : Test P V J) (g : H) : Prop := ∀ k, ∃ v ∈ x.S, x.β v ∈ c k v (x.θ v) g

variable (X j μ ρ top ε c) in
def HasPieces (Y : L.Sub) : Prop := ∀ k θ (a : V → J → ℝ) φ, X.IsPiece j L.toCuts (fun i g z => μ i g z * ρ i g z) top θ a φ →
  ∀ Z, MeasurableSet Z → (∀ g ∈ Z, ∀ v, (a v · + ε) ∉ c k v (θ v) g) → L.series j (L.only Z φ) ∈ Y

variable [Finite κ]

theorem monomialIdeal_koszul_of_hasPieces (h : X.Room p j μ ρ top) (sh : ∀ k v, IsShape Γ top (c k v)) (o : 0 < ε) {Y} (big : HasPieces top ε X L j μ ρ c Y) (t) :
    letI F := (L.T j fun i g z => μ i g z * ρ i g z) ⊓ beyond t top X ⊤ L.toCuts
    F ≤ Y ⊓ F ⊔ F ⊓ beyond (t + ε / 2) top X (fun x g => ¬SumProductTest c x g) L.toCuts := fun s m => by
  classical
  lamination_instances P Γ H
  obtain ⟨u, l, b⟩ := mem_beyond.1 m.2
  refine h.mem_of_pieces m.1 l (ker_anti (fun _ _ _ h => ⟨h, trivial⟩) b) fun θ a a₀ le lt φ piece => only_mem_of_fine .univ ?_
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun v => fine_mem ((sh k v).measurable (θ v) (a v · + ε))] with Z same _
  obtain ⟨dec, inT⟩ := piece.feeds (h.isMetric.1.mul h.isSchwarz.1) h.keeps Z.measurable
  have ker {Q} := piece.series_mem (O := Q) h.pos.le h.across Z.measurable
  have inF : L.series j (L.only Z.set φ) ∈ beyond t top X ⊤ L.toCuts := mem_beyond.2 ⟨_, lt, ker (fun _ _ _ => id) fun x _ _ l => by_contra fun n =>
    l.1.not_ge (sum_le_sum fun v _ => by convert Test.le_of_not_passes n le v)⟩
  by_cases! out : ∃ k, ∀ v, (a v · + ε) ∉ c k v (θ v) Z.pt
  · obtain ⟨k, out⟩ := out
    exact ⟨dec, Submodule.mem_sup_left ⟨big k θ a φ piece _ Z.measurable fun g m v => mt (same k v g m).1 (out v), inT, inF⟩⟩
  refine ⟨dec, Submodule.mem_sup_right ⟨⟨inT, inF⟩, mem_beyond.2 ⟨t + ε, by linarith, ker (fun x γ g => .imp_right (mt fun l k => (l k).imp fun v m => ⟨m.1, ?_⟩))
    fun x g m l => by_contra fun n => l.2 fun k => ?_⟩⟩⟩
  · have := (sh k v).smul (γ := γ⁻¹) (g := γ • g) (θ := fun j z => x.θ v j (γ • z)) (β := x.β v) (by rw [inv_smul_smul]; exact m.2)
    simpa using this
  obtain ⟨v, b⟩ := out k
  replace b : (a v · + ε) ∈ c k v (θ v) g := (same k v g m).2 b
  have x₁ := single_le_sum (fun v _ => sub_nonneg.2 (Test.le_of_not_passes n le v)) (mem_univ v)
  have x₂ := (sh k v).lt b
  have x₃ := single_le_sum (fun _ _ => o.le) (mem_univ (Classical.arbitrary J))
  rw [sum_sub_distrib] at x₁; rw [sum_add_distrib] at x₂
  replace x₁ : (if v ∈ x.S then ∑ j, x.β v j else top) < ∑ j, a v j + ε := by have := l.1; unfold Test.order at this; linarith
  split_ifs at x₁ with s; swap; linarith
  have e : x.θ v = θ v := by_contra fun e => n ⟨v, s, .inr ⟨e, by linarith⟩⟩
  refine ⟨v, s, e ▸ (sh k v).lower b fun j => ?_⟩
  have := single_le_sum (f := fun j => x.β v j - a v j) (fun j _ => sub_nonneg.2 (le_of_not_ge fun l => n ⟨v, s, .inl ⟨e, j, l⟩⟩)) (mem_univ j)
  rw [sum_sub_distrib] at this; dsimp only; linarith

theorem hom_le_slabs {j : ℕ → Cocycle σ P Γ} {μ ρ : ℕ → σ → H → P → ℝ≥0} (h : ∀ k, X.Room p (j k) (μ k) (ρ k) top) (sh : ∀ k v, IsShape Γ top (c k v))
    (o : 0 < ε) {T Y : ℕ → L.Sub} (eq : ∀ k, T k = L.T (j k) fun i g z => μ k i g z * ρ k i g z) (big : ∀ k, HasPieces top ε X L (j k) (μ k) (ρ k) c (Y k))
    {l} {q : Fin l → σ → H → P → Cl} (fn : ∀ c, IsTimes (q c)) (maps : ∀ c k, ∀ s ∈ T k, L.times (q c) s ∈ T (k + 1))
    (exact : ∀ τ, IsWeight τ → (1 : Cocycle σ P Γ).Keeps τ → (IsNef fun i g z => (∏ v, X.twist v z) ^ expo (5 * top) i * τ i g z) →
      letI A k := L.T (j k) fun i g z => μ k i g z * ρ k i g z * τ i g z
      ∀ f, kos (L.times <| q ·) f = 0 → (∀ S, f S ∈ A #S) → ∃ x : Finset (Fin l) → L.Fun, (∀ S, x S ∈ A #S) ∧ kos (L.times <| q ·) x = f)
    {N} (le : N ≤ X.ker L.toCuts (SumProductTest c)) :
    hom (kosMap (L.times <| q ·)) (chains l (T · ⊓ N)) ≤ realModuleDim₂ (chains l fun k => Y k ⊓ T k) - realModuleDim₂ (chains l (T · ⊓ N)) := by
  classical
  lamination_instances P Γ H
  let t (n : ℕ) := -1 + n * (ε / 2)
  have succ (n) : t (n + 1) = t n + ε / 2 := by simp only [t]; push_cast; ring
  have fin {A : ℕ → L.Sub} (le : ∀ k, A k ≤ T k) := chains_ne_top (l := l) fun k => dim_ne_top_of_le (eq k ▸ L.dim_T_ne_top _ _) (le k)
  obtain ⟨n, large⟩ := exists_nat_ge ((Fintype.card V * top + 1) / (ε / 2))
  rw [div_le_iff₀ (half_pos o)] at large
  have first : beyond (t 0) top X ⊤ L.toCuts = ⊤ := eq_top_iff.2 fun s _ => mem_beyond.2 ⟨0, by simp [t], mem_ker_of fun x Z _ k g m =>
    ((k g m).2.1.not_ge (sum_nonneg fun v _ => by split_ifs; exacts [sum_nonneg fun j _ => (k g m).1.1 v j, (h 0).pos.le])).elim⟩
  have := hom_le_of_slabs (kosMap (L.times <| q ·)) (n := n) (N := chains l fun _ => N) (Y := chains l Y)
    (F := fun n => chains l (T · ⊓ beyond (t n) top X ⊤ L.toCuts))
    (B := fun n => chains l (T · ⊓ beyond (t n) top X ⊤ L.toCuts ⊓ beyond (t (n + 1)) top X (fun x g => ¬SumProductTest c x g) L.toCuts))
    (fun _ => fin fun _ => inf_le_left) (fun _ => chains_mono fun _ => inf_le_left)
    (fun n => chains_mono fun _ s m => ⟨⟨m.1, beyond_le (by linarith [succ n]) m.2⟩, beyond_le le_rfl m.2⟩) ?_ ?_
    (fun _ => hom_nonneg _ (fin fun _ => inf_le_of_left_le inf_le_left) (map_chains (fun c d => (fn c).commute_times (fn d)) fun c k s m =>
      ⟨⟨maps c k s m.1.1, times_mem_beyond (fn c) m.1.2⟩, times_mem_beyond (fn c) m.2⟩)) (fun n => hom_nonpos _ (fin fun _ => inf_le_left) ?_) ?_
  · simpa only [first, inf_top_eq, chains_inf, inf_comm N] using this
  · refine fun n => chains_inf.trans_le (chains_mono fun k s m => ⟨m.2.1.1, mem_beyond.2 ((mem_beyond.1 m.2.2).imp fun u => .imp_right fun b => ?_)⟩)
    exact ker_inf (O := SumProductTest c) (fun x => Measurable.setOf (.forall fun k => .exists fun v => .and measurable_const ((sh k v).measurable ..).mem))
      ⟨le m.1, ker_anti (fun _ _ _ h => ⟨h.1.1, h.2⟩) b⟩
  · intro n; rw [chains_inf, succ]
    exact le_trans (chains_mono fun k => by rw [eq]; exact monomialIdeal_koszul_of_hasPieces L (h k) sh o (big k) _) chains_sup
  · rintro f ⟨m, z⟩
    replace m := mem_chains.1 m
    have this (S) : ∀ᶠ u in 𝓝 (t n), f S ∈ X.ker L.toCuts fun x _ => x.order top < u :=
      let ⟨u, a, b⟩ := mem_beyond.1 (m S).2; (gt_mem_nhds a).mono fun v l => ker_anti (fun _ _ _ h => ⟨h.trans l, trivial⟩) b
    obtain ⟨u, lt, ker⟩ := (eventually_all.2 this).exists_gt
    obtain ⟨τ, w, keeps, nef, up, down⟩ := exists_between_orders X p L (h 0).pos lt
    obtain ⟨x, a, b⟩ := exact τ w keeps nef f z fun S => down (h _) ⟨eq _ ▸ (m S).1, ker S⟩
    refine ⟨x, mem_chains.2 fun S => ?_, b⟩
    have W := (h #S).isMetric.1.mul (h #S).isSchwarz.1
    obtain ⟨sec, C, l⟩ := (Label.mem_T (W.mul w)).1 (a S)
    refine ⟨eq _ ▸ Label.mem_T_of_schwarz sec ((h _).isSchwarz.mul_left (h _).isMetric) (h _).keeps
      ((IsMetric.size C).mul ((IsMetric.const one_pos).sup_left w)) (l.trans fun i g z => ?_),
      up ⟨_, (IsMetric.size C).1.mul W, l.trans fun _ _ _ => (mul_assoc ..).ge⟩⟩
    simp only [Pi.mul_apply]; grw [← le_max_left (τ i g z) 1]; exact le_of_eq (by ring)
  · refine eq_bot_iff.2 fun f m => funext fun S => ?_
    replace m := mem_chains.1 m S
    obtain ⟨u, l, b⟩ := mem_beyond.1 m.2
    exact (h #S).mem_of_pieces (A := ⊥) (eq _ ▸ m.1) l (ker_anti (fun _ _ _ h => ⟨h, trivial⟩) b) fun θ a _ le lt =>
      (lt.not_ge ((sum_le_sum fun v _ => le v).trans (by simp only [t, sum_const, card_univ, nsmul_eq_mul]; linarith))).elim

end

end

end SteinbergForms.Lam.Graphs
