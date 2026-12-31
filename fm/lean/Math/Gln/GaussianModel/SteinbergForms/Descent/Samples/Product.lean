import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowingTests
import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorOperations
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Kunneth

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Real Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {Q : Type} [DecidableEq Q] [Fintype Q] {h n s d : ℕ} {γ μ r : ℝ} {ν : Type*} {l : Filter ν} {c η : ν → ℝ}
  {θ : Q → ℝ} {e : Q → Finset (Coin h n s) → ℝ} {C : CoinSiteAssignment Ω (Q × Coin h n s)} {A : Finset Q} {i : Q} {V : ν → Cx Ω (Finset (Q × Coin h n s))}

section
variable {b f g : ν → ℝ}

theorem Nil.prod (H : Nil l c f) : Bdd l b g → (∀ x, 0 ≤ g x) → Nil l (fun x => c x * b x) fun x => f x * g x := fun ⟨M, _, K⟩ p ε _ => by
  filter_upwards [H (ε / M) (by positivity), K] with x a b; have := p x; grw [a, b, abs_mul]; exact le_of_eq (by field)

theorem Bdd.prod : Bdd l c f → Bdd l b g → (∀ x, 0 ≤ g x) → Bdd l (fun x => c x * b x) fun x => f x * g x := fun ⟨N, _, H⟩ ⟨M, _, K⟩ p =>
  ⟨N * M, by positivity, by filter_upwards [H, K] with x a b; have := p x; grw [a, b, abs_mul]; exact le_of_eq (by ring)⟩

theorem Nil.comm (H : Nil l (fun x => c x * b x) f) : Nil l (fun x => b x * c x) f := by simpa only [mul_comm] using H
theorem Bdd.comm (H : Bdd l (fun x => c x * b x) f) : Bdd l (fun x => b x * c x) f := by simpa only [mul_comm] using H
end

theorem log_sect (P T) (S : Finset (Q × Coin h n s)) : (vertex (sect i) γ P T).log S = (vertex (.refl _) γ P T).log (row i S) := by simp [vertex]

theorem sum_sect {M : Type} [AddCommMonoid M] (f : Finset (Q × Coin h n s) → M) : ∑ S ∈ (univ.map (sect i)).powerset, f S = ∑ R : Finset _, f (R.map (sect i)) := by
  rw [show (univ.map (sect (I := Coin h n s) i)).powerset = univ.map (mapEmbedding (sect i)).toEmbedding by ext; simp [subset_map_iff, eq_comm], sum_map]; rfl

variable (i) in
abbrev single (G : Cx Ω (Finset (Q × Coin h n s))) : Cx Ω (Finset (Coin h n s)) := G.comap (·.map (sect i)) fun _ _ => map_subset_map.2

theorem isIn_single {G : Cx Ω _} (g : G.In C.cls) : (single i G).In (C.comap (sect i)).cls := fun m S =>
  (CoinSiteAssignment.cls_iff _).2 fun k => ((CoinSiteAssignment.cls_iff _).1 (g m _) (i, k)).imp_right (by simpa using! id)

theorem h_single (p : 0 < γ) {G : Cx Ω _} (g : G.In C.cls) (θ t) :
    ((cond C).at (turned γ θ (sect i)) ∅).h t (obj C G) = ((cond (C.comap (sect i))).at (turned γ θ (.refl _)) ∅).h t (obj _ (single i G)) := by
  rw [h_at g (isHeavy_vertex_add_const p ..).stable, h_at (isIn_single g) (isHeavy_vertex_add_const p ..).stable, on_empty, on_empty,
    CoinSiteAssignment.rank_comap (S₀ := ∅) (sect i) (isHeavy_vertex_add_const p ..).stable (isHeavy_vertex_add_const p (.refl _) univ univ (-θ * Complex.I)).stable (by simp)
      (by simp [weight, log_sect]) (by simp [weight]) g]
  simp only [union_empty, unit_empty, div_one]

variable (h n s γ θ A) in
def factors : Angle.Form (Q × Coin h n s) := ∑ i ∈ A, turned γ (θ i) (sect i)

@[simp] theorem factors_coins : (factors h n s γ θ A).coins = A ×ˢ univ := by ext; simp [factors]
theorem factors_insert (m : i ∉ A) : factors h n s γ θ (insert i A) = turned γ (θ i) (sect i) + factors h n s γ θ A := sum_insert m

theorem isHeavy_factors_of_pos (p : 0 < γ) : (factors h n s γ θ A).IsBlockProduct := .sum (fun _ => isHeavy_vertex_add_const p ..) fun _ _ n => by simp +contextual [disjoint_left, n]

theorem disjoint_factors (m : i ∉ A) : Disjoint (turned γ (θ i) (sect i)).coins (factors h n s γ θ A).coins := by simp +contextual [disjoint_left, m]

theorem prod_split (m : i ∉ A) (r) (S) (a : S ⊆ (turned γ (θ i) (sect i)).coins) (T) (b : T ⊆ (factors h n s γ θ A).coins) :
    r * ∏ j ∈ insert i A, e j (row j (S ∪ T)) = e i (row i S) * (r * ∏ j ∈ A, e j (row j T)) := by
  simp [subset_iff, -Prod.forall] at a b
  rw [prod_insert m, mul_left_comm, show row i (S ∪ T) = row i S by grind]; congr! 4 with j; grind

variable (γ θ e) in
def Limits : Prop := ∀ i, |θ i| ≤ 1 / 2 ∧ (eulerCentralCharge (turned γ (θ i) (.refl _)) (e i)).im = 0

theorem Limits.im (H : Limits γ θ e) (A r) : (eulerCentralCharge (factors h n s γ θ A) fun S => r * ∏ j ∈ A, e j (row j S)).im = 0 := by
  induction A using Finset.induction with
  | empty => simp [eulerCentralCharge, factors]
  | insert i A m ih =>
    rw [factors_insert m, evaluation_add_eq_mul (disjoint_factors m) (prod_split m r), Complex.mul_im, ih, mul_zero, zero_add]
    exact mul_eq_zero_of_left (by simpa [eulerCentralCharge, sum_sect, log_sect, -Complex.im_sum] using (H i).2) _

variable (γ r l c θ e C A V) in
structure Product : Prop where
  isIn (x) : (V x).In C.cls
  only (x m S) : (V x).sub m S = (V x).sub m (S ∩ A ×ˢ univ)
  pure : Pure (cond C) (factors h n s γ θ A) (fun S => r * ∏ j ∈ A, e j (row j S)) l c fun x => obj C (V x)

theorem product_one : Product γ 1 l (fun _ => 1) θ e C ∅ fun _ => Cx.one Ω _ := by
  have z (m S) : (Cx.one Ω (Finset (Q × Coin h n s))).h m S = if m = 0 then 1 else 0 := by
    have k (X : Ω.Sub Unit) : X.map (0 : Mat Unit Unit) = ⊥ := le_bot_iff.1 (Lin.Sub.map_le_iff.2 fun _ _ => by simp)
    rw [Cx.h_eq_sub]; simp only [Cx.bounds, k]; split <;> simp
  refine ⟨fun _ => .one, fun _ _ _ => rfl, by simp, fun S m => (tendsto_single fun _ => .one).2 ?_, Nil.zero.mono fun _ => ?_⟩
  · obtain rfl : S = ∅ := by simpa using m
    rw [Cx.euler, finsum_eq_single _ 0 (by simp +contextual [z]), z]; simpa using tendsto_const_nhds
  grw [dev_le_two_mul_mass_sub_deg, factors, sum_empty, Conditions.at, on_zero, deg_single .one, mass_single .one, Cx.size, finsum_eq_single _ 0 (by simp +contextual [z])]; simp

namespace Product
variable (H : Product γ r l c θ e C A V) (p : 0 < γ)
include H p

theorem size : Bdd l c fun x => C.size (V x) := H.pure.size (isHeavy_factors_of_pos p) H.isIn (by simpa only [factors_coins] using H.only)

theorem mul (m : i ∉ A) {G : ν → Cx Ω (Finset (Coin h n s))} {b} (P : Pure (cond (C.comap (sect i))) (turned γ (θ i) (.refl _)) (e i) l b fun x => obj _ (G x))
    (g : ∀ x, ((G x).comap (row i) (row i).mono).In C.cls) (o : ∀ x, ∃ Z, ((G x).In fun _ => On Z) ∧ (V x).In fun _ => On Zᶜ) :
    Product γ r l (fun x => c x * b x) θ e C (insert i A) fun x => (V x).mul ((G x).comap (row i) (row i).mono) := by
  have f (x) : C.Factors ((G x).comap (row i) (row i).mono) (V x) (turned γ (θ i) (sect i)).coins := ⟨g x, H.isIn x, fun _ _ => congrArg ((G x).sub _) (by ext; simp),
    fun k S => by rw [H.only, H.only x k (S \ _)]; congr 1; ext; simp; grind, (o x).imp fun _ o => ⟨fun _ _ => o.1 .., o.2⟩⟩
  have hU := isHeavy_vertex_add_const p (sect (I := Coin h n s) i) univ univ (-θ i * Complex.I)
  have hW := isHeavy_factors_of_pos (h := h) (n := n) (s := s) (θ := θ) (A := A) p
  have same (x) : single i ((G x).comap (row i) (row i).mono) = G x := by simp only [single, Cx.comap, row_sect]
  have P' : Pure (cond C) (turned γ (θ i) (sect i)) (e i <| row i ·) l b fun x => obj C ((G x).comap (row i) (row i).mono) := by
    refine ⟨P.pos, fun S u => (tendsto_single g).2 ?_, P.narrow.mono fun x => by simp only [dev, above, below, h_single p (g x), same, le_rfl]⟩
    obtain ⟨R, -, rfl⟩ := subset_map_iff.1 (by simpa using u : S ⊆ univ.map (sect i))
    refine ((tendsto_single fun x => same x ▸ isIn_single (g x)).1 (P.charge _ (by simp))).congr fun x => ?_
    congr 2; simp [CoinSiteAssignment.unit]
  have k (x) := (H.isIn x).mul (g x)
  refine ⟨k, fun x k S => ?_, fun x => mul_pos (H.pure.pos x) (P.pos x), fun S u => (tendsto_single k).2 ?_, ?_⟩
  · have : row i (S ∩ insert i A ×ˢ univ) = row i S := by ext; simp
    ext; simp [H.only x _ S, H.only x _ (S ∩ insert i A ×ˢ univ), this, product_inter_product, m]
  · rw [factors_insert m] at u
    rw [← mem_powerset, add_coins, powerset_union] at u
    obtain ⟨S, a, T, b, rfl⟩ := mem_sups.1 u
    rw [mem_powerset] at a b; rw [sup_eq_union]
    have d := (disjoint_factors m).mono a b
    rw [prod_split m r S a T b]
    refine (((tendsto_single g).1 (P'.charge S a)).mul ((tendsto_single H.isIn).1 (H.pure.charge T b))).congr fun x => ?_
    obtain ⟨Z, o, o'⟩ := o x
    have e {X : Cx Ω (Finset (Q × Coin h n s))} {S T} (e : ∀ m, X.sub m S = X.sub m T) : X.euler S = X.euler T := by simp only [Cx.euler, Cx.h, Cx.cycles, Cx.bounds, e]
    have := (disjoint_factors m).mono_right b
    rw [Cx.euler_mul fun _ _ => (On.indep_compl (o ..) (o' ..)).symm,
      e (X := V x) (S := S ∪ T) (T := T) fun _ => by rw [(f x).sdiff, union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 a, this.sdiff_eq_right, empty_union],
      e (S := S ∪ T) (T := S) fun _ => by rw [(f x).inter, union_inter_distrib_right, inter_eq_left.2 a, disjoint_iff_inter_eq_empty.1 this.symm, union_empty],
      CoinSiteAssignment.unit.eq_1 _ (S ∪ T), prod_union d, CoinSiteAssignment.unit, CoinSiteAssignment.unit]; ring
  refine ((P'.bdd hU.stable).prod (H.size p) fun _ => C.size_nonneg _).comm.nil fun ε q => ?_
  obtain ⟨M, pM, le⟩ := C.exists_tails_mul hU.stable hW.stable (fun _ n => ite_eq_right n) (fun S n => ite_eq_right fun r => n ((disjoint_factors m).mono_right r).symm) q
  refine ⟨_, (H.pure.narrow.prod (P'.bdd hU.stable) fun _ => mass_nonneg ..).add ((P'.narrow.prod (H.size p) fun _ => C.size_nonneg _).comm.mul pM), fun x => ?_⟩
  rw [factors_insert m]; simp only [Conditions.at, on_empty]
  rw [weight_add (disjoint_factors m), dev_cond_eq_tails (k x) (hU.stable.mul _ hW.stable), dev_cond_eq_tails (g x) hU.stable, dev_cond_eq_tails (H.isIn x) hW.stable, mass_cond (g x) hU.stable]
  linear_combination le _ _ (f x)
end Product

theorem Product.act (H : Product γ r l c θ e C (insert i A) V) (m : i ∉ A) (S : Slow γ h s d) (lim : Limits γ θ e) (u : C.μ = fun _ => μ) {Z : ν → _} {B : ν → _}
    {ω : ∀ x, Oper Ω (B x) _ _} (o : ∀ x, CubeSample γ (η x) (Z x) (C.comap (sect i)) (ω x)) (z : ∀ x, Disjoint (Z x) C.all) (g : ∀ x, (V x).In fun _ => On (Z x)ᶜ)
    (t : Tendsto η l (𝓝 0)) (v) :
    Product γ (r * rate γ μ (e i) v) l c θ e (C.drop (univ.map (sect i))) A fun x => (((ω x).test v).relabel (sect i)).act (V x) := by
  have w (R : Finset _) : (scaled γ μ (sect i) v).on ((low v).map (sect i)) (R.map (sect i)) = (scaled γ μ (.refl _) v).on (low v) R := by
    simp [on, log_sect, ← Finset.map_sdiff]
  have k (x) := ((o x).correct (μ := μ) (by simp [funext_iff, u]) v).relabel (sect i) rfl (z x) (stable_on (isHeavy_vertex_add_const S.pos ..).stable _) fun R _ => w R
  refine ⟨fun x => (k x).isIn (H.isIn x), fun x j R => ?_, ?_⟩
  · dsimp only; congr! 4 with a; rw [H.only, H.only x _ (_ ∪ _)]; congr 1; ext; simp; grind
  have P := H.pure; rw [factors_insert m] at P
  have hW := isHeavy_factors_of_pos (h := h) (n := n) (s := s) (θ := θ) (A := A) S.pos
  have dis : Disjoint (univ.map (sect i)) (factors h n s γ θ A).coins := by simpa using disjoint_factors (γ := γ) (θ := θ) m
  have := P.act (isHeavy_vertex_add_const S.pos ..) hW (disjoint_factors m) (prod_split m r) (lim.im A r) (isHeavy_vertex_add_const S.pos ..) (by simp) (by simp) ?_ (by simp) k
    (fun x j R => ⟨H.isIn x j R, g x j R⟩) ((H.size S.pos).small (fun _ => C.size_nonneg _) t)
  · rw [show (turned γ (θ i) (sect (I := Coin h n s) i)).coins = univ.map (sect i) by simp] at this
    convert this using 2; simp only [sum_sect, Weight.val, w, row_sect, rate]; ring
  have st (P T) := stable_add (isHeavy_vertex_of_pos (sect (I := Coin h n s) i) P T S.pos).stable hW.stable (dis.mono_left (by simp))
  obtain ⟨_, _⟩ := abs_le.1 (lim i).1
  rw [add_right_comm, add_right_comm _ (const _), at_add_const _ (st ..), at_add_const _ (st ..), at_congr _ (T := (low v).map (sect i)) (by simp +contextual)]
  exact (moves_rot_rot (S.moves _ (sect i) hW dis _ _ _) _ _).mono (by simp [-Real.log_pow]; linarith) (by simp [-Real.log_pow]; linarith)

theorem Product.chain (S : Slow γ h s d) (lim : Limits γ θ e) (t : Tendsto η l (𝓝 0)) {Z : ν → Q → _} {B : ν → _} {ω : ∀ x, Q → Oper Ω (B x) _ _} {w : Q → Vertex h n s}
    (pw : ∀ x, Pairwise fun i j => Disjoint (Z x i) (Z x j)) {L : List Q} (nd : L.Nodup) (dis : ∀ i ∈ L, i ∉ A) (u : C.μ = fun _ => μ) {X : ν → Cx Ω _}
    (o : ∀ i ∈ L, ∀ x, CubeSample γ (η x) (Z x i) (C.comap (sect i)) (ω x i) ∧ Disjoint (Z x i) C.all ∧ ∀ m S, On (Z x i)ᶜ ((X x).sub m (S, w)))
    (H : Product γ r l c θ e C (L.toFinset ∪ A) fun x => (X x).comap (·, w) (monotone_id.prodMk monotone_const)) :
    Product γ (r * ∏ i ∈ L.toFinset, rate γ μ (e i) (w i)) l c θ e (C.drop (L.toFinset ×ˢ univ)) A
      fun x => (chain (fun i => lift i (ω x i)) L (X x)).comap (·, w) (monotone_id.prodMk monotone_const) := by
  induction L generalizing C X r with
  | nil => simpa using! H
  | cons i L ih =>
    rw [List.nodup_cons] at nd; rw [List.forall_mem_cons] at o dis; rw [List.toFinset_cons, insert_union] at H
    have := ih (C := C.drop (univ.map (sect i))) (X := fun x => (lift i (ω x i)).act (X x)) nd.2 dis.2 u (fun j m x => ?_)
      (H.act (by simp [nd.1, dis.1]) S lim u (fun x => (o.1 x).1) (fun x => (o.1 x).2.1) (fun x => (o.1 x).2.2) t (w i))
    · rw [drop_drop, show L.toFinset ×ˢ univ ∪ univ.map (sect i) = (i :: L).toFinset ×ˢ (univ : Finset (Coin h n s)) by ext; simp [or_comm], mul_assoc,
        ← prod_insert (f := fun i => rate γ μ (e i) (w i)) (by simpa using nd.1), ← List.toFinset_cons] at this
      exact this
    obtain ⟨a, b, c⟩ := o.2 j m x
    have ne : j ≠ i := by grind
    refine ⟨by convert a using 1; apply coins_ext <;> funext k <;> simp [ne], b.mono_right all_drop, fun m R =>
      Class.inf _ (Class.right _ (On.compl ((o.1 x).1.on_sub _) ((pw x ne).union_right (b.mono_right ?_)))) (Class.inter _ fun _ => Class.comap _ (c ..))⟩
    exact Set.iUnion₂_subset fun k _ => Set.subset_union_left.trans (C.subset_all _)

theorem Product.tendsto (H : Product γ r l c θ e C ∅ V) : Tendsto (fun x => (V x).h 0 ∅ / c x) l (𝓝 r) := by
  refine tendsto_of_nil (g := fun x => (V x).euler ∅) H.pure.pos (by simpa using (tendsto_single H.isIn).1 (H.pure.charge ∅ (by simp)))
    ((H.pure.narrow.mul zero_le_two).mono fun x => ?_)
  have := abs_deg_sub_le ((cond C).σ (.single ∅)) (obj C (V x))
  rw [deg_single (H.isIn x), Z_single (H.isIn x), unit_empty, div_one, div_one, Complex.ofReal_re] at this
  grw [this, factors, sum_empty, Conditions.at, on_zero, dev]; gcongr 2 * (?_ + ?_); exacts [above_anti _ _ zero_le_one, below_mono _ _ (by simp)]

end SteinbergForms.Descent.Sample
