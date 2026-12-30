import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.NewtonInequality

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

theorem exists_two {α : Sort*} {p : Bool → α → Set Site → Prop} {T : Set Site} (c : T.Countable)
    (h : ∀ k (T : Set Site), T.Countable → ∃ a U, U.Countable ∧ Disjoint T U ∧ p k a U) :
    ∃ (a : Bool → α) (U : Bool → Set Site), ∀ k, (U k).Countable ∧ Disjoint T (U k) ∧ Disjoint (U k) (U !k) ∧ p k (a k) (U k) := by
  obtain ⟨a, U, u, d, x⟩ := h true T c
  obtain ⟨b, V, v, e, y⟩ := h false _ (c.union u)
  rw [disjoint_union_left] at e
  exact ⟨(cond · a b), (cond · U V), Bool.forall_bool.2 ⟨⟨v, e.1, e.2.symm, y⟩, u, d, e.2, x⟩⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

structure Roof (𝓛 : Legs S j) (θ η : ℝ) (X : Bool → Sys (Fun E)) (Z R : Sys (Fun E)) where
  U : Bool → Set Site
  (W Q : Set Site)
  F : Bool → (Fun E).Sub Unit
  (N C : E.Sub Unit)
  A : (Fun E).Sub Unit
  Y : Bool → E.Sub Unit
  countable : (U true ∪ U false ∪ W ∪ Q).Countable
  apart : Disjoint (U true) (U false) ∧ Disjoint (U true ∪ U false) (W ∪ Q) ∧ Disjoint W Q
  on_side (k) : On (U k) (F k) ∧ On (U k ∪ W ∪ Q) (Y k)
  on_rest : On W N ∧ On W A ∧ On (U true ∪ U false ∪ W ∪ Q) C
  mem (k) : Y k ≤ C
  le : C ≤ N
  side (k) : sys ⊤ (F k) = X k
  aux : sys (Fun.const E N) A = Z
  top : sys (Fun.const E C) (F true ⊔ F false ⊔ A) = R
  over_side (k) : (X k).Over (surface S j).const (surface S j).field
  over_aux : Z.Over (surface S j).const (surface S j).field
  good : 𝓛.Likely η fun u => ∀ k, Generates 𝓛.toHuge u θ η (Y k) N (F k ⊔ A)

variable {𝓛 : Legs S j} {θ η η' ε Λ : ℝ} {X X' : Bool → Sys (Fun E)} {Z Z' R R' M : Sys (Fun E)}

omit [Complete E] [IsRich E] in
theorem sys_const_mul {N N' : E.Sub Unit} {A A'} (T) (n : On T N := by sites) (a : On T A := by sites) (n' : On Tᶜ N' := by sites) (a' : On Tᶜ A' := by sites) :
    sys (Fun.const E N) A * sys (Fun.const E N') A' = sys (Fun.const E (N ⊓ N')) (A ⊔ A') := by
  rw [sys_mul ((Fun.const E).on n) a ((Fun.const E).on n') a', Hom.map_inf]

omit [Complete E] [IsRich E] in
theorem sys_top_mul {N : E.Sub Unit} {A F} (T) (f : On T F := by sites) (n : On Tᶜ N := by sites) (a : On Tᶜ A := by sites) :
    sys ⊤ F * sys (Fun.const E N) A = sys (Fun.const E N) (F ⊔ A) := by rw [sys_mul (Class.top _) f ((Fun.const E).on n) a, top_inf_eq]

namespace Roof
variable (ρ : Roof 𝓛 θ η X Z R)

theorem field (k) : (surface S j).field (ρ.F k ⊔ ρ.A) :=
  (surface S j).field.sup (Sys.over_sys.1 ((ρ.side k).symm ▸ ρ.over_side k)).2.1 (Sys.over_sys.1 (ρ.aux.symm ▸ ρ.over_aux)).2.1

def move (g : Equiv.Perm Site) : Roof 𝓛 θ η X Z R where
  U k := g '' ρ.U k
  W := g '' ρ.W
  Q := g '' ρ.Q
  F k := perm g (ρ.F k)
  N := perm g ρ.N
  C := perm g ρ.C
  A := perm g ρ.A
  Y k := perm g (ρ.Y k)
  countable := by simpa only [image_union] using ρ.countable.image g
  apart := by simpa only [← image_union, disjoint_image_iff g.injective] using ρ.apart
  on_side k := ⟨On.image (ρ.on_side k).1 g, by simpa only [image_union] using On.image (ρ.on_side k).2 g⟩
  on_rest := ⟨On.image ρ.on_rest.1 g, On.image ρ.on_rest.2.1 g, by simpa only [image_union] using On.image ρ.on_rest.2.2 g⟩
  mem k := (perm g).mono (ρ.mem k)
  le := (perm g).mono ρ.le
  side k := .trans (by simpa using sys_perm g ⊤ (ρ.F k)) (ρ.side k)
  aux := by rw [SitedFieldEmbedding.map_perm, sys_perm, ρ.aux]
  top := by rw [SitedFieldEmbedding.map_perm, ← Hom.map_sup, ← Hom.map_sup, sys_perm, ρ.top]
  over_side := ρ.over_side
  over_aux := ρ.over_aux
  good := ρ.good.mono fun _ h k => by simpa only [Hom.map_sup] using (h k).perm g

include ρ

theorem mul (σ : Roof 𝓛 θ η' X' Z' R') (p : 0 < θ) : Nonempty (Roof 𝓛 θ (η + η') (fun k => X k * X' k) (Z * Z') (R * R')) := by
  obtain ⟨σ, d⟩ : ∃ σ : Roof 𝓛 θ η' X' Z' R', Disjoint (ρ.U true ∪ ρ.U false ∪ ρ.W ∪ ρ.Q) (σ.U true ∪ σ.U false ∪ σ.W ∪ σ.Q) :=
    let ⟨g, d⟩ := Site.exists_disjoint σ.countable ρ.countable; ⟨σ.move g, by simpa only [image_union, move] using d⟩
  have all {η X Z R} (ρ : Roof 𝓛 θ η X Z R) {T} (l : ρ.U true ∪ ρ.U false ∪ ρ.W ∪ ρ.Q ⊆ T) :
      (∀ k, On T (ρ.F k)) ∧ (∀ k, On T (ρ.Y k)) ∧ On T ρ.N ∧ On T ρ.A ∧ On T ρ.C := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, _⟩ := And.intro (ρ.on_side true) (And.intro (ρ.on_side false) ρ.on_rest)
    simp only [Bool.forall_bool]; and_intros <;> sites
  obtain ⟨⟨f, y, n, a, c⟩, f', y', n', a', c'⟩ := And.intro (all ρ subset_rfl) (all σ d.subset_compl_left)
  refine ⟨fun k => ρ.U k ∪ σ.U k, ρ.W ∪ σ.W, ρ.Q ∪ σ.Q, fun k => ρ.F k ⊔ σ.F k, ρ.N ⊓ σ.N, ρ.C ⊓ σ.C, ρ.A ⊔ σ.A, fun k => ρ.Y k ⊓ σ.Y k,
    (ρ.countable.union σ.countable).mono (le_of_eq (by ac_rfl)), ?_, fun k => ⟨Class.sup _ (On.inl (ρ.on_side k).1) (On.inr (σ.on_side k).1),
      On.mono (Class.inf _ (On.inl (ρ.on_side k).2) (On.inr (σ.on_side k).2)) (le_of_eq (by ac_rfl))⟩,
    ⟨Class.inf _ (On.inl ρ.on_rest.1) (On.inr σ.on_rest.1), Class.sup _ (On.inl ρ.on_rest.2.1) (On.inr σ.on_rest.2.1),
      On.mono (Class.inf _ (On.inl ρ.on_rest.2.2) (On.inr σ.on_rest.2.2)) (le_of_eq (by ac_rfl))⟩,
    fun k => inf_le_inf (ρ.mem k) (σ.mem k), inf_le_inf ρ.le σ.le, fun k => ?_, ?_, ?_, fun k => (ρ.over_side k).mul (σ.over_side k), ρ.over_aux.mul σ.over_aux,
    (ρ.good.and σ.good).mono fun u h k => sup_sup_sup_comm (ρ.F k) .. ▸
      (h.1 k).mul p (ρ.field k) (h.2 k) (σ.field k) _ (y k) n (Class.sup _ (f k) a) (y' k) n' (Class.sup _ (f' k) a')⟩
  · obtain ⟨⟨_, _, _⟩, _, _, _⟩ := And.intro ρ.apart σ.apart
    clear f y n a c f' y' n' a' c' all
    and_intros <;> sites
  · simpa only [ρ.side, σ.side, inf_idem] using (sys_mul (Class.top _) (f k) (Class.top _) (f' k)).symm
  · rw [← sys_const_mul _ n a n' a', ρ.aux, σ.aux]
  · rw [sup_sup_sup_comm (ρ.F true), sup_sup_sup_comm _ _ ρ.A,
      ← sys_const_mul _ c (Class.sup _ (Class.sup _ (f _) (f _)) a) c' (Class.sup _ (Class.sup _ (f' _) (f' _)) a'), ρ.top, σ.top]

theorem exists_sub (p : 0 < θ) (e : η < 1) : ∃ K : Sys (Fun E), (surface S j).const K.source ∧ (X true * K).IsSub (surface S j).const R ∧
    R.IsSub (surface S j).const (X true * (X false * Z)) ∧ (1 - η) * (X false * Z).rank ≤ K.rank := by
  obtain ⟨u, -, h⟩ := ρ.good.exists e
  replace h := (h false).mul_excess_const_le p (ρ.field _)
  obtain ⟨U, W, Q, F, N, C, A, Y, _, ⟨_, _, _⟩, o, ⟨_, _, _⟩, m, l, s, rfl, rfl⟩ := ρ
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (o true) (o false)
  dsimp only at h
  refine ⟨sys (Fun.const E (Y false)) (F false ⊔ A), by simp, ?_⟩
  rw [← s, ← s, sys_top_mul (U true), sys_top_mul (U false), sys_top_mul (U true), sup_assoc]
  exact ⟨Sys.isSub_sys (const_mem ..) ((Fun.const E).mono (m _)) _, Sys.isSub_sys (const_mem ..) ((Fun.const E).mono l) _, by simpa only [Sys.rank_sys]⟩

theorem rank_mem (p : 0 < θ) (e : η ≤ 2⁻¹) : R.rank ∈ Icc (2⁻¹ * (X true * (X false * Z)).rank) (X true * (X false * Z)).rank := by
  obtain ⟨K, -, a, b, r⟩ := ρ.exists_sub p (by linarith)
  refine ⟨le_trans ?_ a.rank_le, b.rank_le⟩
  have := (X true).rank_nonneg; have := (X false * Z).rank_nonneg
  rw [Sys.rank_mul (X true), Sys.rank_mul (X true)]
  linear_combination (X true).rank * (r + (X false * Z).rank * e)

theorem «over» (p : 0 < θ) (e : η ≤ 2⁻¹) : R.Over (surface S j).const (surface S j).field :=
  let ⟨_, _, _, b, _⟩ := ρ.exists_sub p (by linarith)
  have o := (ρ.over_side true).mul ((ρ.over_side false).mul ρ.over_aux)
  b.over o (by linarith [(ρ.rank_mem p e).1, o.pos])

theorem le_hull (p : 0 < θ) (e : η ≤ 2⁻¹) (m : M.Over (surface S j).const (surface S j).field) (l : 0 ≤ Λ) :
    (1 - η) * (M * X true).hull (surface S j).const Λ ≤ (M * R).hull (surface S j).const Λ := by
  obtain ⟨K, k, a, b, r⟩ := ρ.exists_sub p (by linarith)
  have x := m.mul (ρ.over_side true)
  have h := (Sys.unnormalizedHull_le_mul (surface S j).rich x.source k l).trans (mul_assoc M .. ▸ (a.mul_left m.source).raw_le_raw l)
  have := m.pos; have := x.pos
  have := Sys.hull_nonneg (X := M * X true) (k := (surface S j).const) l; have := Sys.hull_nonneg (X := M * R) (k := (surface S j).const) l
  grw [x.raw_eq_rank_mul_hull, (m.mul (ρ.over p e)).raw_eq_rank_mul_hull, ← r, Sys.rank_mul M R, b.rank_le] at h
  refine le_of_mul_le_mul_left ?_ (x.mul ((ρ.over_side false).mul ρ.over_aux)).pos
  simp only [Sys.rank_mul] at h ⊢
  linarith only [h]

end Roof

theorem exists_roof_one_direction {s : Bool → _} {V} {n : ℕ} {T : Bool → Sys (Fun E)} (x : ∀ k, (T k).Over (surface S j).const (surface S j).field) (p : 0 < θ) (e0 : 0 ≤ ε)
    (time : n * (prod S j V).rank ≤ 1) (h : ∀ k, 𝓛.Cuttable ε η θ n (T k * prod S j (s k)) (prod S j V)) :
    ∃ (R : _) (_ : Roof 𝓛 θ (2 * η) (fun k => prod S j (s k)) (T true * T false) R),
      Sys.IsCut (surface S j).const (prod S j V) n (2 * ε) R (prod S j (s true) * (prod S j (s false) * (T true * T false))) := by
  choose F U cu _ du f ef using exists_two countable_empty fun k _ => exists_block S j (s k)
  have c := (cu true).union (cu false)
  choose N W cw dw dw' A om oa ea using exists_two (p := fun k N W => ∃ A, On W N ∧ On W A ∧ sys (Fun.const E N) A = T k) c fun k _ c =>
    let ⟨N, A, U, u, d, h⟩ := exists_rep (x k) c; ⟨N, U, u, d, A, h⟩
  replace c := c.union ((cw true).union (cw false))
  obtain ⟨B, P, cp, d, ob, eb⟩ := exists_block S j V c
  obtain ⟨g, spare, -⟩ := exists_spare ℕ c cp c d
  obtain ⟨Q, cq, dq, iq⟩ : ∃ Q : Set Site, Q.Countable ∧ Disjoint _ Q ∧ ∀ l, g l '' P ⊆ Q :=
    ⟨_, countable_iUnion fun l => cp.image (g l), disjoint_iUnion_right.2 spare.shared, subset_iUnion (g · '' P)⟩
  have sub (k) : U k ∪ W k ⊆ U true ∪ U false ∪ (W true ∪ W false) := union_subset_union (by cases k <;> simp) (by cases k <;> simp)
  have uw (k l) : Disjoint (U k) (W l) := (dw l).mono_left (by cases k <;> simp)
  have half (k) : sys (Fun.const E (N k)) (F k ⊔ A k) = T k * prod S j (s k) := by
    rw [mul_comm, ← ef, ← ea, sys_top_mul _ (f k) (On.compl (om k) (uw k k)) (On.compl (oa k) (uw k k))]
  have ok (k) : On (U k ∪ W k) (F k ⊔ A k) := Class.sup _ (On.inl (f k)) (On.inr (oa k))
  choose J le oj share good using fun k => h k ⟨spare, On.mono (On.inr (om k)) (sub k), On.mono (ok k) (sub k), ob, half k, eb⟩
  replace oj (k) := oj k (U k ∪ W k ∪ P) (On.inl (On.inr (om k))) (Class.sup _ (On.inl (ok k)) (On.inr ob))
  have oy (k) : On (U k ∪ W k ∪ Q) (cut g (J k) (.range n) (N k)) :=
    on_cut (spare.toCopies.mono (sub k) subset_rfl) (oj k) (On.inl (On.inr (om k))) subset_union_left fun l _ => (iq l).trans subset_union_right
  have both (k) : N k ⊓ N (!k) = N true ⊓ N false ∧ A k ⊔ A (!k) = A true ⊔ A false ∧ W k ∪ W (!k) = W true ∪ W false := by
    cases k <;> simp [inf_comm, sup_comm, union_comm]
  have n' : On (W true ∪ W false) (N true ⊓ N false) := Class.inf _ (On.inl (om _)) (On.inr (om _))
  have a' : On (W true ∪ W false) (A true ⊔ A false) := Class.sup _ (On.inl (oa _)) (On.inr (oa _))
  have uw' (k) := (uw k true).union_right (uw k false)
  have b : Blade (prod S j (s true) * (prod S j (s false) * (T true * T false))) _ _ P (N true ⊓ N false) (F true ⊔ F false ⊔ (A true ⊔ A false)) B g :=
    ⟨spare, On.inr n', Class.sup _ (On.inl (Class.sup _ (On.inl (f _)) (On.inr (f _)))) (On.inr a'), ob, by
      rw [← ef, ← ef, ← ea, ← ea, sys_const_mul _ (om true) (oa true) (On.compl (om false) (dw' true)) (On.compl (oa false) (dw' true)),
        sys_top_mul _ (f false) (On.compl n' (uw' _)) (On.compl a' (uw' _)),
        sys_top_mul _ (f true) (On.compl n' (uw' _)) (Class.sup _ (On.compl (f false) (du true)) (On.compl a' (uw' _))), sup_assoc], eb⟩
  have oj' (k) : On (_ ∪ P) (J k ⊓ N !k) := Class.inf _ (On.mono (oj k) (union_subset_union_left _ (sub k))) (On.inl (On.mono (On.inr (om _)) (sub !k)))
  have share (k) : exc (Fun.const E (J k ⊓ N !k)) (F true ⊔ F false ⊔ (A true ⊔ A false) ⊔ B) ≤
      ε * ((T k * prod S j (s k)).rank * (prod S j V).rank) * (T (!k) * prod S j (s !k)).rank := by
    have d : Disjoint (U k ∪ W k ∪ P) (U (!k) ∪ W !k) :=
      (((du k).union_right (uw ..)).union_left ((uw ..).symm.union_right (dw' k))).union_left (d.mono_left (sub _)).symm
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (share k) (Sys.rank_nonneg _))
    rw [← half, ← Sys.rank_sys (Fun.const E (J k)), ← Sys.rank_mul,
      sys_const_mul _ (oj k) (Class.sup _ (On.inl (ok k)) (On.inr ob)) (On.compl (On.inr (om _)) d) (On.compl (ok _) d), Sys.rank_sys]
    cases k <;> simp only [Bool.not_true, Bool.not_false] <;> congr 1 <;> ac_rfl
  have o := Class.sup _ (oj' true) (oj' false)
  refine ⟨_, ⟨U, _, Q, F, _, cut g _ (.range n) (N true ⊓ N false), _, fun k => cut g (J k) (.range n) (N k) ⊓ N !k, c.union cq,
    ⟨du true, ((dw _).union_right (dw _)).union_right (dq.mono_left subset_union_left), dq.mono_left subset_union_right⟩,
    fun k => ⟨f k, (both k).2.2 ▸ Class.inf _ (On.mono (oy k) (by gcongr; simp)) (On.inl (On.inr (On.inr (om _))))⟩,
    ⟨n', a', on_cut spare.toCopies o (On.inl b.source) subset_union_left fun l _ => (iq l).trans subset_union_right⟩,
    fun k => ?_, cut_le, ef, ?_, rfl, fun _ => over_prod .., (x _).mul (x _),
    ((Legs.Likely.all good).of_le (by simp)).mono fun u h k => ?_⟩, b.isCut o (const_mem ..) le_rfl ?_⟩
  · refine le_cut_iff.2 ⟨(both k).1 ▸ inf_le_inf_right _ cut_le, fun l m => le_trans ?_ ((perm (g l)).mono (show J k ⊓ N (!k) ≤ _ by cases k <;> simp))⟩
    rw [Hom.map_inf, (on_iff c).1 (On.mono (On.inr (om _)) (sub !k)) _ (spare.fix l)]
    exact inf_le_inf_right _ (cut_le_act m)
  · rw [← sys_const_mul _ (om true) (oa true) (On.compl (om false) (dw' true)) (On.compl (oa false) (dw' true)), ea, ea]
  · have d : Disjoint (U k ∪ W k ∪ Q) (W !k) := ((uw ..).union_left (dw' k)).union_left (dq.mono_left (subset_union_right.trans (sub _))).symm
    rw [← (both k).1, ← (both k).2.1, ← sup_assoc]
    exact ((h k).mul p (Sys.over_sys.1 (half k ▸ (x k).mul (over_prod ..))).2.1 (.self p) (Sys.over_sys.1 (ea _ ▸ x !k)).2.1 _ (oy k) (On.inl (On.inr (om k))) (On.inl (ok k))
      (On.compl (om _) d) (On.compl (om _) d) (On.compl (oa _) d)).mono p le_rfl (by linarith [(good k).nonneg])
  grw [Hom.map_sup, excess_sup_le₂, share, share]
  have := mul_le_mul_of_nonneg_right time (mul_nonneg e0 (prod S j (s true) * (prod S j (s false) * (T true * T false))).rank_nonneg)
  simp only [Sys.rank_mul, Bool.not_true, Bool.not_false] at this ⊢
  linarith only [this]

end RankTwoForms.Heights.Cuts
