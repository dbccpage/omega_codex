import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.RemainderRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {B D h α α₀ : ∀ i, Deg (C i).H} {x ξ : ℝ}

theorem Within.abs₀ (w : Within 𝒰 C B (-x) x D) : Slight 𝒰 C fun i => |(D i).1 - (B i).1| - x • (C i).e.1 := by
  simpa using Within.abs (a := 0) (x := x) (B := B) (D := D) (𝒰 := 𝒰) (by simpa)

theorem IsTest.isDeepTest {Z t} (test : IsTest 𝒰 C Z h t) (am : ∀ i, IsAmple (C i).A (h i)) : Ranks.IsDeepTest 𝒰 (L := fun i => (C i).stage (Z i) (am i)) t := by
  refine ⟨test.add.mono fun i add _ _ _ e x y z => add e ((member_iff (am i)).1 x) ((member_iff (am i)).1 y) ((member_iff (am i)).1 z), fun Q deep ε pos => ?_⟩
  obtain ⟨_, mem⟩ := (deep 1 one_pos).exists
  filter_upwards [test.norm (E := Q) (fun ε p => (deep ε p).mono fun _ k => k.mono fun _ => And.right) (mem.mono fun i k => (member_iff (am i)).1 k.1) ε pos] with i l
  rwa [one_mul] at l

theorem IsNearby.based : IsNearby 𝒰 C x h → ∃ B, Based 𝒰 C x 1 2 B h
  | ⟨_, B, m, w⟩ => ⟨B, based_of_slight m w.1 zero_le_one one_le_two (by simpa using w.abs₀)⟩

theorem Based.twist (b : Based 𝒰 C x 1 2 B h) (one : ξ ≤ 1) (dom : ∀ᶠ i in 𝒰, Dom (C i).A (ξ • h i) (α i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • (C i).q) (α₀ i))
    (s : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) {n : ℕ} (l : (1 : ℝ) ≤ n) : Based 𝒰 C x 2⁻¹ (n * 2 + 1) (n • B + α₀) (n • h + α) := by
  refine ⟨((b.nsmul n).1.and dom).mono fun i ⟨m, _, e⟩ => (m.add (w' := -2⁻¹) (k' := 2⁻¹) ⟨?_, ?_⟩).mono, (b.2.and dom).mono fun i ⟨m, e, _⟩ => ?_, ((b.nsmul n).3.add s).le fun i y => ?_⟩
  · convert e.1 using 1; module
  · convert add_mem e.2 ((C i).A.nef.smul_mem (r := 2⁻¹) (by simp) (C i).q_le) using 1; module
  · simpa only [Nat.cast_smul_eq_nsmul] using! (e.of_le m (one.trans l)).1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.abs_apply, Submodule.coe_add, Pi.smul_apply, smul_eq_mul]
  grw [add_sub_add_comm, abs_add_le]; linarith [show x * (C i).e.1 y ≤ (x • (C i).e.1)⁺ y from le_posPart _]

theorem IsImage.rank_le {K N η a ε β R₀ Z} {σ : (∀ i, (C i).Mod) → ℝ} {am : ∀ i, IsAmple (C i).A (h i)} (im : IsImage 𝒰 C K η a x ε β R₀) {A R A' R' : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}
    (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage ((Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))) i) (am i)) N σ) (f : ∀ i, (A i).IsFinite) (f' : ∀ i, (A' i).IsFinite)
    (b : Bounded N 𝒰 h fun i => (A' i).sp (R' i)) (p : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ i in 𝒰, ∃ B, (C i).InNefDegreeRange 2⁻¹ (K - 1) B ∧
      (C i).Pair (4 * η) a (K * x) B ((A i).row (n • h i)) ((R i).row (n • h i)) ∧ (C i).Pair (4 * η) a (K * x) B ((A' i).row (n • h i)) ((R' i).row (n • h i))) :
    |σ (fun i => (A i).sp (R i)) - σ fun i => (A' i).sp (R' i)| ≤ 2 * (N * (N * (8 * ε))) := by
  have some i : ∃ (T : (C i).Mod) (u : (A i).sp (R i) ⟶ T) (v : (A' i).sp (R' i) ⟶ T), (C i).IsTight K (4 * η) a (K * x) ε → ∀ ⦃B D⦄, (C i).InNefDegreeRange 2⁻¹ (K - 1) B →
      (C i).Pair (4 * η) a (K * x) B ((A i).row D) ((R i).row D) → (C i).Pair (4 * η) a (K * x) B ((A' i).row D) ((R' i).row D) → isoError (u.app D) + isoError (v.app D) ≤ 8 * ε := by
    by_cases s : (C i).IsTight K (4 * η) a (K * x) ε
    exacts [let ⟨_, u, v, k⟩ := s.exists_maps (f i) (f' i) (R i) (R' i); ⟨_, u, v, fun _ => k⟩, ⟨_, 𝟙 _, 0, s.elim⟩]
  choose T u v near using some
  replace near := (im.tight.and ((Finset.eventually_all _).2 p)).mono fun i k n m => have p := (k.2 n m).choose_spec; near i k.1 p.1 p.2.1 p.2.2
  have l := near.mono fun _ k n m => le_of_add_le_of_nonneg_left (k n m) (isoError_nonneg _)
  have l' := near.mono fun _ k n m => le_of_add_le_of_nonneg_right (k n m) (isoError_nonneg _)
  have one := abs_le.1 (rank_map r u l ((bounded_iff u l).2 ((bounded_iff v l').1 b)))
  rw [abs_le]; constructor <;> linarith [abs_le.1 (rank_map r v l' b)]

theorem IsInner.rank_twist {K N : ℕ} {η a : ℝ} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))} {σ : (∀ i, (C i).Mod) → ℝ} {am : ∀ i, IsAmple (C i).A (h i)}
    (inner : IsInner K η a 𝒰 C) (x0 : 0 ≤ x) (narrow : 4 * (K * x) ≤ a) {A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}
    (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N σ) (fin : ∀ i, (A i).IsFinite) (b : Bounded N 𝒰 h fun i => ((C i).quot a).twist (α i))
    (based : ∀ n ∈ Finset.Icc 1 N, ∃ B, Based 𝒰 C x 2⁻¹ (K - 2) B (n • h + α))
    (rows : ∀ n ∈ Finset.Icc 1 N, ∃ S T, Within 𝒰 C (n • h + α) (-x) x S ∧ Within 𝒰 C (n • h + α) (a - x) (a + x) T ∧
      ∀ᶠ i in 𝒰, (A i).row (n • h i) = (C i).Γ.row (S i) ∧ (R i).row (n • h i) = (C i).Rel.row (T i)) :
    |σ (fun i => (A i).sp (R i)) - σ fun i => ((C i).quot a).twist (α i)| ≤ N * (N * (12 + 16 * (17 + 5 * lipschitzCostConstant d K))) * η := by
  have im := inner.isImage (R := fun i => shift (C i).Rel (a • (C i).e)) x0 narrow fun _ _ => rfl
  have := inner.le; have := inner.small
  have some i : ∃ f : (shift (C i).Γ (α i)).sp (shift (shift (C i).Rel (a • (C i).e)) (α i)) ⟶ ((C i).quot a).twist (α i),
      ∀ D, isoError (f.app D) = isoError (((C i).toQuot a).app (D + α i)) := by
    obtain ⟨e⟩ := nonempty_shift (C i).finite (shift (C i).Rel (a • (C i).e)) (α i)
    exact ⟨e.hom ≫ (GrMod.twistF _ _ (α i)).map ((C i).toQuot a), fun D => isoError_iso_comp ((GrMod.eval _ _ D).mapIso e).hom (((C i).toQuot a).app (D + α i))⟩
  choose f e using some
  have last : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ 12 * η :=
    (Finset.eventually_all _).2 fun n m => (inner.toQuot_le x0 narrow (based n m).choose_spec.mono).mono fun i => (e i (n • h i)).trans_le
  have c := (bounded_iff f last).2 b
  have two := rank_map r f last c
  have three := im.rank_le (R := R) (A' := fun i => shift (C i).Γ (α i)) r fin (fun i _ => (C i).finite _) c fun n m => by
    obtain ⟨S, T, u, v, rows⟩ := rows n m
    obtain ⟨B, b⟩ := based n m
    filter_upwards [rows, im.pair b.mono, im.pair₂ (b.move u.1 u.abs₀).mono ((b.edge inner.nonneg).move v.1 v.abs).mono] with i rows p q
    rw [rows.1, rows.2]
    exact ⟨_, p.1, q, p.2.2⟩
  rw [abs_le] at two three ⊢
  constructor <;> linarith only [two, three]

variable (X) [NeZero d]

set_option maxHeartbeats 400000 in
theorem exists_common (N : ℕ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∃ s ≥ 1, ∃ m, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z t} {η a x : ℝ} {h h' : ∀ i, Deg (C i).H},
    IsInner K η a 𝒰 C → IsTestCompatible 𝒰 C Z K η t → 0 ≤ x → 4 * (K * x) ≤ a → IsNearby 𝒰 C x h → IsNearby 𝒰 C x h' → (∀ i, h i ∈ (C i).A.nef) → (∀ i, h' i ∈ (C i).A.nef) →
    ∃ (Q : ∀ i, (C i).Cx) (S : ∀ i, Set (Deg (C i).H)), (∀ᶠ i in 𝒰, Member C Z i (Q i) ∧ (C i).Spans ((C i).quot a) (Q i) (S i) (Λ * η)) ∧
      (∀ i, ∀ D ∈ S i, len (((C i).quot a).obj D) ≤ m) ∧ ∀ g ∈ [fun i => (C i).p, h, h'], HasDeepSizeBound 𝒰 g Q ∧ (∀ᶠ i in 𝒰, size (g i) (Q i) ≤ s) ∧
        ∀ ⦃B D⦄, Based 𝒰 C x 2⁻¹ (N * 2 + 1) B D → (∀ᶠ i in 𝒰, Dom (C i).A ((N + 1 : ℝ) • g i) (D i)) → ∀ᶠ i in 𝒰, D i ∈ S i := by
  obtain ⟨k, big⟩ := exists_gt (N + d)
  obtain ⟨n₀, _, sheaf⟩ := exists_sheaf X k
  filter_upwards [eventually_ge_atTop (5 * k + n₀ * 5 + room d 5)] with K large
  obtain ⟨Λ, _, m, _, quot⟩ := exists_quot K X 5
  have c0 := cost_twist_constant_pos d 1
  obtain ⟨s, s1, bound⟩ := exists_ge_ge 1 (cost d 1 * (cost d 1 * ((d + 1) * (m + n₀ * (Λ * 1)))))
  refine ⟨n₀ * Λ, by positivity, s, s1, m, fun {_ 𝒰 C Z t η a x h h'} inner test x0 narrow nh nh' cv nef => ?_⟩
  have fits : (5 * k + n₀ * 5 + room d 5 : ℝ) ≤ K := mod_cast large
  have wide : (N + 1 : ℝ) ≤ k := mod_cast (by omega)
  have η1 : η ≤ 1 := by linarith [inner.small]
  obtain ⟨⟨B, b⟩, B', b'⟩ := And.intro nh.based nh'.based
  obtain ⟨⟨c, fixed⟩, c', fixed'⟩ := And.intro nh.1 nh'.1
  have all i : IsAmple (C i).A ((C i).p + (h i + h' i)) := (C i).ample.add (add_mem (cv i) (nef i))
  have near : Based 𝒰 C x 1 (5 : ℕ) (fun i => (C i).p + (B i + B' i)) fun i => (C i).p + (h i + h' i) := (Based.polar.add (b.add b')).mono (by norm_num) (by norm_num)
  have serve {B D} (e : Based 𝒰 C x 2⁻¹ (5 * k) B D) (top : ∀ᶠ i in 𝒰, Dom (C i).A ((k : ℝ) • ((C i).p + (h i + h' i))) (D i)) :
      ∀ᶠ i in 𝒰, D i ∈ (C i).served (all i) k n₀ ((C i).quot a) m (Λ * η) := by
    filter_upwards [e.2, top, (finite_Iic n₀).eventually_all.2 fun n (l : n ≤ n₀) =>
      quot all inner x0 narrow near.mono (e.step near n) (by positivity) (by grw [l]; push_cast; linarith)] with i u v w
    exact ⟨u, by simpa only [Nat.cast_smul_eq_nsmul] using v.2, w⟩
  obtain ⟨Q, deep, spans⟩ := sheaf (c := 1 + (c + c')) (m := m) (ε := Λ * η) all (fun i => shift (C i).Rel (a • (C i).e) ⊔ (C i).Rel) test (by omega) (fun _ => le_sup_right) <| by
    have ray : ∀ᶠ i in 𝒰, ∀ n ∈ Iic d, (n + 1) • ((C i).p + (h i + h' i)) ∈ (C i).served (all i) k n₀ ((C i).quot a) m (Λ * η) := (finite_Iic d).eventually_all.2 fun n (l : n ≤ d) => by
      obtain ⟨u, v⟩ : (1 : ℝ) ≤ (n + 1 : ℕ) ∧ ((n + 1 : ℕ) : ℝ) ≤ k := mod_cast (by omega)
      exact serve ((near.nsmul (n + 1)).mono (by linarith) (by rw [Nat.cast_ofNat]; linarith)) (.of_forall fun i =>
        (((Dom.refl (all i).nef).smul (n + 1).cast_nonneg).of_le (all i).nef v).congr rfl (Nat.cast_smul_eq_nsmul ..))
    filter_upwards [fixed, fixed', ray] with i u v s
    exact ⟨by simpa using add_mem (cv i) (nef i), ((Dom.refl (C i).ample.nef).add (u.add v)).congr, s⟩
  refine ⟨Q, fun i => (C i).served (all i) k n₀ ((C i).quot a) m (Λ * η), spans.mono fun i s => ⟨s.1, by rw [mul_assoc]; exact s.2.2⟩, fun _ _ => Cover.served_len, fun g mem => ?_⟩
  have part i : Dom (C i).A ((C i).p + (h i + h' i)) (g i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    obtain rfl | rfl | rfl := mem
    exacts [.of_nef (C i).ample.nef (by simpa using add_mem (cv i) (nef i)), .of_nef (cv i) (by convert add_mem (C i).ample.nef (nef i) using 1; abel),
      .of_nef (nef i) (by convert add_mem (C i).ample.nef (cv i) using 1; abel)]
  refine ⟨deep.change one_pos (.of_forall fun i => ⟨(all i).nef, (part i).congr⟩), spans.mono fun i q => ?_, fun B D b top => ?_⟩
  · grw [size_le (all i).nef (K := 1) (part i).congr, q.2.1, η1, bound]
  exact serve (b.mono le_rfl (by linarith [N.cast_nonneg (α := ℝ)])) (top.mono fun i e => (((part i).smul (by positivity)).trans e).of_le (all i).nef wide)

set_option maxHeartbeats 400000 in
theorem exists_test (N : ℕ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z t t'} {δ a x : ℝ} {h h' α α₀ : ∀ i, Deg (C i).H}
    (am : ∀ i, IsAmple (C i).A (h i)) {σ₀ σ} {A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ},
    IsCover 𝒰 C K δ → IsTestCompatible 𝒰 C Z K δ t → 0 ≤ x → 4 * (K * x) ≤ a → a ≤ δ → K * δ ≤ 1 → (∀ᶠ i in 𝒰, (C i).IsFlat K (a / 2) (3 * a) δ) →
    IsNearby 𝒰 C x h → IsNearby 𝒰 C x h' → (∀ i, h' i ∈ (C i).A.nef) → IsTest 𝒰 C Z h t' → HasNorm 𝒰 h' (Member C Z) (t - t') δ →
    Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (C i).ample) N t σ₀ → Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N t' σ →
    (∀ᶠ i in 𝒰, Dom (C i).A (δ • h i) (α i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • (C i).q) (α₀ i)) →
    Slight 𝒰 C (fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) → (∀ i, (A i).IsFinite) →
    (∀ n ∈ Finset.Icc 1 N, ∃ S T, Within 𝒰 C (n • h + α) (-x) x S ∧ Within 𝒰 C (n • h + α) (a - x) (a + x) T ∧
      ∀ᶠ i in 𝒰, (A i).row (n • h i) = (C i).Γ.row (S i) ∧ (R i).row (n • h i) = (C i).Rel.row (T i)) →
    |σ (fun i => (A i).sp (R i)) - σ₀ fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * δ := by
  filter_upwards [eventually_ge_atTop (N * 2 + 8), exists_same X N, exists_common X N] with K large ⟨Λ₀, _, same⟩ ⟨Λ, _, s, s1, m, common⟩
  have := lipschitzCostConstant_pos d K; have := turnCostConst_pos d
  refine ⟨Λ₀ + 2 * ((3 * N ^ 2 + 1) * Λ) + (s + 1) + turnCostConst d * s + N * (N * (12 + 16 * (17 + 5 * lipschitzCostConstant d K))), by positivity,
    fun {_ 𝒰 C Z t t' η a x h h' α α₀} am {σ₀ σ A R} cover test x0 narrow le small flat nh nh' nef test' diff r₀ r dom slight fin rows => ?_⟩
  have η0 := cover.pos; have N0 := N.cast_nonneg (α := ℝ)
  have fits : (N * 2 + 8 : ℝ) ≤ K := mod_cast large
  have inner : IsInner K η a 𝒰 C := ⟨cover, le_trans (by positivity) narrow, le, by nlinarith only [small, η0, fits, N0], flat⟩
  have η1 : η ≤ 1 := by linarith [inner.small]
  obtain ⟨Q, S, spans, short, k⟩ := common inner test x0 narrow nh nh' (fun i => (am i).nef) nef
  simp only [List.forall_mem_cons] at k
  obtain ⟨⟨d₀, -, s₀⟩, ⟨d₁, z₁, s₁⟩, ⟨d₂, z₂, -⟩, -⟩ := k
  obtain ⟨B, b⟩ := nh.based
  have range {n : ℕ} (m : n ∈ Finset.Icc 1 N) : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := mod_cast Finset.mem_Icc.1 m
  have based {n : ℕ} (m : n ∈ Finset.Icc 1 N) : Based 𝒰 C x 2⁻¹ (N * 2 + 1) (n • B + α₀) (n • h + α) := (b.twist η1 dom slight (range m).1).mono le_rfl (by linarith [range m])
  have ray₀ : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, n • (C i).p ∈ S i := (Finset.eventually_all _).2 fun n m => by
    obtain ⟨_, _⟩ := range m
    have e := (Based.polar (𝒰 := 𝒰) (C := C) (x := x)).nsmul n
    exact s₀ e.mono (e.1.mono fun _ w => (w.mono (w' := 0)).dom)
  have ray : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, n • h i + α i ∈ S i := (Finset.eventually_all _).2 fun n m => s₁ (based m) <| dom.mono fun i e =>
    Dom.of_le (x := n + η) (am i).nef ((((Dom.refl (am i).nef).smul n.cast_nonneg).add e.1).congr (add_smul ..).symm (by rw [Nat.cast_smul_eq_nsmul])) (by linarith [range m])
  have b₀ : Bounded N 𝒰 (fun i => (C i).p) fun i => (C i).quot a := ⟨m, ray₀.mono fun i s n m => short i _ (s n m)⟩
  have b₁ : Bounded N 𝒰 h fun i => ((C i).quot a).twist (α i) := ⟨m, ray.mono fun i s n m => short i _ (s n m)⟩
  have one := same inner (by grw [le, small]) test r₀ b₀
  have two := inner.rank_twist x0 narrow r.1 fin b₁ (fun _ m => ⟨_, (based m).mono⟩) rows
  have ε0 : 0 < Λ * η := by positivity
  have three := rank_spans (S := S) r₀ d₀ b₀ ε0 ((spans.and ray₀).mono fun _ k => ⟨k.1.1, k.1.2, k.2⟩)
  have four := rank_spans (S := fun i => {c | c + α i ∈ S i}) r (deeply_twist (α := α) d₁ (dom.mono fun i e => ⟨(am i).nef, e.1⟩)) b₁ ε0
    ((spans.and ray).mono fun i k => ⟨Member.twist k.1.1 _, k.1.2.twist (α i), k.2⟩)
  have five := test'.twist (α := α) d₁ η0 η1 s1 ((spans.and (z₁.and dom)).mono fun i k => ⟨k.1.1, k.2.1, (am i).nef, k.2.2.1⟩)
  obtain ⟨i, three, four, five, six, z⟩ := (three.and (four.and (five.and ((diff d₂ (spans.mono fun _ s => s.1) η η0).and z₂)))).exists
  replace six : |t i (Q i) - t' i (Q i)| ≤ η * s + η := six.trans (by gcongr)
  rw [abs_le] at one two three four five six ⊢
  constructor <;> linarith only [one, two, three, four, five, six]

end FormsAsCovers.Summit.Robustness.Inner
