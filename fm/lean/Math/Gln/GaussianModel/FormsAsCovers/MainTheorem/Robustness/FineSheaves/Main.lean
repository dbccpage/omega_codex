import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.RemainderRank

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology QuaternionForms Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {B B' h h' α α₀ : Degs C} {x k w a : ℝ} {N : ℕ}
  {𝒵 : ι → Set (P → ℝ)}

variable (X) [NeZero d] (N)

set_option maxHeartbeats 1600000 in
theorem exists_test (N0 : 0 < N) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {𝒵 t t' σ} {δ a x : ℝ} {h u u' α α₀ : Degs C}
    {A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}, IsInner K δ a 𝒰 C → 0 < x → 8 * (K * x) ≤ a → K * δ ≤ 1 → AreRanks 𝒰 C 𝒵 N σ →
    (∀ i, Dom (C i).A 0 (h i - u i)) → (∀ v ∈ [(C · |>.p), u, u'], IsFixed 𝒰 C v ∧ Close 𝒰 C x (C · |>.q) v) →
    Suits 𝒰 C 𝒵 N t (C · |>.p) → Ignores 𝒰 C 𝒵 t K δ → Suits 𝒰 C 𝒵 N t' h → Normed 𝒰 C 𝒵 (t - t') u' δ →
    (∀ᶠ i in 𝒰, Dom (C i).A (δ • h i) (α i) ∧ Dom (C i).A ((8⁻¹ : ℝ) • (C i).q) (α₀ i)) → Slight 𝒰 C (fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) → (∀ i, (A i).IsFinite) →
    (∀ n ∈ Finset.Icc 1 N, ∃ S T, Inner.Within 𝒰 C (n • h + α) (-(2 * x)) (2 * x) S ∧ Inner.Within 𝒰 C (n • h + α) (a - 2 * x) (a + 2 * x) T ∧
      ∀ᶠ i in 𝒰, (A i).row (n • h i) = (C i).Γ.row (S i) ∧ (R i).row (n • h i) = (C i).Rel.row (T i)) →
    |σ h t' (fun i => (A i).sp (R i)) - σ (C · |>.p) t fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * δ := by
  filter_upwards [eventually_ge_atTop (6 * N + 12 + room d 10), exists_same X N N0] with K large ⟨Λ₀, _, same⟩
  replace large : (6 * N + 12 + room d 10 : ℝ) ≤ K := mod_cast large
  obtain ⟨Λ, Λ0, m, _, quot⟩ := exists_quot K X 10
  have := lipschitzCostConstant_pos d K; have r0 := (room d 10).cast_nonneg (α := ℝ); have N1 : (1 : ℝ) ≤ N := mod_cast N0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, N * (N * (12 + 16 * (17 + 5 * lipschitzCostConstant d K))) = L := ⟨_, rfl⟩
  refine ⟨Λ₀ + 5 * N * Λ + 3 * N * m + 9 * L, by rw [← hL]; positivity,
    fun {_ 𝒰 C 𝒵 t t' σ η a x h u u' α α₀ A R} inner x0 narrow small r flat near norm ignores norm' diff dom slight fin rows => ?_⟩
  have η0 := inner.pos; have x₂ : 0 ≤ 2 * x := by positivity
  have thin : 4 * (K * (2 * x)) ≤ a := by linarith only [narrow]
  simp only [List.forall_mem_cons] at near
  obtain ⟨⟨-, c₀⟩, ⟨f₁, c₁⟩, ⟨f₂, c₂⟩, -⟩ := near
  obtain ⟨G, hG⟩ : ∃ G : Degs C, ∀ i, G i = (C i).p + (u i + u' i) := ⟨_, fun _ => rfl⟩
  have all : IsFixed 𝒰 C G := ⟨fun i => hG i ▸ (C i).ample.add (add_mem (f₁.1 i).nef (f₂.1 i).nef), let ⟨c, y⟩ := f₁.2; let ⟨c', z⟩ := f₂.2
    ⟨1 + (c + c'), (y.and z).mono fun i k => hG i ▸ ((Dom.refl (C i).ample.nef).add (k.1.add k.2)).congr⟩⟩
  have sum : Slight 𝒰 C fun i => |(G i).1 - ((3 : ℝ) • (C i).q).1| - (3 * x) • (C i).e.1 :=
    (c₀.abs₀.add (c₁.abs₀.add c₂.abs₀)).le fun i _ => by rw [hG]; dsimp; clear * -; grind
  have bG : Based 𝒰 C (2 * x) 1 3 (fun i => (3 : ℝ) • (C i).q) G := based_of_slight (.of_forall fun i => ((C i).mem_interval_q.smul zero_le_three).mono (by simp) (by simp))
    (.of_forall (all.1 · |>.nef)) zero_le_three le_rfl ((sum.add (inner.edge.smul (x := 3 * x) (by positivity))).le fun _ _ => by dsimp; linarith only)
  have even {B B' u v α α₀} (p : Based 𝒰 C (2 * x) 1 3 B u) (q : Based 𝒰 C (2 * x) 1 3 B' v) (s dom le) :=
    eventually_even (N := N) (α := α) (α₀ := α₀) (M := fun i => (C i).quot a) p q (by simp) x₂ inner.edge s dom le
      fun am p q _ => quot am inner x₂ thin (p.mono le_rfl (by norm_num)) q (by positivity) (by linarith only [large])
  have rel (i) : (C i).Rel ≤ shift (C i).Rel (a • (C i).e) ⊔ (C i).Rel := le_sup_right
  let Reads (g γ : Degs C) := ∀ n ∈ Finset.Icc 1 N, ∃ B, Based 𝒰 C (2 * x) 2⁻¹ ((2 * (N + 1) + 1) * 3 + 1) B (n • g + γ)
  have bounded {g γ} (k : Reads g γ) : Inner.Bounded N 𝒰 g fun i => ((C i).quot a).twist (γ i) := ⟨m, (Finset.eventually_all _).2 fun n i =>
    (quot all.1 inner x₂ thin (bG.mono zero_le_one (by norm_num)) (k n i).choose_spec (by positivity) (by linarith only [large])).mono fun _ => And.right⟩
  have read {g γ t A R} (f : IsFixed 𝒰 C g) (norm : Suits 𝒰 C 𝒵 N t g) (k : Reads g γ) (fin) := inner.rank_twist (A := A) (R := R) x₂ thin (r.rank f norm) fin (bounded k)
    fun n i => (k n i).imp fun _ b => b.mono le_rfl (by linarith only [large, r0])
  simp only [hL] at read
  have twins {g γ γ' t} (f : IsFixed 𝒰 C g) (norm : Suits 𝒰 C 𝒵 N t g) (k : Reads g γ) (k' : Reads g γ') (s : Slight 𝒰 C fun i => |(γ' i).1 - (γ i).1| - (2 * x) • (C i).e.1) :
      |σ g t (fun i => ((C i).quot a).twist (γ i)) - σ g t fun i => ((C i).quot a).twist (γ' i)| ≤ 2 * L * η := by
    have key {γ'} (k' : Reads g γ') (s : Slight 𝒰 C fun i => |(γ' i).1 - (γ i).1| - (2 * x) • (C i).e.1) := abs_le.1 <|
      read (A := fun i => shift (C i).Γ (γ i)) (R := fun i => shift (shift (C i).Rel (a • (C i).e)) (γ i)) f norm k' (fun i _ => (C i).finite _) fun n m => by
        have nef := (k n m).choose_spec.2
        refine ⟨n • g + γ, fun i => (n • g + γ) i + a • (C i).e, ⟨nef, ?_, ?_⟩, ⟨nef.mono fun i e => (add_mem e ((C i).A.nef.smul_mem inner.nonneg (C i).e_nef) :), ?_, ?_⟩,
          .of_forall fun _ => ⟨rfl, rfl⟩⟩ <;> exact s.le fun _ _ => by dsimp; clear * -; grind
    rw [abs_le]; constructor <;> linarith only [key k' s, key k ((inner.edge.smul x₂).le fun _ _ => by simp)]
  have main {h u α α₀ t} (f : IsFixed 𝒰 C u) (c : Close 𝒰 C x (C · |>.q) u) (flat : ∀ i, Dom (C i).A 0 (h i - u i)) (le : ∀ i, G i - u i ∈ (C i).A.nef) (norm : Suits 𝒰 C 𝒵 N t h)
      (dom : ∀ᶠ i in 𝒰, Dom (C i).A (η • h i) ((α : Degs C) i) ∧ Dom (C i).A ((8⁻¹ : ℝ) • (C i).q) ((α₀ : Degs C) i)) (s : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) :
      IsFixed 𝒰 C h ∧ Reads h α ∧ Suits 𝒰 C 𝒵 N t G ∧
        |σ h t (fun i => ((C i).quot a).twist (α i)) - σ G t fun i => (C i).quot a| ≤ (4 * L + 2 * N * Λ + N * m) * η := by
    have fh : IsFixed 𝒰 C h := ⟨fun i => by simpa using (f.1 i).add (flat i).1, f.2.imp fun _ k => k.mono fun i e => (e.add (flat i)).congr⟩
    replace le (i) : G i - h i ∈ (C i).A.nef := by simpa using add_mem (le i) (flat i).2
    have b : Based 𝒰 C (2 * x) 1 3 (fun i => (C i).q + (h i - u i)) h := based_of_slight (k' := 2⁻¹) (.of_forall fun i =>
      ((C i).mem_interval_q.add (w' := 0) (k' := 0) ⟨by simpa using (flat i).1, by simpa using (flat i).2⟩).mono (by simp) (by simp)) (.of_forall (fh.1 · |>.nef)) (by simp) (by norm_num)
      (c.abs₀.le fun _ _ => by dsimp; clear * -; grind)
    have turn {y : ℝ} (p : 0 ≤ y) (l : y ≤ 3 / 8) : Slight 𝒰 C (fun i => |(α i - y • u i).1 - (α₀ i - y • (C i).q).1| - (2 * x) • (C i).e.1) ∧ ∀ᶠ i in 𝒰,
        Dom (C i).A ((2⁻¹ : ℝ) • h i) (α i - y • u i) ∧ Dom (C i).A (h i) (α i - y • u i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • ((C i).q + (h i - u i))) (α₀ i - y • (C i).q) ∧
          Dom (C i).A ((2⁻¹ : ℝ) • (3 : ℝ) • (C i).q) (α₀ i - y • (C i).q) := by
      refine ⟨((s.add (c.abs₀.smul p)).add (inner.edge.smul (x := (1 - y) * x) (mul_nonneg (by linarith only [l]) x0.le))).le fun i w => ?_, dom.mono fun i k => ?_⟩
      · have := abs_sub ((α i).1 w - (α₀ i).1 w) (y * ((u i).1 w - (C i).q.1 w))
        rw [abs_mul, abs_of_nonneg p, mul_sub, sub_sub_sub_comm] at this
        dsimp; linarith only [this]
      have one : Dom (C i).A ((2⁻¹ : ℝ) • h i) (α i - y • u i) := (((k.1.of_le (fh.1 i).nef inner.small).sub (.of_abs (f.1 i).nef ((abs_of_nonneg p).trans_le l))).add
        (.zero (flat_nef (flat i) (3 / 8)))).congr
      have two := k.2.sub (.of_abs (C i).q_nef ((abs_of_nonneg p).trans_le l))
      exact ⟨one, (one.of_le (y := 1) (fh.1 i).nef (by norm_num)).congr, (two.add (.zero (flat_nef (flat i) 2⁻¹))).congr, (two.add (.zero (C i).q_nef)).congr⟩
    have reads {y z : ℝ} (p : 0 ≤ y) (l : y ≤ 3 / 8) (mz : z ∈ Icc 0 1) : Reads h fun i => z • G i + (α i - y • u i) := fun n m => by
      obtain ⟨n₁, n₂⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := by exact_mod_cast Finset.mem_Icc.1 m
      exact ⟨_, (congrArg _ (funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply]; module)).mp (based_cone (y := fun _ => n) (z := fun _ => z) (u := fun _ => 1) b bG zero_le_three
        (n := N + 1) (by positivity) (turn p l).1 ((turn p l).2.mono fun _ => And.right) le (.of_forall fun _ =>
          ⟨⟨n.cast_nonneg, n₂.trans (lt_add_one _).le⟩, ⟨mz.1, le_add_of_nonneg_of_le N.cast_nonneg mz.2⟩, by simp, by linarith only [n₁, mz.1], by linarith only [n₁, mz.1]⟩))⟩
    have s₀ := turn le_rfl (by norm_num); have s₁ := turn (by norm_num) le_rfl
    have r₀ := reads (z := 0) le_rfl (by norm_num) (by simp); have r₁ := reads (z := 8⁻¹) (by norm_num) le_rfl (by norm_num)
    simp only [zero_smul, sub_zero, zero_add] at s₀ r₀
    have long := s₀.2.mono fun i k => And.intro (k.2.1.mono (le i)) (And.intro k.2.2.2 k.2.2.2)
    have slip : Slight 𝒰 C fun i => |((8⁻¹ : ℝ) • G i + (α i - (3 / 8 : ℝ) • u i)).1 - (α i).1| - (2 * x) • (C i).e.1 :=
      (((sum.smul (x := 8⁻¹) (by simp)).add (c.abs₀.smul (x := 3 / 8) (by norm_num))).add (inner.edge.smul (x := 5 / 4 * x) (by positivity))).le fun _ _ => by dsimp; clear * -; grind
    have wide {y z : ℝ} (p : 0 ≤ y) (l : y ≤ 3 / 8) (mz : z ∈ Icc 0 1) : Reads G fun i => z • G i + (α i - y • u i) := fun n m => by
      obtain ⟨n₁, n₂⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := by exact_mod_cast Finset.mem_Icc.1 m
      exact ⟨_, (congrArg _ (funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply]; module)).mp (based_cone (y := fun _ => 0) (z := fun _ => n + z) (u := fun _ => 1) b bG zero_le_three
        (n := N + 1) (by positivity) (turn p l).1 ((turn p l).2.mono fun _ => And.right) le (.of_forall fun _ =>
          ⟨⟨le_rfl, by positivity⟩, ⟨add_nonneg n.cast_nonneg mz.1, add_le_add n₂ mz.2⟩, by simp, by linarith only [n₁, mz.1], by linarith only [n₁, mz.1]⟩))⟩
    have one := twins fh norm r₀ r₁ slip
    have two := r.rays rel fh all le norm (mul_pos Λ0 η0) ((s₁.2.mono fun _ => And.left).and (even b bG s₁.1 (s₁.2.mono fun _ => And.right) le))
    have three := twins all (norm.more le) (by simpa only [zero_smul, sub_zero, zero_add] using wide (z := 0) le_rfl (by norm_num) (by simp))
      (wide (z := 8⁻¹) (by norm_num) le_rfl (by norm_num)) slip
    have four := r.twist rel all (norm.more le) (mul_pos Λ0 η0) ⟨η0.le, inner.small⟩
      ((dom.mono fun i k => k.1.more (fh.1 i).nef (le i) η0.le le_rfl).and (even bG bG s₀.1 long (by simp)))
    refine ⟨fh, r₀, norm.more le, ?_⟩
    rw [abs_le] at one two three four ⊢
    constructor <;> linarith only [one, two, three, four]
  obtain ⟨fh, r₁, n₁, two⟩ := main f₁ c₁ flat (fun i => by convert add_mem (C i).ample.nef (f₂.1 i).nef using 1; rw [hG]; abel) norm' dom slight
  obtain ⟨-, r₀, n₀, three⟩ := main (h := (C · |>.p)) (α := 0) (α₀ := 0) isFixed_p c₀ (fun i => by simpa using Dom.zero (zero_mem (C i).A.nef))
    (fun i => by simpa [hG] using add_mem (f₁.1 i).nef (f₂.1 i).nef) norm
    (.of_forall fun i => ⟨.zero ((C i).ample.smul η0).nef, .zero ((C i).A.nef.smul_mem (by simp) (C i).q_nef)⟩) (slight_zero inner.edge x0.le)
  have b₀ : Inner.Bounded N 𝒰 (C · |>.p) fun i => (C i).quot a := (bounded r₀).imp fun _ k => k.mono fun i k n m =>
    le_of_eq_of_le (congrArg (len <| ((C i).quot a).obj ·) (add_zero _).symm) (k n m)
  have one := same inner (lt_of_lt_of_le (mul_pos (by simp) (mul_pos (by linarith only [large, r0, N1]) x0)) narrow) (by grw [inner.le, small]) r norm ignores b₀
  have four := r.rankTestCondition rel all n₀ n₁ (diff.more fun i => by convert add_mem (C i).ample.nef (f₁.1 i).nef using 1; rw [hG]; abel) (mul_pos Λ0 η0)
    ⟨η0.le, inner.small.trans (by norm_num)⟩ (even bG bG (slight_zero inner.edge x₂) (dom_zero bG bG) (by simp))
  have five := rank_stays (α := 0) (ε := 0) (r.rank isFixed_p norm) b₀ (.of_forall fun _ _ _ => by simp [Stays, Lies.refl])
  have six := read fh norm' r₁ fin rows
  rw [abs_le] at one two three four five six ⊢
  constructor <;> linarith only [one, two, three, four, five, six]

end FormsAsCovers.Summit.Robustness.Fine
