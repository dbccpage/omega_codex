import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.SubadditiveValuation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.Koszul
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.NestedRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Products.Spans (Slide)
open RamanujanBound.Axes Transport
open Transport.Frame (rowsOf irreg)
open FormsAsCovers.Shear (tw)

section
variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c n : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] [AddCommGroup V] [Module ℝ V] {Γ Γ' : Set G} {δ ε : ℝ} {g o : G}

theorem around_add {a} (m : a ∈ around 𝔸.h (o + g) c) : ∃ b ∈ around 𝔸.h o c, b + g = a := let ⟨j, l, e⟩ := m; ⟨_, ⟨j, l, rfl⟩, (add_right_comm ..).trans e⟩

theorem IsSound.untwist {Z A : GradedSubmodules (M.twist g)} (h : IsSound 𝔸 ε (around 𝔸.h o c) δ Z A) : IsSound 𝔸 ε (around 𝔸.h (o + g) c) δ (untwist Z) (untwist A) := fun _ m => by
  obtain ⟨⟨a, i, rfl⟩, ⟨Z, rfl⟩, A, rfl⟩ := And.intro (around_add m) (And.intro (twist_surjective Z) (twist_surjective A))
  simpa only [untwist_twist, submoduleKoszulLength_twist] using! h a i

theorem Valuation.exists_twist (v : Valuation 𝔸 M Γ δ c V) (sub : ∀ o ∈ Γ', o + g ∈ Γ) : ∃ w : Valuation 𝔸 (M.twist g) Γ' δ c V, w.ε = v.ε ∧ (∀ η, v.Ignores η → w.Ignores η) ∧
    ∀ {x o} {Z A : GradedSubmodules (power M Unit)}, w.Has x (w.u (κ := Unit) (twist Z g) (twist A g) o) → v.Has x (v.u Z A (o + g)) := by
  have mono {κ : Type} {A Z : GradedSubmodules (power (M.twist g) κ)} (l : A ≤ Z) : untwist (M := power M κ) A ≤ untwist (M := power M κ) Z := fun _ => Submodule.comap_mono (l _)
  refine ⟨⟨v.toBalls, v.ε, v.mem, fun {κ} _ Z A o => v.u (untwist (M := power M κ) Z) (untwist (M := power M κ) A) (o + g), fun _ => by rw [v.self]; rfl, ?_,
    fun {κ} _ _ _ _ _ _ m p q a b => v.chain (sub _ m) (mono p) (mono q) (a.untwist (M := power M κ)) (b.untwist (M := power M κ)), ?_⟩, rfl,
    fun _ h κ _ _ _ _ _ m p a b => h (sub _ m) (mono p) (a.untwist (M := power M κ)) (b.untwist (M := power M κ)), by simp only [untwist_twist]; exact id⟩
  · intro κ κ' _ _ e o f A Z A' Z' x p q le maps small
    obtain ⟨k, eq⟩ := exists_untwist (M := power M κ) (N := power M κ') f
    rw [add_right_comm o e]
    refine v.compare (f := k) (sub _ p) (add_right_comm o e g ▸ sub _ q) (le.imp mono mono) ((add_right_surjective g).forall.2 fun a => ?_) fun _ m => ?_
    · rw [add_right_comm a g, eq]; simp only [untwist_apply]; exact maps a
    obtain ⟨a, i, rfl⟩ := around_add m
    rw [add_right_comm a g, eq]; simp only [untwist_apply]; exact small a i
  intro κ _ n A Z o x m p a
  have e (Z : GradedSubmodules (power (M.twist g) κ)) : untwist (M := power M _) (copies n Z) = copies n (untwist (M := power M κ) Z) := by
    obtain ⟨Z, rfl⟩ := twist_surjective (M := power M κ) Z
    rw [untwist_twist]; exact untwist_twist (copies n Z)
  rw [e, e]; exact v.pow n (sub _ m) (mono p) (a.untwist (M := power M κ))

theorem exists_bad {α : ℕ → Type} {p q : ∀ k, α k → Prop} (some : ∀ k, ∃ a, p k a) (l : ∀ k a, q k a → p k a) :
    ∃ f : ∀ k, α k, (∀ k, p k (f k)) ∧ ∀ᶠ k in atTop ⊓ 𝓟 {k | ∃ a, q k a}, q k (f k) := by
  have key k : ∃ a, p k a ∧ ((∃ a, q k a) → q k a) := (em (∃ a, q k a)).elim (.imp fun a h => ⟨l k a h, fun _ => h⟩) fun n => (some k).imp fun _ h => ⟨h, (n · |>.elim)⟩
  choose f a b using key
  exact ⟨f, a, eventually_inf_principal.2 (.of_forall b)⟩

theorem map_unit (i : N ⟶ M) (Z) : GradedSubmodules.map (tuple fun _ : Unit => i) Z = GradedSubmodules.pow Unit (GradedSubmodules.map i Z) :=
  le_antisymm (fun _ _ h k _ => h.imp fun _ => .imp_right (congrFun · k)) fun _ _ h => (h () trivial).imp fun _ => .imp_right fun e => funext fun _ => e

theorem ex_unit (Z A : GradedSubmodules M) (a) : ex ((GradedSubmodules.pow Unit Z).1 a) ((GradedSubmodules.pow Unit A).1 a) = ex (Z.1 a) (A.1 a) := (ex_power ..).trans (by simp)
end

set_option maxHeartbeats 1600000 in
theorem exists_eventually_isSubadditivePair (r n : ℕ) [NeZero r] : ∃ (N J : ℕ) (C : ℝ),
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ]
    {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {F : 𝔹.Mod Kᵐᵒᵖ} {X Y : GradedSubmodules (rowsOf F)} {δ ε} (L), Rate.Moves 𝒜 .univ → IsAmple A 𝔸.h → (∀ c ∈ A.nef, irreg F c = 0) → X ≤ Y →
    0 < δ → ε ∈ Set.Icc 0 1 → IsSound 𝔸 ε {a | ∃ t ∈ Icc 1 N, t • 𝔸.h = a} δ Y X →
    ∀ᶠ k in atTop, ∀ Δ, IsSubadditivePair (W := twists (rowsOf F) (slots 𝔸.h J k)) n 𝔸 L ε Δ → |score Δ 0 true (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X)| ≤ C * δ := by
  obtain ⟨c, big, wide⟩ := exists_ge_ge (2 * r + 5) n
  obtain ⟨m, m0, N, C, tiny⟩ := exists_tiny r big
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * N + 2 * c + r + 2 := ⟨_, rfl⟩
  obtain ⟨q, D, D0, nested⟩ := exists_nested r R
  obtain ⟨y, first, next⟩ : ∃ y : ℕ → ℝ, y 0 = |C| + 2 ∧ ∀ i, y (i + 1) = (r + 2) * ((4 * r + 8 + y i) * 2 ^ (r + 1) + 2) :=
    ⟨Nat.rec _ fun _ y => (r + 2) * ((4 * r + 8 + y) * 2 ^ (r + 1) + 2), rfl, fun _ => rfl⟩
  have y0 i : 0 ≤ y i := by induction i <;> simp only [first, next] <;> positivity
  refine ⟨q + R, 2 * N + r + 2, 9 * (y N * (3 * D + 1)), ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ F X Y δ ε L moves am reg le δ0 mem sound
  by_contra bad
  simp only [not_eventually, not_forall, exists_prop, frequently_iff_neBot] at bad
  obtain ⟨𝓕, _, late, Δ, zero, bad⟩ : ∃ 𝓕 : Filter ℕ, 𝓕.NeBot ∧ 𝓕 ≤ atTop ∧ 
      ∃ Δ : ∀ k, Bool → (_ _ : GradedSubmodules (twists (rowsOf F) (slots 𝔸.h (2 * N + r + 2) k))) → ℝ, (∀ k X, Δ k true X X = 0) ∧
      ∀ᶠ k in 𝓕, IsSubadditivePair n 𝔸 L ε (Δ k) ∧ ¬|score (Δ k) 0 true (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X)| ≤ 9 * (y N * (3 * D + 1)) * δ :=
    ⟨_, bad, inf_le_left, exists_bad (p := fun k (Δ : Bool → (_ _ : GradedSubmodules (twists (rowsOf F) (slots 𝔸.h _ k))) → ℝ) => ∀ X, Δ true X X = 0) (fun _ => ⟨0, fun _ => rfl⟩) fun _ _ h => h.1.zero true⟩
  have z : 0 ≤ D * δ := by positivity
  have pos : 0 < (3 * D + 1) * δ := by positivity
  have less : D * δ ≤ (3 * D + 1) * δ := by linarith only [z, δ0]
  obtain ⟨v, rfl, ignores, out⟩ := exists_valuation late (bad.mono fun _ => And.left) mem zero wide pos.le
  obtain ⟨η, small, η0⟩ := ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul L).eventually_le_const (u := (3 * D + 1) * δ) (by simpa only [mul_zero])).and (Ioc_mem_nhdsGT pos)).exists
  obtain ⟨P, O, Z, Q, i, φ, outer, inner, near⟩ := nested 𝔸 moves am reg le (fun j m => (sound _ ⟨j, Icc_subset_Icc_right le_self_add m, rfl⟩).1) δ0.le
  have rows {o w a} (m : a ∈ around 𝔸.h ((o : ℕ) • 𝔸.h) w) (l : w < o ∧ o + w ≤ R) : ∃ t ∈ Icc 1 R, t • 𝔸.h = a := by
    obtain ⟨j, l, rfl⟩ := m; rw [abs_le] at l
    exact ⟨(o + j).toNat, mem_Icc.2 (by omega), by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]; module⟩
  replace sound t (m : t ∈ Icc 1 R) := sound _ ⟨t, Icc_subset_Icc_right le_add_self m, rfl⟩
  have start j (l : j ≤ r + 1) : v.Has (y 0) (v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) ((j + (N + (c + 1))) • 𝔸.h)) := by
    obtain ⟨g, hg⟩ : ∃ g, g = (N + (c + 1)) • 𝔸.h := ⟨_, rfl⟩
    obtain ⟨w, same, also, back⟩ := v.exists_twist (Γ' := around 𝔸.h 0 N) (g := g) (by
      rintro _ ⟨j, l, rfl⟩; rw [abs_le] at l
      exact ⟨(N + j).toNat, by omega, by rw [add_smul, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), hg]; module⟩)
    obtain ⟨𝔹', A', axes, eq, nef⟩ : ∃ (𝔹' : _) (A' : Language.Rich 𝔹'), Same 𝔹 𝔹' ∧ 𝔹'.h = m • 𝔸.h ∧ A'.nef = A.nef :=
      have k := am.smul (Nat.cast_pos.2 m0); ⟨k.axes, k.rich, inferInstance, Nat.cast_smul_eq_nsmul .., rfl⟩
    have _ : Same 𝔹' 𝔸 := same_trans axes.symm ‹_›
    have e (E : 𝔹.Mod Kᵐᵒᵖ) : (rowsOf E).twist g ≅ rowsOf ((switch 𝔹').obj ((tw _ _ g).obj E)) :=
      (Frame.rowModuleFunctor _ _).mapIso ((coh_switch (𝔸' := 𝔹') 0 ((tw _ _ g).obj E)).some ≪≫ (Rate.Fast.rows_tw 0 g E).some).symm
    let T := GrMod.twistF 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) g
    let s : Span (rowsOf F) (rowsOf Q) := ⟨tuple fun _ : Unit => i, φ⟩
    let π : Span ((rowsOf F).twist g) _ := ⟨tuple fun _ : Unit => T.map i, T.map φ ≫ (e Q).hom⟩
    have main := tiny (𝔸 := 𝔸) A' (e F).hom π w eq ((outer.map (tw _ _ g)).map (switch 𝔹')) ((inner.map (tw _ _ g)).map (switch 𝔹')) rfl η0 (also _ (ignores η η0.1 small))
      (fun a d => by
        have k (j : ℕ) : irreg F (a + g + j • 𝔸.h) = 0 := reg _ (by convert add_mem (nef ▸ d.1) (nsmul_mem am.nef (c + 1 + j)) using 1; rw [hg]; module)
        exact ⟨by simpa [irreg_switch, irreg_twist] using k 0, (Rk.real_eq_zero (ModuleCat.range_eq_top_of_epi ((GrMod.eval _ _ a).map (e F).hom)).ge).le,
          (submoduleKoszulLength_twist (Z := ⊤)).trans (((submoduleKoszulLength_rowsOf_le fun j _ => (k j).le).trans (mul_zero _).le).antisymm (submoduleKoszulLength_nonneg 𝔸.mem ..))⟩)
      (fun a m => by
        obtain ⟨t, m, eq⟩ := rows (o := N + (c + 1)) (w := N) (a := a + g) (m.imp fun _ h => ⟨h.1, by rw [← h.2, hg]; module⟩) (by omega)
        obtain ⟨⟨⟨a₁, a₂, a₃, a₄⟩, ⟨-, b₁⟩, b₂, -⟩, -, light⟩ := And.intro (near t m) (sound t m)
        rw [eq] at a₁ a₂ a₃ a₄ b₁ b₂ light
        refine ⟨by simpa only [List.forall_mem_cons, irreg_switch, irreg_twist, List.not_mem_nil, false_imp_iff, implies_true] using fun T m => (a₁ T m).trans less,
          (submoduleKoszulLength_twist (Z := ⊤)).trans_le (a₂.trans less), (dim_submodule_mono (U := (s.i.app (a + g)).hom.ker) (U' := (i.app (a + g)).hom.ker) fun _ h => congrFun h ()).trans (a₃.trans less), (lens_iso ..).1.trans (a₄.trans less), ?_⟩
        have le := s.le_ex (a + g)
        rw [Span.top, Span.bot, map_unit, map_unit, ex_unit] at le
        replace le : rowLen (rowsOf Q) (a + g) ≤ ex (Y.1 (a + g)) (X.1 _) + 3 * (D * δ) := by
          linarith only [le, (dim_submodule_mono (U := (s.i.app (a + g)).hom.ker) (U' := (i.app _).hom.ker) fun _ h => congrFun h ()).trans a₃, a₄, b₁, b₂,
            ex_triangle ((GradedSubmodules.map i ⊤).1 (a + g)) (Y.1 _) ((GradedSubmodules.map i (pre φ ⊥)).1 _), ex_triangle (Y.1 (a + g)) (X.1 _) ((GradedSubmodules.map i (pre φ ⊥)).1 _)]
        rw [same, show rowLen (rowsOf ((switch 𝔹').obj ((tw _ _ g).obj Q))) a = rowLen (rowsOf Q) (a + g) from congrArg ENNReal.toReal (objectLength_congr ((GrMod.eval _ _ a).mapIso (e Q))).symm]
        linarith only [mul_le_mul_of_nonneg_left le mem.1, mul_le_of_le_one_left z mem.2, light]) j l
    rw [Span.bot, show pre π.φ ⊥ = twist (pre φ ⊥) g from GradedSubmodules.ext fun a => (lens_iso (T.map φ) (e Q) a).2] at main
    replace main := back (Z := s.top) (A := s.bot) main
    rw [hg, ← add_smul] at main
    refine (congrArg _ (add_sub_cancel ..)).mp (v.mono (v.add main (v.near ⟨j + N, by omega, by rw [add_assoc]⟩ (pow_mono le) s.bot_le fun a m => ?_)) (by grw [first, ← le_abs_self]))
    obtain ⟨t, inside, rfl⟩ := rows m (by omega)
    obtain ⟨-, a, b⟩ := near t inside
    simp only [Span.top, Span.bot, s, map_unit]
    repeat rw [ex_unit]
    exact ⟨⟨a.2.trans less, b.2.trans less⟩, a.1.trans pos.le, b.1.trans pos.le⟩
  have down i j (l : N ≤ j + i ∧ j ≤ N + r + 1) : v.Has (y i) (v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) ((j + (c + 1)) • 𝔸.h)) := by
    induction i generalizing j with
    | zero => convert start (j - N) (by omega) using 3; omega
    | succ i ih =>
    specialize y0 i
    rw [next]
    obtain far | early := le_or_gt N j
    · exact v.mono (ih j (by omega)) (by grw [← one_le_pow₀ (one_le_two (α := ℝ))]; rw [← sub_nonneg]; ring_nf; positivity)
    refine v.earlier (fun p _ => ⟨j + p, by omega, by module⟩) le (fun p _ a m => ?_) pos.le y0 fun p _ => by convert ih (j + (p + 1)) (by omega) using 2; module
    obtain ⟨t, inside, rfl⟩ := rows (add_smul _ p 𝔸.h ▸ m) (by omega)
    obtain ⟨⟨a, b⟩, c⟩ := sound t inside
    and_intros <;> linarith only [a, b, c, z]
  obtain ⟨k, good, -, bad⟩ := ((out (zero_add (c + 1) ▸ down N 0 (by omega))).and bad).exists
  exact bad (by linarith only [good])

end FormsAsCovers.Summit.Strong.Defect
