import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Subsheaves

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V V' : Vars c} {F G : Axis c} {B X : L.Sub ι} {P : Class L} {Q : L.Sub Unit} {S : Set Site} {U U' : Axis c → (Z → ℝ) → L.Sub Unit}
  {φ χ : PartialRankEmbedding V.Mov L} {φ' : PartialRankEmbedding V'.Mov L}

namespace Vars

theorem substitutes_id (h : ∀ F ∈ V.axes, ∀ ψ, U F ψ = F.K ψ ⊓ F.T (V.w F)) : V.Substitutes U (.id _) :=
  ⟨fun _ => rfl, fun m _ => by simp [h _ m], fun m _ => by simp [h _ m]⟩

theorem subst_rat (h : V.Rat B) : V.subst U B = B := by
  rw [subst]; split
  exacts [‹∃ φ, V.Substitutes U φ›.choose_spec.rat h, rfl]

namespace Substitutes
variable (s : V.Substitutes U φ)
include s

protected theorem subst : V.Substitutes U (V.subst U) := by
  have h : ∃ φ, V.Substitutes U φ := ⟨φ, s⟩
  simpa only [subst, h, ↓reduceDIte] using h.choose_spec

protected theorem congr (h : ∀ F ∈ V.axes, ∀ ψ, Profile ψ → U F ψ = U' F ψ) : V.Substitutes U' φ :=
  ⟨s.rat, fun m r => h _ m 0 .zero ▸ s.Γ m r, fun m p => h _ m _ p ▸ s.K m p⟩

theorem unique (t : V.Substitutes U χ) (h : V.Mov X) : φ X = χ X :=
  ext_of_moving φ χ h (fun r => by rw [s.rat r, t.rat r]) (fun m r => by rw [s.Γ m r, t.Γ m r]) fun m p => by rw [s.K m p, t.K m p]

theorem T (m : F ∈ V.axes) : φ (F.T (V.w F)) = U F 0 := by simpa using s.K m .zero

theorem amb : φ V.amb = V.axes.inf (U · 0) := (φ.map_finsetInf fun _ => moving_T).trans (Finset.inf_congr rfl fun _ => s.T)

theorem Γ_inf (m : F ∈ V.axes) (r : V.Rat B) (q : V.Mov Q) (l : Q ≤ F.T (V.w F)) : φ (F.Γ B ⊓ Q.pow ι) = F.Γ B ⊓ (φ Q).pow ι := by
  have := φ.map_inf (moving_of_subsheaf (sh_Γ m r)) (Class.pow _ q)
  rwa [s.Γ m r, φ.map_pow q, inf_assoc, inf_assoc, ← pow_inf, ← pow_inf, ← s.T m, inf_eq_right.2 l, inf_eq_right.2 (φ.mono q (moving_T m) l)] at this

theorem mem (h : V.Mov X) (closed : P.Closed) (rat : V.Rat ≤ P)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → P (F.Γ B ⊓ (U F 0).pow ι)) (K : ∀ {F ψ}, F ∈ V.axes → Profile ψ → P (U F ψ)) : P (φ X) :=
  mem_image_of_moving φ h closed (fun r => by rw [s.rat r]; exact rat r) (fun m r => by rw [s.Γ m r]; exact Γ m r) fun m p => by rw [s.K m p]; exact K m p

theorem copy {g e} (k : V'.Copy V g e) (t : V'.Substitutes U' φ') (u : ∀ F ∈ V'.axes, ∀ ψ, Profile ψ → U (e F) ψ = perm g (U' F ψ)) (h : V'.Mov X) :
    φ (perm g X) = perm g (φ' X) := by
  refine ext_of_moving (φ.comp ((perm g).toPartialRankEmbedding V'.Mov) fun _ _ _ => k.moving_perm) ((perm g).compPEmb φ') h (fun r => ?_) (fun m r => ?_) fun m p => ?_
  all_goals change φ (perm g _) = perm g (φ' _)
  · rw [t.rat r, s.rat (k.rat_iff.2 r)]
  · rw [t.Γ m r, k.perm_Γ m, s.Γ (k.mem m) (k.rat_iff.2 r)]; simp [u _ m, (k.copy m).Γ]
  · rw [t.K m p, k.perm_K m p, s.K (k.mem m) p, u _ m _ p]

protected theorem on (u : ∀ F ψ, On F.sites (U F ψ)) (h : V.Mov X) (l : V.sites ⊆ S) (o : On S X) : On S (φ X) := by
  obtain ⟨T, t, n, e⟩ := o
  refine ⟨_, Set.union_subset l t, V.countable.union n, fun g f => ?_⟩
  rw [← s.copy (copy_self fun a m => f a (.inl m)) s (fun F m ψ _ => (On.fixed (u F ψ) fun a n => f a (.inl (V.sites_subset m n))).symm) h,
    e g fun a m => f a (.inr m)]

theorem freeze (l : V' ≤ V) (t : V'.Substitutes U φ') (u : ∀ F ∈ V.axes, F ∉ V'.axes → ∀ ψ, U F ψ = F.K ψ ⊓ F.T (V.w F)) (h : V.Mov X) : φ X = φ' X := by
  refine s.unique (χ := φ'.restrict fun _ _ _ => moving_of_le_vars l) ⟨fun r => t.rat (rat_freeze l r), fun {F _ _ _} m r => ?_, fun {F _} m p => ?_⟩ h
  all_goals by_cases n : F ∈ V'.axes
  · exact (l n).2 ▸ t.Γ n (rat_freeze l r)
  · simpa [u F m n] using t.rat (rat_of_coef (coef_frozen l m n r _))
  · exact (l n).2 ▸ t.K n p
  · exact (t.rat (rat_frozen l m n ..)).trans (u F m n _).symm

theorem extend (l : V' ≤ V) (t : V'.Substitutes U φ') (h : V'.Mov X) (o : On (V.sites \ V'.sites)ᶜ X) : φ X = φ' X := by
  have rat : V.Rat ≤ φ.equalizer φ'.toPHom := fun _ _ _ r => ⟨⟨moving_of_rational r, moving_of_rational (rat_freeze l r)⟩, (s.rat r).trans (t.rat (rat_freeze l r)).symm⟩
  refine (moving_induction_local l h o (closed_equalizer φ φ' V.closed_moving V'.closed_moving) (rat <| rat_of_coef ·) (fun m r => ?_) (.inr ⟨rat, fun m p => ?_⟩)).2
  · have := moving_of_subsheaf (sh_Γ (l m).1 r)
    exact ⟨⟨this, moving_of_le_vars l this⟩, (s.Γ (l m).1 r).trans ((l m).2 ▸ t.Γ m (rat_freeze l r)).symm⟩
  · have := moving_K_inf_T (l m).1 p
    exact ⟨⟨this, moving_of_le_vars l this⟩, (s.K (l m).1 p).trans ((l m).2 ▸ t.K m p).symm⟩

variable {x : Axis c → Z → ℝ} (f : V.Fits x) (u : ∀ F ∈ V.axes, ∀ ψ, Profile ψ → f.wide.Mov (U F ψ)) (l : ∀ F, U F 0 ≤ F.T (V.w F + mass (x F)))
include u l

theorem moving_wide_subst (h : V.Mov X) : f.wide.Mov (φ X) := by
  refine s.mem h f.wide.closed_moving (fun _ _ _ r => moving_of_rational (V := f.wide) r) (fun {F _ _ _} m r => ?_) (u _ · _)
  have := Class.inf _ (moving_of_subsheaf (sh_Γ (V := f.wide) m r)) (Class.pow _ (u F m 0 .zero))
  rwa [inf_assoc, ← pow_inf, f.wide_w m, inf_eq_right.2 (l F)] at this

theorem comp {χ} (t : f.wide.Substitutes U' χ) : V.Substitutes (fun F ψ => χ (U F ψ)) (χ.comp φ fun _ _ _ => s.moving_wide_subst f u l) :=
  ⟨fun r => by rw [PartialRankEmbedding.comp_apply, s.rat r, t.rat r],
    fun m r => by rw [PartialRankEmbedding.comp_apply, s.Γ m r, t.Γ_inf m r (u _ m 0 .zero) (f.wide_w m ▸ l _)], fun m p => by rw [PartialRankEmbedding.comp_apply, s.K m p]⟩

end Substitutes

theorem subst_congr (h : ∀ F ∈ V.axes, U F = U' F) : V.subst U = V.subst U' := by
  have : V.Substitutes U = V.Substitutes U' := funext fun _ => propext ⟨(·.congr fun F m _ _ => by rw [h F m]), (·.congr fun F m _ _ => by rw [h F m])⟩
  unfold subst; rw [this]

theorem substitutes_of_only (u : ∀ F ψ, c.Alg (U F ψ) ∧ On F.sites (U F ψ)) (h : ∀ F (m : F ∈ V.axes), ∃ φ, (only m).Substitutes U φ) :
    V.Substitutes U (V.subst U) := by
  let W (s : Finset (Axis c)) (F : Axis c) (ψ) := if F ∈ s then U F ψ else F.K ψ ⊓ F.T (V.w F)
  obtain ⟨φ, s⟩ : ∃ φ, V.Substitutes (W V.axes) φ := by
    refine V.axes.induction_on' (motive := fun s => ∃ φ, V.Substitutes (W s) φ) ⟨_, substitutes_id (by simp [W])⟩ fun G s n _ new ⟨φ, k⟩ => ?_
    obtain ⟨χ, t⟩ := h G n
    have g : G ∈ (only n).axes := by simp
    have K {F} (m : F ∈ V.axes) (e : F ≠ G) ψ : (only n).Rat (W s F ψ) := by
      have d := V.disjoint m n e
      rw [one_rat]; unfold W; split
      exacts [⟨(u F ψ).1, On.compl (u F ψ).2 d.symm⟩, by in_class]
    have Γ {F} {ι : Type} [Finite ι] {B : L.Sub ι} (m : F ∈ V.axes) (e : F ≠ G) (r : V.Rat B) : (only n).Rat (F.Γ B ⊓ (W s F 0).pow ι) := by
      have := V.disjoint m n e; have := off_of_rat n r
      exact Class.inf _ (by rw [one_rat]; in_class) (Class.pow _ (K m e 0))
    refine ⟨χ.comp φ fun _ _ _ x => k.mem x (closed_moving _) (fun _ _ _ r => moving_of_rational (rat_freeze (only_le n) r)) (fun {F _ _ _} m r => ?_) fun {F _} m p => ?_,
      fun r => by rw [PartialRankEmbedding.comp_apply, k.rat r, t.rat (rat_freeze (only_le n) r)], fun {F _ _ _} m r => ?_, fun {F _} m p => ?_⟩
    · obtain rfl | e := eq_or_ne F G
      exacts [by simpa [W, new] using moving_of_subsheaf (sh_Γ g (rat_freeze (only_le n) r)), moving_of_rational (Γ m e r)]
    · obtain rfl | e := eq_or_ne F G
      exacts [by simpa [W, new] using moving_K_inf_T g p, moving_of_rational (K m e _)]
    · rw [PartialRankEmbedding.comp_apply, k.Γ m r]
      obtain rfl | e := eq_or_ne F G
      exacts [by simpa [W, new] using t.Γ g (rat_freeze (only_le n) r), (t.rat (Γ m e r)).trans (by simp [W, e])]
    · rw [PartialRankEmbedding.comp_apply, k.K m p]
      obtain rfl | e := eq_or_ne F G
      exacts [by simpa [W, new] using t.K g p, (t.rat (K m e _)).trans (by simp [W, e])]
  exact (s.congr (by simp +contextual [W])).subst

theorem substitutes_of_matching (R : Matching L L) (rat : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V.Rat B → R.Rel B B)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → R.Rel (F.Γ B ⊓ (F.T (V.w F)).pow ι) (F.Γ B ⊓ (U F 0).pow ι))
    (K : ∀ {F ψ}, F ∈ V.axes → Profile ψ → R.Rel (F.K ψ ⊓ F.T (V.w F)) (U F ψ)) :
    ∃ φ, V.Substitutes U φ ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, V.Mov X →
      ∃ Y Y' : ℕ → L.Sub ι, (∀ n, R.Rel (Y n) (Y' n)) ∧ Tendsto Y atTop (𝓝 X) ∧ Tendsto Y' atTop (𝓝 (φ X)) := by
  obtain ⟨φ, e⟩ := R.exists_pEmb le_rfl
  have dom {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : R.Rel X Y) : R.dom.closure X := R.dom.le_closure ⟨Y, h⟩
  have eq {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : R.Rel X Y) : φ.closure X = Y := (φ.closure_apply ⟨Y, h⟩).trans (e h)
  have l : V.Mov ≤ R.dom.closure := moving_le_of_generators R.dom.closed_closure (dom <| rat ·) (dom <| Γ · ·) (dom <| K · ·)
  refine ⟨φ.closure.restrict l, ⟨(eq <| rat ·), (eq <| Γ · ·), (eq <| K · ·)⟩, fun h => ?_⟩
  obtain ⟨Y, d, t⟩ := Class.closure_iff_seq.1 (l h)
  choose Y' r using d
  exact ⟨Y, Y', r, t, ((φ.closure.tendsto_iff (.of_forall (dom <| r ·)) (l h)).2 t).congr (eq <| r ·)⟩

end Vars
end GaussianFoundations.Points.Construction
