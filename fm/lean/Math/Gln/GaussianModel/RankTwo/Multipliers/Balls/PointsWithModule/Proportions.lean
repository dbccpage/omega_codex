import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Algebra

noncomputable section
namespace RankTwoForms.Spot
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv SubsystemClass

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} (ψ : Spot k F L) {R U : Set Site} {C C' N N' A A' : Ω.Sub Unit} {X Y : SubsystemClass Ω} {P : Sys Ω}

private theorem exists_rep (X : SubsystemClass Ω) : ∃ C N A, On ψ.sitesᶜ C ∧ On ψ.sitesᶜ N ∧ On ψ.sitesᶜ A ∧ subsystemClassMk C N A = X :=
  let ⟨_, _, _, _, _, d, c, n, a, e⟩ := X.exists_off ψ.countable
  ⟨_, _, _, On.compl c d, On.compl n d, On.compl a d, e⟩

theorem wlog_on_compl_sites {p : (_ _ _ _ : Ω.Sub Unit) → Prop} (h : ∀ A B C D, On ψ.sitesᶜ A → On ψ.sitesᶜ B → On ψ.sitesᶜ C → On ψ.sitesᶜ D → p A B C D)
    (i : ∀ g A B C D, p (perm g A) (perm g B) (perm g C) (perm g D) → p A B C D) (A B C D) : p A B C D := by
  obtain ⟨T, t, o⟩ := exists_on_family ![A, B, C, D]
  obtain ⟨g, d⟩ := Site.exists_disjoint t ψ.countable
  have o (i) := On.compl (On.image (o i) g) d
  exact i g _ _ _ _ (h _ _ _ _ (o 0) (o 1) (o 2) (o 3))

theorem share_subsys (x : (subsystemClassMk C N A).Over k F) (c : On ψ.sitesᶜ C) (n : On ψ.sitesᶜ N) (a : On ψ.sitesᶜ A) :
    ψ.share (subsystemClassMk C N A) = exc (ψ.base C) (ψ (N ⊓ A)) / exc N A := by
  obtain ⟨kc, -, kn, fa, -⟩ := over_subsystemClassMk.1 x
  suffices ∀ C' N' A', (∃ T : Set Site, T.Countable ∧ Disjoint ψ.sites T ∧ On T C' ∧ On T N' ∧ On T A' ∧ subsystemClassMk C' N' A' = subsystemClassMk C N A) →
      exc (ψ C') (ψ (N' ⊓ A')) = exc (ψ.base C) (ψ (N ⊓ A)) by
    unfold share
    rw [this _ _ _ ((subsystemClassMk C N A).exists_off ψ.countable).choose_spec.choose_spec.choose_spec]; simp
  rintro C' N' A' ⟨T, t, d, c', n', a', e⟩
  obtain ⟨g, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 e.symm
  rw [on_perm] at c' n' a'
  obtain ⟨f, p, q⟩ := Site.exists_glue₂ (T := g ⁻¹' T ∩ ψ.sitesᶜ) ψ.countable ((t.preimage g.injective).mono Set.inter_subset_left) 1 g (by grind) (by simp; grind)
  rw [← Hom.map_inf, ← On.congr (On.inter c' c) q, ← On.congr (On.inter (Class.inf _ n' a') (Class.inf _ n a)) q, ← ψ.const kc c]
  simp only [ψ.map_perm p (ψ.le kc) c, ψ.map_perm p (F.inf (ψ.le kn) fa) (Class.inf _ n a)]
  simp

def copy (g : Perm Site) : Spot k F L :=
  have o {ι : Type} [Finite ι] {Y : Ω.Sub ι} (h : On (g '' ψ.sites)ᶜ Y) : On ψ.sitesᶜ (perm g⁻¹ Y) := by
    rwa [← on_image_perm (g := g), perm_perm_inv, g.image_compl]
  { sites := g '' ψ.sites
    countable := ψ.countable.image g
    base := ψ.base
    le := ψ.le
    spec := ⟨fun Y => perm g (ψ (perm g⁻¹ Y)), fun h => by simpa using ψ.spec.rk_eq ⟨F.perm_mem _ h.1, o h.2⟩, fun h h' l => by
      rw [← Hom.map_comap]
      exact (perm g).mono (ψ.spec.le_comap ⟨F.perm_mem _ h.1, o h.2⟩ ⟨F.perm_mem _ h'.1, o h'.2⟩ (by rw [← Hom.map_comap]; exact (perm _).mono l))⟩
    const x h := by simp [ψ.const (k.perm_mem _ x) (o h), ψ.base.map_perm _ x]
    on y h u := by simpa [Set.image_union] using On.image (ψ.on (F.perm_mem _ y) (o h) (On.image u g⁻¹)) g
    map_perm {_ _ Y f} p y h := by
      have := ψ.map_perm (g := g⁻¹ * f * g) (fun s m => by simp [p (g s) ⟨s, m, rfl⟩]) (F.perm_mem _ y) (o h)
      simp_all [perm_mul]
    stable {Y Z U} y d u z := by
      have := ψ.stable (Z := perm g⁻¹ Z) (F.perm_mem g⁻¹ y) (by simp [Set.disjoint_left] at d ⊢; grind) (On.image u g⁻¹) (by rw [← Equiv.image_compl]; exact On.image z _)
      rw [← (perm g).rk_eq, Hom.map_inf] at this
      simpa using this }

theorem exists_copy (c : R.Countable) : ∃ φ : Spot k F L, Disjoint φ.sites R ∧ φ.base = ψ.base ∧ ∀ X : SubsystemClass Ω, X.Over k F → φ.share X = ψ.share X := by
  obtain ⟨g, d⟩ := Site.exists_disjoint ψ.countable c
  refine ⟨ψ.copy g, d.symm, rfl, fun X x => ?_⟩
  obtain ⟨C, N, A, c, n, a, rfl⟩ := ψ.exists_rep X
  have o {Y : Ω.Sub Unit} (h : On ψ.sitesᶜ Y) : On (ψ.copy g).sitesᶜ (perm g Y) := g.image_compl _ ▸ On.image h g
  rw [ψ.share_subsys x c n a, ← subsystemClassMk_perm g, share_subsys _ (by rwa [subsystemClassMk_perm]) (o c) (o n) (o a)]
  simp [copy, ψ.base.map_perm _ (over_subsystemClassMk.1 x).1]

theorem rk_spec (a : F A) (o : On ψ.sitesᶜ A) : rk (ψ A) = rk A := ψ.spec.rk_eq ⟨a, o⟩

theorem value_mono (a : F A) (a' : F A') (o : On ψ.sitesᶜ A) (o' : On ψ.sitesᶜ A') (l : A ≤ A') : ψ A ≤ ψ A' := ψ.spec.mono ⟨a, o⟩ ⟨a', o'⟩ l

theorem excess_value_le_excess (a : F A) (a' : F A') (o : On ψ.sitesᶜ A) (o' : On ψ.sitesᶜ A') : exc (ψ A) (ψ A') ≤ exc A A' := ψ.spec.exc_value_le₂ ⟨a, o⟩ ⟨a', o'⟩

theorem map_inf_of_indep (a : F A) (a' : F A') (o : On ψ.sitesᶜ A) (o' : On ψ.sitesᶜ A') (i : Indep A A') : ψ (A ⊓ A') = ψ A ⊓ ψ A' := by
  refine ψ.spec.map_inf_of_rk ⟨a, o⟩ ⟨a', o'⟩ ?_
  rw [i.rk_inf, ← ψ.rk_spec a o]
  obtain ⟨U, u, u'⟩ := i
  exact ψ.stable (U := (U ∪ ψ.sites)ᶜ) a' (by sites) (by sites) (by sites [ψ.on a o u])

theorem map_sup_of_indep (a : F A) (a' : F A') (o : On ψ.sitesᶜ A) (o' : On ψ.sitesᶜ A') (i : Indep A A') : ψ (A ⊔ A') = ψ A ⊔ ψ A' :=
  (ψ.spec.map_inf_iff ⟨a, o⟩ ⟨a', o'⟩).1 (ψ.map_inf_of_indep a a' o o' i)

theorem share_nonneg (X) : 0 ≤ ψ.share X := by unfold share; exact div_nonneg (exc_nonneg ..) (Sys.rank_nonneg _)

theorem mul_share (x : (subsystemClassMk C N A).Over k F) (c : On ψ.sitesᶜ C) (n : On ψ.sitesᶜ N) (a : On ψ.sitesᶜ A) :
    exc N A * ψ.share (subsystemClassMk C N A) = exc (ψ C) (ψ (N ⊓ A)) := by
  obtain ⟨kc, -, -, -, p⟩ := over_subsystemClassMk.1 x
  rw [ψ.share_subsys x c n a, mul_div_cancel₀ _ p.ne', ← ψ.const kc c]

theorem share_le (x : X.Over k F) : ψ.share X ≤ X.share := by
  obtain ⟨C, N, A, c, n, a, rfl⟩ := ψ.exists_rep X
  obtain ⟨kc, l, kn, fa, p⟩ := over_subsystemClassMk.1 x
  rw [SubsystemClass.share_subsys, le_div_iff₀' p, ψ.mul_share x c n a, ← Hulls.excess_inf_right_of_le₂ l A]
  exact ψ.excess_value_le_excess (ψ.le kc) (F.inf (ψ.le kn) fa) c (by sites)

theorem share_le_one (x : X.Over k F) : ψ.share X ≤ 1 := (ψ.share_le x).trans x.share_le_one

theorem excess_value_inf_eq_excess (kn : k N) (fa : F A) (n : On ψ.sitesᶜ N) (a : On ψ.sitesᶜ A) : exc (ψ N) (ψ (N ⊓ A)) = exc N A := by
  have f := F.inf (ψ.le kn) fa
  rw [excess_of_ge₂ (ψ.value_mono f (ψ.le kn) (by sites) n inf_le_left), ψ.rk_spec f (by sites), ψ.rk_spec (ψ.le kn) n, excess_eq_rank_sub_rank_inf₂]

theorem share_full (p : P.Over k F) : ψ.share (full P) = 1 := by
  obtain ⟨N, A, T, -, d, n, a, rfl⟩ := P.exists_off ψ.countable
  obtain ⟨kn, fa, p⟩ := Sys.over_sys.1 p
  refine mul_left_cancel₀ p.ne' ?_
  rw [full_sys, ψ.mul_share (by simp [*]), ψ.excess_value_inf_eq_excess kn fa, mul_one] <;> sites

theorem share_mono (x : X.Over k F) (y : Y.Over k F) (l : X ≤ Y) : ψ.share X ≤ ψ.share Y := by
  obtain ⟨C, C', N, A, T, -, d, ⟨c, c', n, a⟩, m, rfl, rfl⟩ := exists_off_of_le l ψ.countable
  rw [ψ.share_subsys x, ψ.share_subsys y]
  · exact div_le_div_of_nonneg_right (excess_mono₃ (ψ.base.mono (over_subsystemClassMk.1 x).1 (over_subsystemClassMk.1 y).1 m) le_rfl) (exc_nonneg ..)
  all_goals sites

theorem share_submodular (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk C' N A).Over k F) :
    ψ.share (subsystemClassMk (C ⊔ C') N A) + ψ.share (subsystemClassMk (C ⊓ C') N A) ≤ ψ.share (subsystemClassMk C N A) + ψ.share (subsystemClassMk C' N A) := by
  revert C C' N A
  refine @wlog_on_compl_sites _ _ _ _ _ _ ψ _ (fun C C' N A c c' n a x y => ?_) (by simp [← Hom.map_inf, ← Hom.map_sup, -over_subsystemClassMk])
  rw [ψ.share_subsys x c n a, ψ.share_subsys y c' n a, ψ.share_subsys (x.sup y) (by sites) n a, ψ.share_subsys (x.inf y) (by sites) n a, ← add_div, ← add_div,
    ψ.base.map_sup (over_subsystemClassMk.1 x).1 (over_subsystemClassMk.1 y).1, ψ.base.map_inf (over_subsystemClassMk.1 x).1 (over_subsystemClassMk.1 y).1]
  exact div_le_div_of_nonneg_right (by simpa using Hulls.excess_submodular₄ (ψ.base C) (ψ (N ⊓ A)) (ψ.base C') (ψ (N ⊓ A))) (exc_nonneg ..)

theorem share_move (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk C N A').Over k F) :
    exc N A * ψ.share (subsystemClassMk C N A) ≤ exc N A' * ψ.share (subsystemClassMk C N A') + exc (N ⊓ A') A := by
  revert C N A A'
  refine @wlog_on_compl_sites _ _ _ _ _ _ ψ _ (fun C N A A' c n a a' x y => ?_) (by simp [← Hom.map_inf, -over_subsystemClassMk])
  obtain ⟨-, -, kn, fa, -⟩ := over_subsystemClassMk.1 x
  have := ψ.excess_value_le_excess (F.inf (ψ.le kn) (over_subsystemClassMk.1 y).2.2.2.1) (F.inf (ψ.le kn) fa) (by sites) (by sites)
  rw [Hulls.excess_inf_right_of_le₂ inf_le_left] at this
  rw [ψ.mul_share x c n a, ψ.mul_share y c n a']
  linarith [excess_triangle₄ (ψ C) (ψ (N ⊓ A')) (ψ (N ⊓ A))]

theorem share_between (x : (subsystemClassMk C N' A).Over k F) (y : (subsystemClassMk N' N A).Over k F) : exc N A * ψ.share (subsystemClassMk C N A) ≤ exc N' A * ψ.share (subsystemClassMk C N' A) ∧
    exc N A * (ψ.share (subsystemClassMk N' N A) - ψ.share (subsystemClassMk C N A)) ≤ exc N' A * (1 - ψ.share (subsystemClassMk C N' A)) := by
  revert C N N' A
  refine @wlog_on_compl_sites _ _ _ _ _ _ ψ _ (fun C N N' A c n n' a x y => ?_) (by simp [-over_subsystemClassMk])
  obtain ⟨kc, l, kn', fa, -⟩ := over_subsystemClassMk.1 x
  obtain ⟨-, l', kn, -⟩ := over_subsystemClassMk.1 y
  have m := ψ.value_mono (F.inf (ψ.le kn') fa) (F.inf (ψ.le kn) fa) (by sites) (by sites) (inf_le_inf_right A l')
  have q := Hulls.exc_sup_eq_sub_of_le (ψ.value_mono (ψ.le kc) (ψ.le kn') c n' l)
  rw [mul_sub, mul_sub, ψ.mul_share x c n' a, ψ.mul_share y n' n a, ψ.mul_share (y.of_le kc (l.trans l')) c n a, mul_one, ← ψ.excess_value_inf_eq_excess kn' fa n' a, ← q, ← q]
  constructor <;> gcongr

theorem excess_value_inf_sup_eq_mul (f : F C ∧ F A ∧ F N' ∧ F A') (o : On ψ.sitesᶜ C ∧ On ψ.sitesᶜ A) (c : On U C) (a : On U A) (n' : On (U ∪ ψ.sites)ᶜ N')
    (a' : On (U ∪ ψ.sites)ᶜ A') (l : A' ≤ N') : exc (ψ (C ⊓ N')) (ψ (A ⊔ A')) = exc (ψ C) (ψ A) * exc N' A' := by
  obtain ⟨fc, fa, fn, fb⟩ := f
  have m := ψ.value_mono fb fn (by sites) (by sites) l
  have r := ψ.rk_spec fb (by sites)
  have one {Z Y : Ω.Sub Unit} (z : F Z) (oz : On ψ.sitesᶜ Z) (u : On U Z) (y : F Y) (oy : On (U ∪ ψ.sites)ᶜ Y) : rk (ψ Z ⊓ ψ Y) = rk (ψ Z) * rk Y := by
    rw [← ψ.map_inf_of_indep z y oz, ψ.rk_spec (F.inf z y), ψ.rk_spec z oz, Indep.rk_inf] <;> sites
  have two {Y : Ω.Sub Unit} (y : F Y) (oy : On (U ∪ ψ.sites)ᶜ Y) : rk ((ψ C ⊔ ψ A) ⊓ ψ Y) = rk (ψ C ⊔ ψ A) * rk Y ∧ ψ C ⊓ ψ Y ⊔ ψ A ⊓ ψ Y = (ψ C ⊔ ψ A) ⊓ ψ Y := by
    have s {Z : L.Sub Unit} (z : On (U ∪ ψ.sites) Z) := ψ.stable (Z := Z) y (by sites) oy (by sites)
    have s₁ := s (Class.sup _ (ψ.on fc o.1 c) (ψ.on fa o.2 a))
    have s₂ := s (Class.inf _ (ψ.on fc o.1 c) (ψ.on fa o.2 a))
    have i : ψ C ⊓ ψ Y ⊔ ψ A ⊓ ψ Y ≤ (ψ C ⊔ ψ A) ⊓ ψ Y := sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    have e := rk_sup_add_inf (ψ C ⊓ ψ Y) (ψ A ⊓ ψ Y)
    rw [← inf_inf_distrib_right, one fc o.1 c y oy, one fa o.2 a y oy, ← add_mul, ← rk_sup_add_inf (ψ C)] at e
    exact ⟨by linarith [rk_mono i], eq_of_le_of_rk_le i (by linarith)⟩
  rw [ψ.map_inf_of_indep fc fn o.1 (by sites) (by sites), ψ.map_sup_of_indep fa fb o.2 (by sites) (by sites), excess_of_ge₂ l]
  have e : ψ C ⊓ ψ N' ⊔ (ψ A ⊔ ψ A') = (ψ C ⊔ ψ A) ⊓ ψ N' ⊔ ψ A ⊔ ψ A' := by rw [← (two fn n').2]; simp [sup_assoc]
  have e₁ := rk_sup_add_inf ((ψ C ⊔ ψ A) ⊓ ψ N' ⊔ ψ A) (ψ A')
  have e₂ := rk_sup_add_inf ((ψ C ⊔ ψ A) ⊓ ψ N') (ψ A)
  rw [show ((ψ C ⊔ ψ A) ⊓ ψ N' ⊔ ψ A) ⊓ ψ A' = (ψ C ⊔ ψ A) ⊓ ψ A' by order, (two fb a').1] at e₁
  rw [show (ψ C ⊔ ψ A) ⊓ ψ N' ⊓ ψ A = ψ A ⊓ ψ N' by order, (two fn n').1, one fa o.2 a fn n'] at e₂
  simp only [exc, e]
  linarith [rk_sup_add_inf (ψ A) (ψ A'), one fa o.2 a fb a']

theorem share_mul_full (x : X.Over k F) (p : P.Over k F) : ψ.share (X * full P) = ψ.share X := by
  have w := x.mul (over_full.2 p)
  obtain ⟨C, N, A, U, u, d, c, n, a, rfl⟩ := X.exists_off ψ.countable
  obtain ⟨N', A', T, -, d', n', a', rfl⟩ := P.exists_off (u.union ψ.countable)
  obtain ⟨kc, l, kn, fa, q⟩ := over_subsystemClassMk.1 x
  obtain ⟨kn', fa', q'⟩ := Sys.over_sys.1 p
  have fc := ψ.le kc; have fn := ψ.le kn; have fn' := ψ.le kn'
  have key {C} (f : F C) (c : On U C) := ψ.excess_value_inf_sup_eq_mul (A := N ⊓ A) (N' := N') (A' := N' ⊓ A') ⟨f, F.inf fn fa, fn', F.inf fn' fa'⟩ ⟨by sites, by sites⟩ c
    (by sites) (by sites) (by sites) inf_le_left
  have e : ψ (N ⊓ N' ⊓ (A ⊔ A')) = ψ (N ⊓ N') ⊓ ψ (N ⊓ A ⊔ N' ⊓ A') := by
    have : N ⊓ N' ⊓ (A ⊔ A') = N ⊓ N' ⊓ (N ⊓ A ⊔ N' ⊓ A') := by rw [kernel_inf_sup n a, kernel_inf_sup n] <;> first | sites | simp
    have r := key fn n
    rw [ψ.excess_value_inf_eq_excess kn fa (by sites) (by sites), ← Hulls.excess_self_inf₃ N A, ← Maass.excess_inf_sup_of_on_compl₂ n (by sites) (by sites) (by sites), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      ψ.rk_spec (F.inf fn fn') (by sites)] at r
    exact this ▸ ψ.spec.map_inf_of_rk ⟨F.inf fn fn', by sites⟩ ⟨Class.sup _ (F.inf fn fa) (F.inf fn' fa'), by sites⟩ (by linarith)
  rw [full_sys, subsystemClassMk_mul c n a (by sites) (by sites) (by sites)] at w ⊢
  refine mul_left_cancel₀ (over_subsystemClassMk.1 w).2.2.2.2.ne' ?_
  rw [ψ.mul_share w, e, Hulls.excess_inf_right_of_le₂ (ψ.value_mono (F.inf fc fn') (F.inf fn fn') _ _ (inf_le_inf_right _ l)), key fc c, ← ψ.mul_share x, Hulls.excess_self_inf₃,
    Maass.excess_inf_sup_of_on_compl₂ n a, mul_right_comm] <;> sites

theorem share_add_le (x : X.Over k F) (y : Y.Over k F) : ψ.share (X + Y) + ψ.share (X * Y) ≤ ψ.share X + ψ.share Y := by
  have p := x.mul (over_full.2 y.whole)
  have q := (over_full.2 x.whole).mul y
  rw [← ψ.share_mul_full x y.whole, ← ψ.share_mul_full y x.whole, mul_comm Y]
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [whole_subsystemClassMk, full_sys, subsystemClassMk_mul (S := S), subsystemClassMk_add (S := S), c, n, a, c', n', a'] at p q ⊢
  convert ψ.share_submodular p q using 4
  have := (over_subsystemClassMk.1 x).2.1; have := (over_subsystemClassMk.1 y).2.1
  order

end RankTwoForms.Spot
