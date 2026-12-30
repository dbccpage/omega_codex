import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Set Filter Topology Lin.Sub

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : I → Lin} {Ω : Lin} {A T : Set Site}

theorem exists_perm_on_union [Sited Ω] (c : A.Countable) (t : T.Infinite) (d : Disjoint A T) (X : Ω.Sub ι) :
    ∃ k : Perm Site, (∀ s ∈ A, k s = s) ∧ On (A ∪ T) (perm k X) := by
  obtain ⟨U, u, d', o⟩ := exists_on_union A X
  obtain ⟨w, inj⟩ := countable_iff_exists_injOn.1 u
  obtain ⟨g, e⟩ := Site.exists_extend u ((Subtype.val_injective.comp t.natEmbedding.injective).comp_injOn inj)
  have l : g '' U ⊆ T := forall_mem_image.2 fun s m => by simp [e s m]
  obtain ⟨k, f, q⟩ := Site.exists_glue₂ c u 1 g d' (by simpa using d.mono_right l)
  exact ⟨k, f, On.mono (On.copy o f) (union_subset_union_right _ ((image_congr q).le.trans l))⟩

theorem exists_supported_copy [∀ i, Sited (K i)] (c : A.Countable) (X : ∀ i, (K i).Sub ι) :
    ∃ k : I → Perm Site, (∀ i, ∀ s ∈ A, k i s = s) ∧ Families.supported K fun i => perm (k i) (X i) := by
  obtain ⟨u, inj, d⟩ := Site.exists_new ℕ c
  choose k f o using fun i => exists_perm_on_union c (infinite_range_of_injective inj) (disjoint_right.2 (forall_mem_range.2 d)) (X i)
  exact ⟨k, f, _, c.union (countable_range u), o⟩

namespace SitedUltraproduct
variable [∀ i, Tensor (K i)] [Tensor Ω] (Λ : SitedUltraproduct 𝒰 K Ω)

theorem isPacking_lim {Φ : ∀ i, (K i).Sub (ι ⊕ Unit)} (p : Families.supported K Φ) (h : ∀ i, IsPacking (Φ i)) : IsPacking (Λ.lim Φ) := by
  have k {κ : Type} [Finite κ] (f : Mat _ κ) (e : ∀ i, Φ i ⊓ Lin.Sub.ker f = ⊥) : Λ.lim Φ ⊓ Lin.Sub.ker f = ⊥ := by
    rw [Lin.Sub.ker, ← Λ.lim_bot (ι := κ), ← Λ.lim_comap f (Families.bot _), ← Λ.lim_inf p (Families.comap _ (Families.bot _))]
    simp only [e, Λ.lim_bot]
  refine ⟨⟨Λ.lim fun i => packBase (Φ i), ?_⟩, by simp [← Λ.lim_map _ p, (h _).target], k _ fun i => (h i).functional, k _ fun i => (h i).injective⟩
  rw [← Λ.lim_map _ p, ← Λ.lim_pow (Q := fun i => packBase (Φ i)) (Families.comap _ (Families.map _ p))]
  simp only [(h _).packs.map_fst]

variable [Λ.Termwise]
include Λ

theorem rich (h : ∀ i, Rich (K i)) : Rich Ω := by
  refine ⟨fun ι _ _ => ?_, fun g R r f ι _ X _ ε pos => ?_⟩
  · choose Φ p _ using fun i => (h i).packings ι
    obtain ⟨k, -, s⟩ := exists_supported_copy countable_empty Φ
    exact ⟨_, Λ.isPacking_lim s fun i => (p i).perm _, trivial⟩
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  obtain ⟨S, c, o⟩ := id x
  choose Θ _ off p d using fun i => (h i).swaps g R r f (X := X i) trivial _ (half_pos pos)
  obtain ⟨k, fix, s⟩ := exists_supported_copy (r.union (c.union (c.image g))) Θ
  generalize e : (fun i => perm (k i) (Θ i)) = Θ' at s
  have off' i : On Rᶜ (Θ' i) := by
    simpa only [← e, (k i).image_compl, Site.image_of_fix fun s m => fix i s (.inl m)] using On.image (off i) (k i)
  have d' i : dist (turn (Θ' i) (X i)) (perm g (X i)) ≤ ε / 2 := by
    have := (d i).le
    rwa [← (perm (k i)).dist_eq, map_turn, On.fixed (o i) fun s m => fix i s (.inr (.inl m)),
      On.fixed (On.image (o i) g) fun s m => fix i s (.inr (.inr m)), congrFun e i] at this
  have a : Families.supported K fun i => packAlong ι (Θ' i) := Families.inter _ fun _ => Families.comap _ s
  have b : Families.supported K fun i => ((X i).left Unit).comap (.fst : Mat (_ ⊕ ι) _) := Families.comap _ (Families.left _ x)
  have q : Λ.lim (fun i => turn (Θ' i) (X i)) = turn (Λ.lim Θ') (Λ.lim X) := by
    simp only [turn, pack]
    rw [Λ.lim_map _ (Families.inf _ a b), Λ.lim_inf a b, Λ.lim_comap _ (Families.left _ x), Λ.lim_left x]
    simp only [packAlong]; rw [Λ.lim_inter fun _ => Families.comap _ s]; simp only [Λ.lim_comap _ s]
  refine ⟨Λ.lim Θ', trivial, Λ.on_lim s (.of_forall off'), Λ.isPacking_lim s (e ▸ fun i => (p i).perm _), ?_⟩
  rw [← q, ← Λ.lim_perm g x]
  exact (le_of_tendsto' (Λ.tendsto_dist (Families.map _ (Families.inf _ a b)) (Families.perm_mem _ g x)) d').trans_lt (half_lt_self pos)

variable [Unbounded (𝒰 : Filter I)] [∀ i, Complete (K i)] (h : ∀ i, Rich (K i))
include h
omit [Λ.Termwise]

theorem exists_isCompl (X : Ω.Sub ι) : ∃ C, IsCompl X C := by
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  obtain ⟨S, c, o⟩ := id x
  obtain ⟨ε, pos, t, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose C _ a b using fun i => SubField.complement le_rfl (h i).packings (h i).swaps (X := X i) trivial (pos i)
  obtain ⟨k, f, s⟩ := exists_supported_copy c C
  refine ⟨Λ.lim fun i => perm (k i) (C i), .of_le ?_ ?_⟩
  · rw [← Λ.lim_inf x s, ← Λ.lim_bot, Λ.lim_le_iff (Families.inf _ x s) (Families.bot _)]
    exact squeeze_zero (by simp) (fun i => by simpa [On.fixed (o i) (f i)] using ((perm (k i)).rk_eq _).trans_le (a i)) t
  · rw [← Λ.lim_sup x s, ← Λ.lim_top, Λ.lim_le_iff (Families.top _) (Families.sup _ x s)]
    exact squeeze_zero (by simp) (fun i => by simpa [On.fixed (o i) (f i)] using ((perm (k i)).excess_hom_eq ..).trans_le (b i)) t

theorem exists_injective {X : Ω.Sub ι} (r : rk X = 1) : ∃ Γ : Ω.Sub (ι ⊕ Unit), Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ ∧ X ⊓ Γ.comap .inl = ⊥ := by
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  obtain ⟨S, c, o⟩ := id x
  obtain ⟨ε, pos, t, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  have (i : I) : ∃ Γ : (K i).Sub (ι ⊕ Unit), Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ ∧
      rk (X i ⊓ Γ.comap .inl) ≤ ε i + (rk (X i) - rk (X i) * (max 1 (rk (X i)))⁻¹) := by
    obtain ⟨Q, -, q, e⟩ := Class.Ample.exists_rk (P := (⊤ : Class (K i))) (t := (max 1 (rk (X i)))⁻¹) ⟨⟨Class.closed_top, fun _ _ => id⟩, (h i).packings⟩
      c (by positivity) (inv_le_one_of_one_le₀ (by simp))
    have r := rk_inf_pow (On.indep_compl (o i) q); rw [e] at r
    obtain ⟨Γ, -, a, b, d⟩ := SubField.exists_graph (α := Unit) le_rfl (h i).packings (h i).swaps (X := X i ⊓ Q.pow ι) trivial
      (by rw [r]; simpa using mul_inv_le_one_of_le₀ (le_max_right 1 (rk (X i))) (by positivity)) (pos i)
    refine ⟨Γ, a, b, (rk_le_rk_add_excess _ _).trans (add_le_add d ((excess_inf_right_le ..).trans ?_))⟩
    rw [excess_of_ge₂ inf_le_left, r]
  choose Γ a b d using this
  obtain ⟨k, f, s⟩ := exists_supported_copy c Γ
  refine ⟨Λ.lim fun i => perm (k i) (Γ i), ?_, ?_, bot_unique ?_⟩
  · simp only [← Λ.lim_map _ s, ← Hom.map_map, a]; simp
  · simp only [← Λ.lim_comap _ s, ← Hom.map_comap, b]; simp
  have s' := Families.comap (f := .inl) _ s
  rw [← Λ.lim_comap _ s, ← Λ.lim_inf x s', ← Λ.lim_bot, Λ.lim_le_iff (Families.inf _ x s') (Families.bot _)]
  have u := r ▸ Λ.tendsto_rk x
  refine squeeze_zero (by simp) (fun i => le_trans ?_ (d i)) (by simpa using t.add (u.sub (u.mul (((tendsto_const_nhds (x := 1)).max u).inv₀ (by simp)))))
  rw [← (perm (k i)).rk_eq]; simp [On.fixed (o i) (f i)]

theorem hasGeneric : HasGeneric Ω := by
  refine ⟨Λ.exists_isCompl h, fun {ι _ X' X} l r => ?_⟩
  obtain ⟨C, c⟩ := Λ.exists_isCompl h X'
  obtain ⟨Y, rfl, d⟩ : ∃ Y, X' ⊔ Y = X ∧ X' ⊓ Y = ⊥ :=
    ⟨C ⊓ X, by simp [← sup_inf_assoc_of_le _ l, c.sup_eq_top], by simp [← inf_assoc, c.inf_eq_bot]⟩
  replace r : rk Y = 1 := by linarith [rk_sup_add_inf X' Y, rk_eq_zero.2 d]
  obtain ⟨Γ, a, b, k⟩ := Λ.exists_injective h r
  obtain ⟨Ψ, m⟩ : ∃ Ψ : Ω.Sub (ι ⊕ Unit), ∀ x y, Ψ.Rel x y ↔ ∃ z, (x - z ∈ X' ∧ z ∈ Y) ∧ Γ.Rel z y :=
    ⟨Γ.relComp (X'.comap (.fst - .snd) ⊓ Y.comap .snd), fun x y => by rw [rel_relComp]; simp [Lin.Sub.Rel]⟩
  have inl {R : Ω.Sub (ι ⊕ Unit)} {x} : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]
  have inr {R : Ω.Sub (ι ⊕ Unit)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]
  refine ⟨Ψ, Lin.Sub.ext fun x => ?_, Lin.Sub.ext fun x => ?_, top_unique fun y _ => ?_, bot_unique fun y t => ?_⟩
  · simp only [mem_map_fst, m, Lin.Sub.mem_sup]
    refine ⟨fun ⟨_, z, t, _⟩ => ⟨_, t.1, z, t.2, by simp⟩, ?_⟩
    rintro ⟨w, s, z, t, rfl⟩
    exact (mem_map_fst.1 (a.ge trivial)).imp fun _ q => ⟨z, ⟨by simpa, t⟩, q⟩
  · rw [inl, m]
    exact ⟨fun ⟨z, t, q⟩ => by simpa [Lin.Sub.mem_bot.1 (k.le ⟨t.2, inl.2 q⟩)] using t.1, fun t => ⟨0, by simpa⟩⟩
  · obtain ⟨z, t, q⟩ := mem_relImage.1 ((rk_eq_card.1 (by simp [rk_relImage, a, b, k, r]) : Γ.relImage Y = ⊤).ge (x := y) trivial)
    exact mem_map_snd.2 ⟨z, (m ..).2 ⟨z, by simpa, q⟩⟩
  · obtain ⟨z, s, q⟩ := (m ..).1 (inr.1 t)
    exact b.le (inr.2 (Lin.Sub.mem_bot.1 (d.le (Lin.Sub.mem_inf.2 ⟨by simpa using s.1, s.2⟩)) ▸ q))

end SitedUltraproduct

theorem SitedUltraproduct.range_of_diagonal {K K' Ω' : Lin} [Sited K] [Complete K] [Sited K'] [Sited Ω] [Sited Ω'] (Λ : SitedUltraproduct 𝒰 (fun _ => K) K') [Λ.Termwise]
    (Λ' : SitedUltraproduct 𝒰 (fun _ => Ω) Ω') [Λ'.Termwise] (j : SitedFieldEmbedding K Ω) {X : K'.Sub ι} {Y} (e : Λ.fEmb Λ' (fun _ => j) X = Λ'.diagonal Y) : j.range Y := by
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  rw [fEmb_lim _ _ _ x, diagonal_apply, Λ'.lim_eq_iff (supported_fEmb _ x) (Families.supported_const Y)] at e
  exact j.range.closed.of_tendsto (tendsto_iff_dist_tendsto_zero.2 e) (.of_forall fun _ => j.range_self _)

end GaussianFoundations.Nullstellensatz
