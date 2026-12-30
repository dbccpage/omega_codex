import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Barycentres

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Flag Filter Topology Set

variable {A J : Type*} {α : A → Type*} [∀ a, Lattice (α a)] [∀ a, BoundedOrder (α a)] [∀ a, RankLattice (α a)] [∀ a, CompleteSpace (α a)]

def HasMid (C : Set (∀ a, GaussianFoundations.Flag (α a))) : Prop := ∀ x ∈ C, ∀ y ∈ C, (fun a => mid (x a) (y a)) ∈ C

theorem exists_mem_of_hasMid {C : J → Set (∀ a, GaussianFoundations.Flag (α a))} (closed : ∀ j, IsClosed (C j)) (convex : ∀ j, HasMid (C j))
    (bdd : ∀ a, ∃ j B, ∀ x ∈ C j, ‖x a‖ ^ 2 ≤ B) (h : ∀ s : Finset J, ∃ x, ∀ j ∈ s, x ∈ C j) : ∃ x, ∀ j, x ∈ C j := by
  let p (f : Filter (∀ a, GaussianFoundations.Flag (α a))) := f.NeBot ∧ ∀ s ∈ f, ∃ t ∈ f, t ⊆ s ∧ HasMid t
  obtain ⟨f, le, ⟨ne, base⟩, min⟩ : ∃ f ≤ ⨅ j, 𝓟 (C j), Minimal p f := by
    refine zorn_le_nonempty₀ (α := (Filter _)ᵒᵈ) {f | p f.ofDual} (fun (c : Set (Filter _)) l chain f m => ?_) (.toDual (⨅ j, 𝓟 (C j))) ?_
    · have : Nonempty c := ⟨⟨f, m⟩⟩
      have d : Directed (· ≥ ·) fun f : c => f.1 := chain.directedOn.directed_val
      refine ⟨.toDual (⨅ f : c, f.1), ⟨iInf_neBot_of_directed' d fun f => (l f.2).1, fun s m => ?_⟩, fun f m => iInf_le (fun f : c => f.1) ⟨f, m⟩⟩
      obtain ⟨f, m⟩ := (mem_iInf_of_directed d s).1 m
      exact ((l f.2).2 s m).imp fun t k => ⟨mem_iInf_of_mem f k.1, k.2⟩
    have b := hasBasis_iInf_principal_finite C
    refine ⟨b.neBot_iff.2 fun n => (h n.toFinset).imp (by simp), fun s m => ?_⟩
    obtain ⟨t, n, l⟩ := b.mem_iff.1 m
    exact ⟨_, b.mem_of_mem n, l, fun x a y b => mem_iInter₂.2 fun j m => convex j x (mem_iInter₂.1 a j m) y (mem_iInter₂.1 b j m)⟩
  have (a : A) : ∃ y, Tendsto (fun x => Sq.mk (x a)) f (𝓝 y) := by
    have key (x y : GaussianFoundations.Flag (α a)) : ‖mid x y‖ ^ 2 ≤ ‖x‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2 - d2 x y ^ 2 / 4 := by simpa [d2_comm 0] using d2_mid_sq_le 0 x y
    let R := {r | ∃ᶠ x in f, ‖x a‖ ^ 2 ≤ r}
    obtain ⟨j, B, l⟩ := bdd a
    obtain ⟨v, glb⟩ := Real.exists_isGLB (s := R) ⟨B, Eventually.frequently (le (mem_iInf_of_mem j l))⟩ ⟨0, fun r m => m.exists.elim fun _ => (sq_nonneg _).trans⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε pos => ?_⟩)
    obtain ⟨r, m, -, lt⟩ := glb.exists_between_self_add (ε := ε ^ 2 / 8) (by positivity)
    have up : ∀ᶠ x in f, ‖x a‖ ^ 2 ≤ r := le_principal_iff.1 <| le_trans (min ⟨frequently_iff_neBot.1 m, fun s m =>
      let ⟨t, m, l, c⟩ := base _ (mem_inf_principal.1 m)
      ⟨_, inter_mem_inf m (mem_principal_self _), fun x k => l k.1 k.2, fun x ⟨p, (q : _ ≤ r)⟩ y ⟨p', (q' : _ ≤ r)⟩ =>
        ⟨c x p y p', show _ ≤ r by linarith [key (x a) (y a), sq_nonneg (d2 (x a) (y a))]⟩⟩⟩ inf_le_left) inf_le_right
    obtain ⟨t, m, l, c⟩ := base _ (up.and (not_frequently.1 fun (k : v - ε ^ 2 / 8 ∈ R) => (glb.1 k).not_gt (sub_lt_self _ (by positivity))))
    refine ⟨_, image_mem_map m, ?_⟩
    rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
    exact lt_of_pow_lt_pow_left₀ (a := d2 (x a) (y a)) 2 pos.le (by linarith [key (x a) (y a), (l p).1, (l q).1, not_le.1 (l (c x p y q)).2])
  choose y t using this
  exact ⟨fun a => (y a).1, fun j => (closed j).mem_of_tendsto (f := id) (tendsto_pi_nhds.2 fun a => (Sq.continuous_val.tendsto _).comp (t a))
    (le (mem_iInf_of_mem j (mem_principal_self _)))⟩

end RankTwoForms.Algebraicity₂.DeFinettiTheory
