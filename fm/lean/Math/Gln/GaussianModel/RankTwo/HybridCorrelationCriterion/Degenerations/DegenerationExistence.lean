import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Algebraicity₂

variable {E k k' k'' P Ω Ω' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Tensor k''] [Tensor P] [Tensor Ω] [Tensor Ω'] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {f'' : SitedFieldEmbedding E k''}
  {R S : Set Site} {ι I : Type} [Finite ι] {i : SitedFieldEmbedding k Ω} {i' : SitedFieldEmbedding k' Ω'} {p : SitedFieldEmbedding P Ω} {p' : SitedFieldEmbedding P Ω'}

namespace Deg
variable (ε : Deg f' f'' S) (δ : Deg f f' R) (𝒰 : Ultrafilter I)

theorem off_right {X : k.Sub ι} (x : On (S ∪ R)ᶜ X) : On Rᶜ X := On.mono x (by simp)

theorem off_left {X : k.Sub ι} (x : On (S ∪ R)ᶜ X) : On Sᶜ X := On.mono x (by simp)

theorem off_union {X : k.Sub ι} (d : Disjoint S R) (x : On (S ∪ R)ᶜ X) : On Sᶜ (δ X) := δ.off d (off_right x) (off_left x)

def comp (d : Disjoint S R) : Deg f f'' (S ∪ R) where
  toFun X := ε (δ X)
  rk_eq x := (ε.rk_eq (δ.off_union d x)).trans (δ.rk_eq (off_right x))
  le_comap x y l := ε.le_comap (δ.off_union d x) (δ.off_union d y) (δ.le_comap (off_right x) (off_right y) l)
  «on» x o := On.mono (ε.on (δ.off_union d x) (δ.on (off_right x) o)) (by grind)
  base x := (congrArg _ (δ.base (off_right x))).trans (ε.base (off_left x))
  countable := ε.countable.union δ.countable

theorem map_pack {Φ : E.Sub (ι ⊕ Unit)} {Y} (p : IsPacking Φ) (o : On S Φ) (d : Disjoint S R) (y : On (S ∪ R)ᶜ Y) : δ (pack (f Φ) Y) = pack (f' Φ) (δ Y) := by
  have r := On.compl o d.symm
  have a := (On.indep_compl (f.on o) (off_left y)).symm; have b := (On.indep_compl (f'.on o) (δ.off_union d y)).symm
  have q : IsPacking (f Φ) := p.hom f.toHom; have q' : IsPacking (f' Φ) := p.hom f'.toHom
  replace y := off_right y
  have e := δ.map_inf_of_rk (f.on r) (Class.comap (f := .fst) _ y) <| by
    rw [δ.base r, δ.map_comap_fst y, inf_comm, inf_comm (f Φ), PSpec.rk_comap_fst_inf, PSpec.rk_comap_fst_inf, q.packs.map_fst, q'.packs.map_fst,
      ← q.packs.unpack_pack, ← q'.packs.unpack_pack, q.packs.rk_unpack, q'.packs.rk_unpack, q.rk_pack a, q'.rk_pack b, δ.rk_eq y, ← Hom.map_comap, ← Hom.map_comap,
      Emb.rk_eq, Emb.rk_eq]
  refine δ.eq_of_ge (Class.pack _ (f.on r) y) (le_trans ?_ (δ.map_le _ (Class.inf _ (f.on r) (Class.comap _ y)))) (by rw [q.rk_pack a, q'.rk_pack b, δ.rk_eq y])
  rw [e, δ.base r, δ.map_comap_fst y]; rfl

variable {δ} in
theorem Rises.of_unit [IsRich E] {g : SitedFieldEmbedding E P} (c : i.comp f = p.comp g) (c' : i'.comp f' = p'.comp g)
    (h : ∀ (Y : k.Sub Unit) Z, On Rᶜ Y → On Rᶜ Z → rk (i Y ⊓ p Z) ≤ rk (i' (δ Y) ⊓ p' Z)) : δ.Rises i i' p p' := by
  intro ι _ Y Z y z
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ((rk_le_card _).trans (by simp)).trans (rk_nonneg _)
  obtain ⟨U, u, oY, oZ⟩ := Site.exists_large ((eventually_on Y).and (eventually_on Z))
  obtain ⟨Φ, q, o⟩ : ∃ Φ : E.Sub (ι ⊕ Unit), IsPacking Φ ∧ On (U ∪ R)ᶜ Φ := by
    obtain ⟨Φ, q, -⟩ := (rich_top (Ω := E)).packings ι
    obtain ⟨T, t, o⟩ := Site.exists_large (eventually_on Φ)
    obtain ⟨g, d⟩ := Site.exists_disjoint t (u.union δ.countable)
    exact ⟨_, q.perm g, On.compl (On.image o g) d⟩
  have d : Disjoint (U ∪ R)ᶜ R := disjoint_compl_left.mono_right Set.subset_union_right
  have e {L : Lin} [Tensor L] (σ : SitedFieldEmbedding E L) {A B : L.Sub ι} (a : On (U ∪ R) A) (b : On U B) : rk (pack (σ Φ) A ⊓ pack (σ Φ) B) = rk (A ⊓ B) / Nat.card ι := by
    rw [← (q.hom σ.toHom).packs.pack_inf]; exact (q.hom σ.toHom).rk_pack (On.indep_compl (Class.inf _ a (On.inl b)) (σ.on o))
  have := h _ _ (Class.pack _ (f.on (On.compl o d.symm)) y) (Class.pack _ (g.on (On.compl o d.symm)) z)
  simp only [δ.map_pack q o d (On.mono (On.inter oY y) (by grind)), Hom.map_pack, show i (f Φ) = p (g Φ) from congrArg (· Φ) c,
    show i' (f' Φ) = p' (g Φ) from congrArg (· Φ) c'] at this
  exact (div_le_div_iff_of_pos_right (mod_cast Nat.card_pos)).1
    ((e (p.comp g) (i.on (On.inl oY)) (p.on oZ)).ge.trans (this.trans (e (p'.comp g) (i'.on (δ.on y oY)) (p'.on oZ)).le))

variable [Complete E] [Complete k]

theorem degenerationUltrapower_comp [Complete k'] (d : Disjoint S R) {X : (FieldUltrapower 𝒰 k).Sub ι} (o : On (S ∪ R)ᶜ X) : (ε.comp δ d).upow 𝒰 X = ε.upow 𝒰 (δ.upow 𝒰 X) := by
  obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on o
  have := δ.hasLim fun i => off_right (x i)
  rw [degenerationUltrapower_ultralimit _ _ x, δ.degenerationUltrapower_ultralimit _ fun i => off_right (x i), ε.degenerationUltrapower_ultralimit _ fun i => δ.off_union d (x i)]; rfl

variable {δ} in
theorem Rises.upow [Complete P] (h : δ.Rises i i' p p') (𝒰 : Ultrafilter I) : (δ.upow 𝒰).Rises (i.upow 𝒰) (i'.upow 𝒰) (p.upow 𝒰) (p'.upow 𝒰) := by
  intro ι _ Y Z a b
  obtain ⟨Y, _, y, rfl⟩ := exists_ultralimit_on a
  obtain ⟨Z, _, z, rfl⟩ := exists_ultralimit_on b
  have := δ.hasLim y
  simp only [δ.degenerationUltrapower_ultralimit _ y, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, ← ultralimit_inf]
  exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (tendsto_rk_ultralimit ..) fun n => h (y n) (z n)

end Deg

theorem exists_shadow [Complete Ω] [Complete P] [IsRich P] {g : SitedFieldEmbedding E P} (c : i.comp f = p.comp g) (q : SitedFieldEmbedding P Ω') (r : R.Countable) (big : R.Infinite) :
    ∃ δ : Deg f g R, δ.Rises i q p q := by
  obtain ⟨s⟩ := nonempty_retraction p r big
  refine ⟨⟨⟨fun X => s (i X), fun x => (s.rk_eq (i.on x)).trans (Emb.rk_eq ..), fun x y l => s.le_comap (i.on x) (i.on y) (i.le_comap l)⟩,
    ⟨fun x o => s.on (i.on x) (i.on o), fun {_ _ X} x => (congrArg (s <| · X) c).trans (s.fixes (g.on x))⟩, r⟩, fun ι _ Y Z y z => ?_⟩
  rw [← q.map_inf, Emb.rk_eq]
  simpa only [s.fixes z] using s.le_rk_inf (i.on y) (p.on z)

theorem exists_blinding {K F : Ground} {e : K.Hom F} {Q Q' : Residue e} (x : Degeneration Q Q') (r : R.Countable) (big : R.Infinite) :
    ∃ δ : Deg Q.base.emb Q'.base.emb R, δ.Rises Q.near.emb Q'.near.emb Q.far.emb Q'.far.emb := by
  obtain ⟨u, v, i⟩ : ∃ u : Label Q'.N.k ℝ, u.IsUniform ∧ u.In (On R) := by
    obtain ⟨u, T, v, -, t, -, i⟩ := (rich_top (Ω := Q'.N.k)).packings.exists_isUniform Set.countable_empty
    obtain ⟨g, -, l⟩ := Remote.exists_perm_into Set.countable_empty t big (by simp) (by simp)
    exact ⟨_, v.image (perm g), fun V => On.mono (On.image (i V) g) l⟩
  have int {ι : Type} [Finite ι] {Y : Q.N.k.Sub ι} (o : On Rᶜ Y) := u.hasIntegral_flag fun t => i.off (x.on o t)
  refine ⟨⟨⟨fun Y => u.integral (x.flag Y), fun o => (v.rk_eq_mean (int o) (x.scoresIn _)).trans (x.mean _), fun o o' l => (int o).le ((int o').comap _) (x.le_comap l)⟩,
    ⟨fun o o' => (int o).mem (On.closed _) (fun V => On.mono (i V) Set.subset_union_right) (x.on (On.inl o')),
      fun o => v.eq (int (Q.base.emb.on o)) (u.hasIntegral_on i (Q'.base.emb.on o)) fun t m => by simp [x.base, Flag.ind_apply, m.1, m.2.le]⟩, r⟩,
    .of_unit (g := e.emb) (congrArg (·.emb) Q.comm) (congrArg (·.emb) Q'.comm) fun Y Z y z => ?_⟩
  obtain ⟨S, c, s⟩ := Site.exists_large (eventually_on Y)
  obtain ⟨P, rfl, -⟩ := Nullstellensatz.exists_spins c r
  have pi {L : Lin} [Tensor L] (A B : L.Sub Unit) : rk ((Lin.Sub.pi fun _ : Unit => A) ⊓ .pi fun _ => B) = rk (A ⊓ B) := by
    rw [show ((Lin.Sub.pi fun _ : Unit => A) ⊓ .pi fun _ => B) = .pi fun _ => A ⊓ B by ext; simp [forall_and]]; simp [rk_pi]
  have := x.le P 1 (.pi fun _ => Z) fun _ : Unit => s
  simp only [Lax.map_pi, pi, copySum, zero_add, Flag.map_apply, Flag.Map.ofEmb_apply, P.copy_zero, Nat.cast_one] at this
  refine le_of_eq_of_le ?_ (this.trans ((v.image Q'.near.emb.toEmb).rk_eq (((int y).image Q'.near.emb).inf
    (Label.hasIntegral_on (fun V => Q'.near.emb.on (i V)) (Q'.far.emb.on z)))).ge)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => rk (Q.near.emb Y ⊓ Q.far.emb Z)) (.of_forall fun t m => by simp at m; simp [Flag.ind_apply, m, m.1.not_ge])]; simp

end RankTwoForms.Hybrid
