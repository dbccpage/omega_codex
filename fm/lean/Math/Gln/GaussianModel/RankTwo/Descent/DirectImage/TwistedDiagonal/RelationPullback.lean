import Gln.GaussianModel.RankTwo.Descent.DirectImage.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.Basic
import Gln.GaussianModel.RankTwo.Descent.Frames.Embeddings
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S} {R T : Set Site}
set_option linter.unusedSectionVars false

theorem excess_inf_inf_of_indep {X Z Q : k.Sub Unit} (x : Indep X Q) (z : Indep Z Q) : exc (X ⊓ Q) (Z ⊓ Q) = exc X Z * rk Q := isProduct_inf.excess_tensor_eq x z

theorem exists_perm_of_sys {N A N' A' : k.Sub Unit} (c : R.Countable) (e : sys N A = sys N' A') (n : On Rᶜ N) (a : On Rᶜ A) (n' : On Rᶜ N') (a' : On Rᶜ A') :
    ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ perm g N = N' ∧ perm g A = A' := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨T, t, tn, ta⟩ := Sys.exists_sites N A
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (T := T ∩ (Rᶜ ∩ g ⁻¹' Rᶜ)) c (t.mono Set.inter_subset_left) 1 g (by grind) (by simp; grind)
  exact ⟨u, p, On.congr (On.inter tn (On.inter n (on_perm.1 n'))) q, On.congr (On.inter ta (On.inter a (on_perm.1 a'))) q⟩

theorem linear_const {ι : Type} [Finite ι] {X : S.const.lin.Sub ι} (o : On Y.sitesᶜ X) : Y.linear f (f X) := Class.le_adjoin _ _ ⟨f.range_self X, f.on o⟩

theorem linear_source : Y.linear f Y.source := (Class.adjoin_le.1 (le_refl (Y.linear f))).2 none

theorem linear_rel (n) {g : Equiv.Perm Site} (x : ∀ s ∈ Y.sites, g s = s) : Y.linear f (perm g (Y.rel n)) :=
  (Class.adjoin_le.1 (le_refl (Y.linear f))).2 (some (n, ⟨g, x⟩))

theorem linear_perm {ι : Type} [Finite ι] {K : k.Sub ι} {g : Equiv.Perm Site} (x : ∀ s ∈ Y.sites, g s = s) (h : Y.linear f K) : Y.linear f (perm g K) := by
  suffices l : Y.linear f ≤ (Y.linear f).preimage (perm g).toHom from l h
  refine Class.adjoin_le.2 ⟨fun _ _ _ p => Class.le_adjoin _ _ ⟨f.range.perm_mem g p.1,
    on_perm.2 (On.mono p.2 fun s n m => n (g.injective (x _ m) ▸ m))⟩, ?_⟩
  rintro (_ | p) <;> change Y.linear f (perm g _)
  · simpa [On.congr (h := 1) Y.on_source x] using linear_source
  · rw [Option.elim_some, ← perm_mul]
    exact linear_rel _ fun s m => by simp [p.2.2 s m, x s m]

theorem turn_unit (Θ) (X : k.Sub Unit) : turn Θ X = relImage Θ X := by
  ext y
  simp only [mem_turn, mem_relImage, Unique.forall_iff]; rfl

theorem takes_pow (M : Y.Meaning f) {K A δ} (h : M.Takes (ι := Unit) K A δ) (n : ℕ) : M.Takes (K.pow (Fin n)) (A.pow (Fin n)) (n * δ) := by
  have e {L : Lin} (X : L.Sub Unit) : (Lin.Sub.pi fun _ : Fin n => X).comap (.pull fun p => p.1) = X.pow (Fin n) := by ext; simp
  have := M.comap (.pull fun p => p.1) (M.pi fun _ : Fin n => h)
  rw [e, e] at this
  simpa using M.mono_left this (le_inf (by gcongr; exact M.le_source h) le_rfl)

theorem down_unit {L : Lin} [Tensor L] {Q : L.Sub Unit} (c : Cancel T ⊥ Q) (X : L.Sub Unit) : c.down X = c.ψ.preimage (X.pow _) := by
  ext y; simp [Cancel.mem_down]

variable (Y f) in
structure Rels (N : S.const.lin.Sub Unit) (A : Ω.Sub Unit) (h δ : ℝ) (K : k.Sub Unit) : Prop where
  linear : Y.linear f K
  le : K ≤ Y.source ⊓ f N
  corank : exc (Y.source ⊓ f N) K ≤ h
  takes (M : Y.Meaning f) : M.Takes K A δ

variable {N N' Q : S.const.lin.Sub Unit} {A A' : Ω.Sub Unit} {h h' δ δ' ε : ℝ} {K K' : k.Sub Unit}

theorem rels_base {n} (l : exc (Y.source ⊓ f (Y.base n)) (Y.rel n) ≤ h) (e : Y.err n ≤ δ) :
    Rels f Y (Y.base n) (Y.kernel n) h δ (Y.source ⊓ f (Y.base n) ⊓ Y.rel n) :=
  ⟨Class.inf _ (Class.inf _ linear_source (linear_const (Y.off n).1)) (by simpa using linear_rel (Y := Y) n (g := 1) (by simp)),
    inf_le_left, by rwa [excess_self_inf₃], fun M => M.mono_err (M.mono_left (M.rel n) inf_le_right) e⟩

namespace Rels
variable (r : Rels f Y N A h δ K)
include r

theorem mono (l : h ≤ h') (e : δ ≤ δ') : Rels f Y N A h' δ' K := ⟨r.linear, r.le, r.corank.trans l, fun M => M.mono_err (r.takes M) e⟩

protected theorem perm {g : Equiv.Perm Site} (x : ∀ s ∈ Y.sites, g s = s) : Rels f Y (perm g N) (perm g A) h δ (perm g K) := by
  have e : Y.source ⊓ f (perm g N) = perm g (Y.source ⊓ f N) := by simp [On.congr (h := 1) Y.on_source x]
  exact ⟨linear_perm x r.linear, e ▸ (perm g).mono r.le, by rw [e, Emb.excess_hom_eq]; exact r.corank, fun M => M.perm (r.takes M) x⟩

theorem exists_off (c : R.Countable) (d : Disjoint Y.sites R) (n : On Rᶜ N) (a : On Rᶜ A) : ∃ K, Rels f Y N A h δ K ∧ On Rᶜ K := by
  obtain ⟨T, t, tn, ta⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨g, U, x, -, -, u, o⟩ := exists_perm_fresh (S := Y.sites ∪ T ∩ Rᶜ) (Y.countable.union (t.mono Set.inter_subset_left)) c K
  have := r.perm fun s m => x s (.inl m)
  rw [On.congr (h := 1) (On.inter tn n) fun s m => x s (.inr m), On.congr (h := 1) (On.inter ta a) fun s m => x s (.inr m), perm_one, perm_one] at this
  exact ⟨_, this, by sites⟩

theorem times (d : Disjoint Y.sites T) (n : On Tᶜ N) (a : On Tᶜ A) (o : On Tᶜ K) (q : On T Q) : Rels f Y (N ⊓ Q) A (h * rk Q) (δ * rk Q) (K ⊓ f Q) := by
  refine ⟨Class.inf _ r.linear (linear_const (by sites)), ?_, ?_, fun M => M.mul_const (r.takes M) d o a q⟩ <;> rw [Hom.map_inf, ← inf_assoc]
  · exact inf_le_inf_right _ r.le
  · rw [excess_inf_inf_of_indep (by sites [f.on n, f.on q, Y.on_source]) (by sites [f.on q]), Emb.rk_eq]
    exact mul_le_mul_of_nonneg_right r.corank (rk_nonneg _)

protected theorem turn {Θ : S.const.lin.Sub _} (p : IsPacking Θ) (o : On Y.sitesᶜ Θ) : Rels f Y (turn Θ N) (turn (S.const.incl Θ) A) h δ (turn (f Θ) K) := by
  have q : IsPacking (f Θ) := ⟨p.source.elim fun Q e => ⟨f Q, by simpa using congr(f $e)⟩, by simpa using congr(f $p.target), by simpa using congr(f $p.functional),
    by simpa using congr(f $p.injective)⟩
  have e : Y.source ⊓ f (turn Θ N) = turnEmb q (Y.source ⊓ f N) := by
    rw [Hom.map_inf, turnEmb_of_indep q (On.indep_compl Y.on_source (f.on o)), map_turn, turnEmb_apply]
  have l : turn (f Θ) K ≤ Y.source ⊓ f (turn Θ N) := by rw [e, ← turnEmb_apply q]; exact (turnEmb q).mono r.le
  refine ⟨turn_unit _ K ▸ Class.relImage _ (linear_const o) r.linear, l, by rw [e, ← turnEmb_apply q, Emb.excess_hom_eq]; exact r.corank, fun M => ?_⟩
  rw [turn_unit _ A]
  exact M.mono_left (M.relImage_const (r.takes M) o) (le_inf (by simpa using l.trans inf_le_left) (turn_unit ..).le)

theorem sub (l : N' ≤ N) (n : On Y.sitesᶜ N') (a : On Y.sitesᶜ A') : Rels f Y N' A' h (δ + exc (A ⊓ S.const.incl N') A') (K ⊓ f N') := by
  refine ⟨Class.inf _ r.linear (linear_const n), inf_le_inf_right _ (r.le.trans inf_le_left), le_trans ?_ r.corank,
    fun M => M.mono (M.inf_const (r.takes M) n) le_rfl a le_rfl⟩
  rw [inf_comm K, excess_inf_right_of_le₂ inf_le_right]
  exact excess_mono₃ (inf_le_inf_left _ (f.mono l)) le_rfl

omit r in
theorem cancel (r : Rels f Y (N ⊓ Q) A (h * rk Q) (δ * rk Q) K) (p : 0 < rk Q) (n : Indep (S.const.incl N) (S.const.incl Q)) (a : Indep A (S.const.incl Q))
    (q : On Y.sitesᶜ Q) : ∃ K, Rels f Y N A h δ K := by
  obtain ⟨U₁, T₁, u₁, t₁, d₁, n₁, q₁⟩ := n.exists_countable
  obtain ⟨U₂, T₂, u₂, -, d₂, a₂, q₂⟩ := a.exists_countable
  obtain ⟨U, u, o⟩ := Site.exists_large (eventually_on K)
  rw [SitedFieldEmbedding.on_iff] at n₁ q₁ q₂
  obtain ⟨c, d⟩ := exists_cancel (E' := ⊥) (E := Q) (S := T₁ ∩ (T₂ ∩ Y.sitesᶜ)) (bot_lt_iff_ne_bot.2 (by rintro rfl; simp at p)) (t₁.mono Set.inter_subset_left)
    (Class.bot _) (On.inter q₁ (On.inter q₂ q)) (((u₁.union u₂).union u).union Y.countable)
  obtain ⟨cf, nf, gf⟩ : ∃ e : Cancel (T₁ ∩ (T₂ ∩ Y.sitesᶜ)) ⊥ (f Q), e.new = c.new ∧ ∀ X : k.Sub Unit, e.down X = (f c.ψ.graph).relPreimage (X.pow _) :=
    ⟨c.transport (f.toPHom ⊤) 1 ⟨trivial, trivial⟩ trivial trivial (by simp) (by simp) (by simp) rfl, Set.image_id _, fun X => by
      rw [down_unit]; exact congrArg (relPreimage · _) (PHom.graph_onMap _ trivial)⟩
  obtain ⟨ci, ni, gi⟩ : ∃ e : Cancel (T₁ ∩ (T₂ ∩ Y.sitesᶜ)) ⊥ (S.const.incl Q), e.new = c.new ∧
      ∀ X : Ω.Sub Unit, e.down X = (S.const.incl c.ψ.graph).relPreimage (X.pow _) :=
    ⟨c.transport (S.const.incl.toPHom ⊤) 1 ⟨trivial, trivial⟩ trivial trivial (by simp) (by simp) (by simp) rfl, Set.image_id _, fun X => by
      rw [down_unit]; exact congrArg (relPreimage · _) (PHom.graph_onMap _ trivial)⟩
  have w := Y.on_source
  have fn := f.on n₁
  have e : cf.down (Y.source ⊓ f N) = Y.source ⊓ f N := cf.down_off (by rw [nf]; sites)
  have l : cf.down K ≤ Y.source ⊓ f N := e ▸ cf.down_mono (r.le.trans (inf_le_inf_left _ (f.mono inf_le_left)))
  refine ⟨cf.down K, gf K ▸ Class.relPreimage _ (linear_const (by sites [c.on_ψ])) (Class.pow _ r.linear), l, ?_, fun M => ?_⟩
  · rw [cf.excess_down_right_eq_div (by rw [nf]; sites) (by rw [nf]; sites)]
    simpa [div_le_iff₀ p, inf_assoc] using r.corank
  have := M.relPreimage_const (takes_pow M (M.mul_const (r.takes M) (T := c.new) (by sites) (by sites) (by sites) c.on_Q) c.n) (R := c.ψ.graph) (by sites [c.on_ψ])
  rw [← gi, ci.down_off (by rw [ni]; sites), ← gf, inf_comm K, cf.down_inf (by simp), gf (f _), show (f c.ψ.graph).relPreimage ((f c.Q).pow _) = f (c.ψ.graph.relPreimage (c.Q.pow _)) by simp,
    show c.ψ.graph.relPreimage (c.Q.pow _) = ⊤ from top_unique (Lin.Map.image_le_iff.1 (le_sup_left.trans (c.range.le.trans (by gcongr; simp))))] at this
  refine M.mono_err (M.mono_left this (by simpa using l.trans inf_le_left)) (le_of_eq ?_)
  have s := c.scale
  rw [rk_bot, sub_zero] at s
  linear_combination δ * s

theorem embeds (e : Sys.Embeds S.const ε (sys (S.const.incl N') A') (sys (S.const.incl N) A)) (n : On Y.sitesᶜ N) (a : On Y.sitesᶜ A) (n' : On Y.sitesᶜ N')
    (a' : On Y.sitesᶜ A') (h0 : 0 ≤ h') (d0 : 0 ≤ δ') (lh : h ≤ h' * (1 - 2 * ε) * exc (S.const.incl N) A) (ld : δ ≤ (δ' * (1 - 2 * ε) - ε) * exc (S.const.incl N) A) :
    ∃ K, Rels f Y N' A' (h' * exc (S.const.incl N') A') (δ' * exc (S.const.incl N') A') K := by
  obtain ⟨N₁, A₁, s, ⟨E⟩⟩ := e.exists_right Y.countable (S.const.incl.on n') a'
  have rank := (abs_le.1 E.abs_rank_sub).1
  obtain ⟨Q, Q', Θ, p, ⟨c, c', ct⟩, ⟨pos, pos'⟩, ⟨i₁, i₂, i₃, i₄⟩, ⟨_, _, q, n₁, a₁, q', t⟩, le, near, _⟩ := E
  dsimp only at rank
  have same : exc N₁ A₁ = exc (S.const.incl N) A := by rw [← Sys.rank_sys, s, Sys.rank_sys]
  rw [same] at rank near
  obtain ⟨g, x, rfl, rfl⟩ := exists_perm_of_sys Y.countable s.symm (S.const.incl.on n) a n₁ a₁
  obtain ⟨Q, rfl⟩ := S.const.exists_incl c
  obtain ⟨Q', rfl⟩ := S.const.exists_incl c'
  obtain ⟨Θ, rfl⟩ := S.const.exists_incl ct
  obtain ⟨U₃, T₃, -, t₃, d₃, n₃, q₃⟩ := i₃.exists_countable
  obtain ⟨U₄, T₄, -, -, d₄, a₄, q₄⟩ := i₄.exists_countable
  rw [← SitedFieldEmbedding.map_perm] at n₃ le
  rw [SitedFieldEmbedding.on_iff] at q q' t n₃ q₃ q₄
  simp only [Emb.rk_eq] at pos pos' rank near
  obtain ⟨K, r, o⟩ := (r.perm x).exists_off (R := T₃ ∩ (T₄ ∩ Y.sitesᶜ)) (t₃.mono Set.inter_subset_left) (by sites) (by sites) (by sites)
  refine (((((r.times (Q := Q') (by sites) (by sites) (by sites) o (by sites)).turn (SubField.isPacking_of_emb _ p) t).sub (N' := N' ⊓ Q) (S.const.incl.le_iff.1 (by simpa using le))
    (by sites) a').mono ?_ ?_).cancel pos i₁ i₂ q)
  · nlinarith [mul_le_mul_of_nonneg_right lh pos'.le, mul_le_mul_of_nonneg_left rank h0]
  · have : exc (turn (S.const.incl Θ) (perm g A) ⊓ S.const.incl (N' ⊓ Q)) A' ≤ _ := le_trans (by
      rw [dist_comm, inf_comm, Hom.map_inf]; exact (excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)) near
    nlinarith [mul_le_mul_of_nonneg_right ld pos'.le, mul_le_mul_of_nonneg_left rank d0]

end Rels
end RankTwoForms.Descent.Twist
