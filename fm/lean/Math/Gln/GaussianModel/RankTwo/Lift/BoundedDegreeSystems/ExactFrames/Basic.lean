import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.LipschitzBounds
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Lift Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w γ : Weight P} {𝒰 𝒱 : Set (Set P)} {g : Equiv.Perm Site}
  {κ a a' b b' A A' H H' M s ε ε' : ℝ}

namespace Lift.Amb
variable {N N' V V' : Amb K P} {X : K.Mod Unit}

structure IsCopy (N N' : Amb K P) (g : Equiv.Perm Site) : Prop where
  source : move g N.source = N'.source
  kernel (z) : perm g (span N.source ⊓ N.kernel z) = span N'.source ⊓ N'.kernel z
  rank : N.rank = N'.rank

theorem share_inf_kernel (l : X ≤ N.source) (w : Weight P) (θ) :
    N.share w θ X = w.lenShare (vanish N.source (fun z => span N.source ⊓ N.kernel z) fun _ => θ) X / N.rank :=
  congrArg (· / _) (w.lenShare_congr fun _ => inf_vanish (l.trans (le_sub_span _)) (le_sub_span _)).symm

namespace IsCopy
variable (c : N.IsCopy N' g)
include c

protected theorem symm : N'.IsCopy N g⁻¹ := ⟨by simp [← c.source], fun z => by rw [← c.kernel]; simp, c.rank.symm⟩

theorem span_eq : perm g (span N.source) = span N'.source := by rw [← c.source, span_move]

protected theorem le (l : X ≤ N.source) : move g X ≤ N'.source := by simpa [← c.source]

protected theorem within (l : N.source ≲ X) : N'.source ≲ move g X := by simpa [← c.source]

theorem colen_eq (κ X) : N'.colen κ (move g X) = N.colen κ X := by simp only [colen, ← c.source, len_move, c.rank]

theorem share_eq (l : X ≤ N.source) (w θ) : N'.share w θ (move g X) = N.share w θ X := by
  rw [share_inf_kernel l, share_inf_kernel (c.le l), ← w.lenShare_move g _ X]
  simp only [move_vanish, c.kernel, c.source, c.rank]

protected theorem mul (d : V.IsCopy V' g) (n : N.Valid) (v : V.Valid) (n' : N'.Valid) (v' : V'.Valid) (o : Disjoint N.sites V.sites)
    (o' : Disjoint N'.sites V'.sites) : (N * V).IsCopy (N' * V') g := by
  refine ⟨by simp [c.source, d.source], fun z => ?_, by simp [c.rank, d.rank]⟩
  have e {N V : Amb K P} (n : N.Valid) (v : V.Valid) (o : Disjoint N.sites V.sites) :=
    inf_inf_sup (Lies.span n.lies) (n.kernel_on z) (Lies.span (Lies.compl v.lies o)) (On.mono (v.kernel_on z) o.subset_compl_left)
  simp only [mul_source, mul_kernel, span_mul]
  rw [← e n v o, ← e n' v' o', Hom.map_inf, Hom.map_inf, Hom.map_sup, c.kernel, d.kernel, c.span_eq, d.span_eq]

theorem hulls (h : N.Hulls w γ 𝒰 κ a b H ε) : N'.Hulls w γ 𝒰 κ a b H ε where
  lower k o t l v := by simpa only [c.symm.share_eq l, c.symm.colen_eq] using h.lower k o t (c.symm.le l) (c.symm.within v)
  upper u k o m := (h.upper u k o m).elim fun _ ⟨l, v, h⟩ => ⟨_, c.le l, c.within v, by simpa only [c.share_eq l, c.colen_eq] using h⟩

theorem counts (h : N.Counts w γ 𝒰 κ a b H ε) : N'.Counts w γ 𝒰 κ a b H ε := by
  obtain ⟨R, p, q⟩ := h.generic
  have e (w : Weight P) : w.share N'.kernel (perm g (span N.source ⊓ R)) ≤ w.share N.kernel R := by
    rw [← w.share_inf_kernel (((perm g).mono inf_le_left).trans c.span_eq.le)]
    simp only [← c.kernel]
    exact ((w.share_emb _ _ _).trans (w.share_inf_kernel inf_le_left _)).trans_le (w.share_le_share _ inf_le_right)
  refine ⟨c.hulls h.toHulls, perm g (span N.source ⊓ R), ?_, by grw [e, e, q, c.rank]⟩
  simpa [← c.span_eq, ← c.rank] using p

theorem maximum (h : N.Maximum w γ 𝒰 H ε) : N'.Maximum w γ 𝒰 H ε := fun U u t k X l => by
  simpa only [c.symm.share_eq l] using h U u t k _ (c.symm.le l)

end IsCopy
end Lift.Amb

namespace Heights.Space
variable {N N' V V' : Space K P} {X : K.Mod Unit}

protected theorem Valid.amb (n : N.Valid) : N.amb.Valid :=
  ⟨n.countable, n.lies, n.kernel_on, lat_le_ball _, by simpa using n.rank_eq, n.rank_pos, fun _ => le_rfl⟩

theorem ambient_mul_of_disjoint (n : N.Valid) (v : V.Valid) (d : Disjoint N.sites V.sites) : (N * V).amb = N.amb * V.amb :=
  Amb.ext rfl (lat_mul n v d) rfl rfl (funext fun _ => (add_zero _).symm) rfl rfl

theorem share_amb_eq_share_const (N : Space K P) (w θ X) : N.amb.share w θ X = N.share w (fun _ => θ) X := rfl

theorem isCopy_iff : N.amb.IsCopy N'.amb g ↔
    (perm g N.source = N'.source ∧ ∀ z, perm g (N.source ⊓ N.kernel z) = N'.source ⊓ N'.kernel z) ∧ N.rank = N'.rank :=
  ⟨fun c => ⟨⟨by simpa using c.span_eq, by simpa using c.kernel⟩, c.rank⟩, fun h => ⟨by simpa using h.1.1, by simpa using h.1.2, h.2⟩⟩

variable [Nonempty P]

omit [ValuedField K] in
theorem rank_congr (n : N.Valid) (n' : N'.Valid) (e : N.toSample₂ = N'.toSample₂) : N.rank = N'.rank :=
  congrFun (n.rank_toSample.symm.trans (e ▸ n'.rank_toSample)) (Classical.arbitrary P)

theorem exists_isCopy (n : N.Valid) (n' : N'.Valid) (e : N.toSample₂ = N'.toSample₂) : ∃ g, N.amb.IsCopy N'.amb g :=
  ((sample_eq_iff (h := n.hasLim) (h' := n'.hasLim)).1 e).imp fun _ h => isCopy_iff.2 ⟨h, rank_congr n n' e⟩

theorem exists_isCopy_pair (n : N.Valid) (v : V.Valid) (n' : N'.Valid) (v' : V'.Valid) (d : Disjoint N.sites V.sites) (d' : Disjoint N'.sites V'.sites)
    (e : N.toSample₂ = N'.toSample₂) (f : V.toSample₂ = V'.toSample₂) (x : Lies V.sitesᶜ X) :
    ∃ g, N.amb.IsCopy N'.amb g ∧ V.amb.IsCopy V'.amb g ∧ Lies V'.sitesᶜ (move g X) := by
  obtain ⟨g, c⟩ := exists_isCopy n n' e
  obtain ⟨g', c'⟩ := exists_isCopy v v' f
  simp only [isCopy_iff] at c c' ⊢
  obtain ⟨T, l, t, x⟩ := Lies.exists_countable x
  obtain ⟨h, i, o⟩ := exists_perm_disjoint n'.countable ((t.union n.countable).image g) v'.countable d'.symm
  rw [← image_comp] at o
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (T := V.sites ∩ g' ⁻¹' V'.sites) (t.union n.countable) (v.countable.mono inter_subset_left) (h * g) g'
    (((subset_compl_iff_disjoint_right.1 l).union_left d).mono_right inter_subset_left) (o.symm.mono_right (image_subset_iff.2 inter_subset_right))
  have p' {C D : K.Sub Unit} (c : On N.sites C) (d : On N'.sites D) (e : perm g C = D) : perm u C = D := by
    rw [On.congr (On.inr c) p, perm_mul, e, On.fixed d i]
  have q' {C D : K.Sub Unit} (c : On V.sites C) (d : On V'.sites D) (e : perm g' C = D) : perm u C = D := by
    subst e; rw [on_perm] at d; exact On.congr (On.inter c d) q
  have k {N : Space K P} (n : N.Valid) (z) := Class.inf _ n.source_on (n.kernel_on z)
  refine ⟨u, ⟨⟨p' n.source_on n'.source_on c.1.1, fun z => p' (k n z) (k n' z) (c.1.2 z)⟩, c.2⟩,
    ⟨⟨q' v.source_on v'.source_on c'.1.1, fun z => q' (k v z) (k v' z) (c'.1.2 z)⟩, c'.2⟩, ?_⟩
  rw [Lies.congr (Lies.inl x) p]
  exact Lies.compl (Lies.image (Lies.inl x) _) o

theorem Valid.hulls_iff (n : N.Valid) : N.toSample₂.Hulls w γ 𝒰 κ a b H ε ↔ N.amb.Hulls w γ 𝒰 κ a b H ε :=
  ⟨fun h => h N n rfl, fun h _ n' e => (exists_isCopy n n' e.symm).elim fun _ c => c.hulls h⟩

theorem Valid.maximum_iff (n : N.Valid) : N.toSample₂.Maximum w γ 𝒰 H ε ↔ N.amb.Maximum w γ 𝒰 H ε :=
  ⟨fun h => h N n rfl, fun h _ n' e => (exists_isCopy n n' e.symm).elim fun _ c => c.maximum h⟩

theorem Valid.matches_iff (n : N.Valid) (v : V.Valid) (d : Disjoint N.sites V.sites) :
    N.toSample₂.Matches V.toSample₂ γ κ a b A H ε ↔ N.amb.Matches V.amb γ κ a b A H ε := by
  refine ⟨fun h => h N V n v d rfl rfl, fun h N' V' n' v' d' e f k X J p q l u x j o => ?_⟩
  obtain ⟨g, c, c', x⟩ := exists_isCopy_pair n' v' n v d' d e f x
  have m := c.mul c' n'.amb v'.amb n.amb v.amb d' d
  have := h p q (c.le l) (c.within u) x (m.le j) (m.within o)
  rwa [c.colen_eq, m.share_eq j, ← m.rank, ← c'.source, ← move_mul_eq, len_move] at this

end Heights.Space

namespace Samp
variable {X Y : Samp K P}

theorem Hulls.mono (h : X.Hulls w γ 𝒰 κ a b H ε) (l : H' ≤ H) (e : ε ≤ ε') (u : 𝒱 ⊆ 𝒰 := by rfl) : X.Hulls w γ 𝒱 κ a b H' ε' :=
  fun N n x => (h N n x).mono l e u

theorem Maximum.mono (h : X.Maximum w γ 𝒰 H ε) (l : H' ≤ H) (e : ε ≤ ε') (u : 𝒱 ⊆ 𝒰 := by rfl) : X.Maximum w γ 𝒱 H' ε' :=
  fun N n x => (h N n x).mono l e u

theorem Matches.mono (h : X.Matches Y γ κ a b A H ε) (l : H' ≤ H) (e : ε ≤ ε') : X.Matches Y γ κ a b A H' ε' :=
  fun N V n v d x y => (h N V n v d x y).mono l e

variable [γ.IsMean]

theorem Hulls.near [w.IsMean] (h : X.Hulls w γ 𝒰 κ a b M ε) (p : Lift.Close H s a a') (q : Lift.Close H s b b') (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (o : 1 ≤ H) :
    X.Hulls w γ 𝒰 κ a' b' M (ε + 34 * max H M ^ 2 * s) := fun N n x => (h N n x).near n.amb p q a₀ b₀ o

theorem Matches.near (h : X.Matches Y γ κ a b A M ε) (u : 0 ≤ κ) (e : 0 ≤ ε) (p : Lift.Close H s a a') (q : Lift.Close H s b b') (c : Lift.Close H s A A')
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (A₀ : 0 ≤ A') (o : 1 ≤ H) : X.Matches Y γ κ a' b' A' M (ε + 40 * H ^ 3 * s) :=
  fun N V n v d x y => (h N V n v d x y).near n.amb (n.amb.mul v.amb d) u e p q c a₀ b₀ A₀ o

end Samp
end RankTwoForms
