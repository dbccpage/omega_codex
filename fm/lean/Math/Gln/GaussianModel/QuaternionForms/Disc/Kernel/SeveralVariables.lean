import Gln.GaussianModel.QuaternionForms.Disc.Kernel.OneVariable
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus02

noncomputable section
namespace QuaternionForms.PreDisc
open GaussianFoundations.Laurent Set Function Filter Topology DiscKernel SeriesSpace
open scoped ENNReal PowerSeries

variable {F E D R : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} (Δ : PreDisc S) {A B C P Q : Profile D} {s r : ℝ} {n : ℕ} {i j : Fin n}

@[simp] theorem 𝒦_zero (y : Arg n c) : Δ.𝒦 i 0 y = ⊤ := by simp [𝒦]
@[gcongr] theorem 𝒦_anti (y : Arg n c) (h : P ≤ Q) : Δ.𝒦 i Q y ≤ Δ.𝒦 i P y := Δ.ideal_mono (Δ.anti h) i y
theorem 𝒦_pt (x : Point c) : Δ.𝒦 i P (.pt x) = RIdeal.push (Series.inVar i) (Δ.perm i • Δ.ker P x) := (Δ.isKernel P).ideal_pt x

theorem 𝒦_sup {y : Arg n e} (o : y.IsSubstitutable₂ i) (k : ∀ x, y = .pt x → x.depth ≠ ∞ := by simp [Point.depth]) :
    Δ.𝒦 i (P ⊔ Q) y = Δ.𝒦 i P y ⊓ Δ.𝒦 i Q y := by rw [𝒦, K_sup]; exact (Δ.isKernel P).ideal_inf (Δ.isKernel Q) o k

theorem ker_sup {x : Point e} (h : x.depth ≠ 0) (k : x.depth ≠ ∞ := by simp [Point.depth]) : Δ.ker (P ⊔ Q) x = Δ.ker P x ⊓ Δ.ker Q x := by
  let ρ : MvPowerSeries (Fin 1) (𝒪 E) →+* (𝒪 E)⟦X⟧ := Series.rename finOneEquiv.toEmbedding
  have i (f) : ρ (Series.inVar 0 f) = f := Series.hom_ext (ρ.comp (Series.inVar 0)) (RingHom.id _) (by simp [ρ, Series.inVar]) (by simp [ρ, Series.inVar]) (by simp) f
  have q (P f) : f ∈ Δ.ker P x ↔ Series.inVar 0 f ∈ Δ.𝒦 (0 : Fin 1) P (.pt x) := by
    rw [𝒦_pt, Fin.val_zero, perm_zero, one_smul]
    exact ⟨RIdeal.mem_push _, fun m => i f ▸ (RIdeal.push_le _ (K := (Δ.ker P x).pull ρ)).2 (by simp [i]) m⟩
  ext; simp only [Submodule.mem_inf, q, Δ.𝒦_sup (y := (.pt x : Arg 1 e)) (i := 0) h (by simpa)]

theorem rk_ker {x : Point e} (h : x.depth ≠ 0) (k : x.depth ≠ ∞ ∨ P ≤ Q := by simp [Point.depth]) :
    SRk (Δ.ker P x) (Δ.ker Q x) = .ofReal (Q - P).mass := by
  rw [Profile.mass_sub, ← rk_layer Δ h le_sup_right]
  obtain k | k := k
  · rw [Δ.ker_sup h k, Gauge.inf_self]
  · rw [sup_of_le_left k]

attribute [local simp] Embedding.embFinTwo_apply_zero Embedding.embFinTwo_apply_one

theorem 𝒦_adj (h : i ≠ j) : Δ.𝒦 i P (.var j : Arg n c) = Δ.𝒦 j P.adj (.var i : Arg n c) := by
  suffices k : ∀ {i j : Fin n} (P), i ≠ j → Δ.𝒦 i P (.var j : Arg n c) ≤ Δ.𝒦 j P.adj (.var i : Arg n c) from
    (k P h).antisymm (by simpa using k P.adj h.symm)
  intro i j P h
  have : Δ.𝒦 0 P (.var 1 : Arg 2 (.id _)) ≤ Δ.𝒦 1 P.adj (.var 0 : Arg 2 (.id _)) := fun z m =>
    ((Δ.isKernel _).series_mem_iff (by simp)).1 (Δ.adj_le P (((Δ.isKernel P).series_mem_iff (by simp)).2 m))
  simpa [𝒦, rename_ideal, Δ.series_ideal c c.comp_id] using RIdeal.push_mono c.series (RIdeal.push_mono (Δ.rename (Embedding.embFinTwo h)) this)

theorem _root_.QuaternionForms.DiscKernel.binomial_id (A) (f : B.Fits C P) :
    Δ.𝒦 0 P (.pt (.id F)) ⊓ Δ.𝒦 1 A (.pt (.id F)) ≤ Δ.𝒦 0 B (.var 1 : Arg 2 (𝒪.ofConst F)) ⊔ Δ.𝒦 1 (A + C) (.pt (.id F)) := by
  refine (Δ.isKernel B).levelClosed_sup (Δ.isKernel (A + C)) (i := 0) (j := 1) (y := (.var 1 : Arg 2 (𝒪.ofConst F))) (w := .pt (.id F)) (by simp) (by simp)
    (by simp [Point.depth]) (by simp) _ fun N s => ?_
  obtain ⟨B', -, -, l, t⟩ := B.exists_seq_inside
  have t := (Profile.continuous_mass_sub.tendsto (B, B)).comp (tendsto_const_nhds.prodMk_nhds t)
  have t := ENNReal.Tendsto.const_mul (a := .ofReal s * N) (ENNReal.tendsto_ofReal t) (.inr (by finiteness))
  refine bot_unique ((ge_of_tendsto' t fun m => ?_).trans (by simp))
  have k := (Δ.isKernel (B' m)).len_ideal_le (i := 0) (y := (.var 1 : Arg 2 (𝒪.ofConst F))) (Δ.isKernel B) (by simp) N s
  have r := Δ.rk_ker (P := B' m) (Q := B) (x := .id F) (by simp [Point.depth])
  rw [ker_id, ker_id] at r
  rw [r, pow_one] at k
  refine (SLen.mono_left (Δ.binomial_le A (f.inside_left (l m)))).trans ((SLen.sup_le_add ..).trans ((add_le_add ?_ ?_).trans ((add_zero _).trans_le k)))
  · exact SLen.anti_right (sup_le_sup (sup_le_sup_right le_sup_left _) (iSup_mono fun _ => iSup_const_le))
  · exact (SLen.eq_zero (le_sup_of_le_left (le_sup_of_le_left le_sup_right))).le

omit [VComplete F] in
theorem _root_.QuaternionForms.DiscKernel.ne_var (h : i ≠ j) {y : Arg n c} (o : y ≠ .var i) (o' : y ≠ .var j) : ∀ l, y ≠ .var (Embedding.embFinTwo h l) :=
  Fin.forall_fin_two.2 ⟨o, o'⟩

theorem _root_.QuaternionForms.DiscKernel.spread_𝒦 (h : i ≠ j) {y : Arg n c} (o : y ≠ .var i) (o' : y ≠ .var j) (P l) :
    (Δ.𝒦 l P (.pt (.id F))).push (Δ.spread (Embedding.embFinTwo h) y) = Δ.𝒦 (Embedding.embFinTwo h l) P y ∧
      (Δ.𝒦 0 P (.var 1 : Arg 2 (𝒪.ofConst F))).push (Δ.spread (Embedding.embFinTwo h) y) = Δ.𝒦 i P (.var j : Arg n c) :=
  ⟨Δ.spread_ideal (y := .pt _) _ (ne_var h o o') rfl, Δ.spread_ideal (y := .var 1) _ (ne_var h o o') trivial⟩

theorem binomial (f : B.Fits C P) (h : i ≠ j) {y : Arg n c} (o : y ≠ .var i) (o' : y ≠ .var j) :
    Δ.𝒦 i P y ≤ Δ.𝒦 i B (.var j : Arg n c) ⊔ Δ.𝒦 j C y := by
  simpa [spread_𝒦 Δ h o o' _ 0, spread_𝒦 Δ h o o' _ 1] using RIdeal.push_mono (Δ.spread (Embedding.embFinTwo h) y) (binomial_id Δ 0 f)

theorem binomial_inf (f : B.Fits C P) (h : i ≠ j) {y : Arg n e} (o : y.IsSubstitutable₂ i) (o' : y.IsSubstitutable₂ j) :
    Δ.𝒦 i P y ⊓ Δ.𝒦 j A y ≤ Δ.𝒦 i B (.var j : Arg n e) ⊔ Δ.𝒦 j (A + C) y := by
  have ne {i} (o : y.IsSubstitutable₂ i) : y ≠ .var i := by rintro rfl; simp at o
  have d := ne_var h (ne o) (ne o')
  obtain ⟨p, hp, lp⟩ := (Δ.isKernel P).exists_img
  obtain ⟨a, ha, la⟩ := (Δ.isKernel A).exists_img
  have := RIdeal.push_mono (Δ.spread (Embedding.embFinTwo h) y) (binomial_id Δ A f)
  simp only [RIdeal.push_sup, spread_𝒦 Δ h (ne o) (ne o') _ 1] at this
  unfold 𝒦 at *
  rw [(Δ.isKernel P).ideal_inf_ideal (Δ.isKernel A) hp ha (lies_pair lp la) (by simp) (by simp [Point.depth]) (by simp [Point.depth]) (by simp)] at this
  rw [(Δ.isKernel P).ideal_inf_ideal (Δ.isKernel A) hp ha (lies_pair lp la) h o o' (ne o)]
  simpa [Δ.spread_subst (y := .pt _) _ d rfl (Δ.apart_others_of_lies lp), Δ.spread_subst (y := .pt _) _ d rfl (Δ.apart_others_of_lies la)] using this

theorem binomial_mid (f : B.Fits C P) (h : i ≠ j) {y : Arg n c} (o : y ≠ .var i) (o' : y ≠ .var j) :
    Δ.𝒦 i P (.var j : Arg n c) ≤ Δ.𝒦 i B y ⊔ Δ.𝒦 j C.adj y := by
  obtain ⟨d, l, r⟩ : ∃ (d : Fin 2 ↪ Fin 3) (l : _), ∀ j, l ≠ d j := ⟨Fin.castSuccEmb, 2, by decide⟩
  have k := Δ.binomial (y := (.var (d 1) : Arg 3 (𝒪.ofConst F))) f (r 0).symm (by simp) (by simpa using (r 1).symm)
  rw [Δ.𝒦_adj (r 1)] at k
  have : Δ.𝒦 0 P (.var 1 : Arg 2 (𝒪.ofConst F)) ≤ Δ.𝒦 0 B (.pt (.id F)) ⊔ Δ.𝒦 1 C.adj (.pt (.id F)) := fun z m => by
    have m := (Δ.spread_ideal d (x := (.var l : Arg 3 (𝒪.ofConst F))) (y := .var 1) (by simpa using r) trivial).le (RIdeal.mem_push _ m)
    have := (Δ.isKernel B).spread_mem_sup_iff (e := 𝒪.ofConst F) (Δ.isKernel C.adj) d r zero_ne_one (y := .pt (.id F)) (w := .pt (.id F)) (z := z) rfl rfl
      (by simp) (by simp) (by simp)
    simp only [Arg.spread] at this m
    exact this.1 (k m)
  simpa [spread_𝒦 Δ h o o' _ 0, spread_𝒦 Δ h o o' _ 1] using RIdeal.push_mono (Δ.spread (Embedding.embFinTwo h) y) this

theorem level_adj : SLen ⊤ (Δ.K P.adj ⊔ Δ.orderOver (𝒪.ofConst F) s ⊔ deep r) = SLen ⊤ (Δ.K P ⊔ Δ.orderOver (𝒪.ofConst F) r ⊔ deep s) := by
  have k (i j : Fin 2) (d : i ≠ j) (P r s) : SLen ⊤ (Δ.K P ⊔ Δ.orderOver (𝒪.ofConst F) r ⊔ deep s) =
      SRk ⊤ (Δ.𝒦 i P (.var j : Arg 2 (.id _)) ⊔ Δ.orderIn (.id _) i r ⊔ Δ.orderIn (.id _) j s) := by
    rw [← Δ.rk_subst (Δ.isKernel P).colattice le_sup_left d, RIdeal.push_sup, ← (Δ.isKernel P).ideal_eq_push, ← (Δ.isKernel_orderOver r).ideal_eq_push,
      Δ.ideal_orderOver (by simpa using d.symm)]
    simp [𝒦]
  rw [k 1 0 (by simp) P.adj, k 0 1 (by simp) P, Δ.𝒦_adj (P := P) (by simp), sup_right_comm]

end QuaternionForms.PreDisc
