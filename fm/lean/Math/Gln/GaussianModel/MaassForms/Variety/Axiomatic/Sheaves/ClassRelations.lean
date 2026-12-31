import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.SubspaceClass
import Gln.GaussianModel.Foundations.Slopes.Morphism

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
noncomputable section

section Term
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {W Y Z P Q D M : Ω.Sub Unit} {f : Ω.Map Unit Unit} {S : Set Site} {Λ : ℝ}

theorem image_inf (i : Indep f.graph M) (w : Indep W M) : f.image W ⊓ M ≤ f.image (W ⊓ M) := by
  have e := map_inf_pow (f := .snd) (show Indep (W.comap .fst ⊓ f.graph) M by indep)
  rw [Cut.pow_unit] at e
  exact e.ge.trans (Lin.Sub.map_mono _ fun x ⟨⟨a, b⟩, c⟩ => ⟨⟨a, by simpa using mem_pow.1 c (.inl ())⟩, b⟩)

theorem image_le_self (i : Indep f.graph M) : f.image M ≤ M := by
  have e := map_inf_pow (f := .fst) i
  rw [Cut.pow_unit] at e
  refine Lin.Map.image_le_iff.2 fun x m => ?_
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := e.ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := mem_pow.1 p (.inr ())
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def]

theorem unnormalizedHull_image_le (m : k.HasMap f) (l : 0 ≤ Λ) (W Y : Ω.Sub Unit) (M : Sys Ω) :
    (sys (f.image W) (f.image Y) * M).raw k Λ ≤ (sys W Y * M).raw k Λ := by
  obtain ⟨S, P, B, ⟨g, w, y⟩, p, b, rfl⟩ := Cut.exists_apart M fun S => On S f.graph ∧ On S W ∧ On S Y
  rw [sys_mul w y p b, sys_mul (Class.HasMap.image g w) (Class.HasMap.image g y) p b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
  refine le_rawHull fun K c => (rawHull_le l (m.image c)).trans ?_
  grw [← f.excess_image_le₄ (W ⊓ P) K, ← f.excess_image_le₄ K (Y ⊔ B), f.image_sup, image_inf (On.indep_compl g p) (On.indep_compl w p)]
  gcongr; exact image_le_self (On.indep_compl g b)

theorem tiltHt_image_le (h : Height k F) (m : k.HasMap f) (y : F Y) (l : 0 ≤ Λ) : tiltHt Λ (h.emb (f.image Y)) ≤ tiltHt Λ (h.emb Y) := by
  have n : Neutral (h.emb.onMap f).graph := h.emb.graph_onMap (h.le m) ▸ h.neutral m
  rw [h.emb.map_image (h.le m) y]
  refine le_tiltHt fun B b => (tiltHt_le l (Class.HasMap.image n.1 b) _).trans ?_
  grw [Lin.Map.dist_image_le, Lin.Map.image, ht_relImage_le n.1 b, n.2, add_zero]

theorem exists_diagonal [Complete Ω] (r : k.Rich) (W Y Z : Ω.Sub Unit) : ∃ (S : Set Site) (Q : Fin 3 → Ω.Sub Unit), (On S W ∧ On S Y ∧ On S Z) ∧
    (∀ j, k (Q j) ∧ On Sᶜ (Q j) ∧ rk (Q j) = 1 / 2) ∧ IsCompl (Q 0) (Q 1) ∧ IsCompl (Q 0) (Q 2) ∧ IsCompl (Q 1) (Q 2) := by
  obtain ⟨S, s, o⟩ := Site.exists_large ((eventually_on W).and <| (eventually_on Y).and (eventually_on Z))
  obtain ⟨P, p, -, -, e⟩ := r.exists_between (t := 1 / 2) (N := (⊤ : Ω.Sub Unit)) k.bot k.top bot_le (by simp) (by norm_num)
  have half {Q} (c : IsCompl P Q) : rk Q = 1 / 2 := by
    have := rk_sup_add_inf P Q
    simp [c.sup_eq_top, c.inf_eq_bot] at this; linarith
  obtain ⟨Q, q, c⟩ := r.exists_isCompl (le_baseConstantPart p)
  obtain ⟨D, d, h⟩ := r.exists_common_compl (Y := ![P, Q]) (Fin.forall_fin_two.2 ⟨le_baseConstantPart p, le_baseConstantPart q⟩) (by simp [e, half c])
  obtain ⟨g, -, off⟩ := exists_perm_off_family s (X := fun _ : Unit => (⊤ : Ω.Sub Unit)) (fun _ => Class.top _) (κ := fun _ => Unit) ![P, Q, D]
  have move {A B : Ω.Sub Unit} (c : IsCompl A B) : IsCompl (perm g A) (perm g B) :=
    .of_eq (by simpa using congr(perm g $c.inf_eq_bot)) (by simpa using congr(perm g $c.sup_eq_top))
  refine ⟨S, fun j => perm g (![P, Q, D] j), o, fun j => ⟨k.perm_mem g ?_, off j, ?_⟩, move c, move (h 0), move (h 1)⟩ <;>
    fin_cases j <;> simp [p, q, d, e, half c, half (h 0)]

theorem difference (w : On S W) (y : On S Y) (z : On S Z) (p : On Sᶜ P) (q : On Sᶜ Q) (d : On Sᶜ D) (l : Y ≤ W) (l' : Z ≤ W) (a : IsCompl P Q)
    (b : IsCompl P D) (c : IsCompl Q D) (e : rk P = 1 / 2 ∧ rk Q = 1 / 2 ∧ rk D = 1 / 2) :
    Y ⊓ P ⊔ Z ⊓ Q ⊔ W ⊓ D = W ⊓ (Y ⊔ Z ⊔ D) ∧ W ⊓ D ⊓ (Y ⊓ Z) = W ⊓ D ⊓ (Y ⊓ P ⊔ Z ⊓ Q) := by
  have split {Y P Q : Ω.Sub Unit} (y : On S Y) (p : On Sᶜ P) (q : On Sᶜ Q) (c : IsCompl P Q) : Y ≤ Y ⊓ P ⊔ Y ⊓ Q := by
    rw [← (On.indep_compl y p).inf_sup (On.indep_compl y q), c.sup_eq_top, inf_top_eq]
  have s : Y ⊓ P ⊔ Z ⊓ Q ⊔ W ⊓ D = W ⊓ (Y ⊔ Z ⊔ D) := by
    rw [inf_comm W (_ ⊔ _), sup_inf_assoc_of_le _ (sup_le l l'), inf_comm D]
    exact le_antisymm (by gcongr <;> simp) (sup_le (sup_le ((split y p d b).trans (by gcongr; simp)) ((split z q d c).trans (by gcongr ?_ ⊔ ?_ ⊓ _; simp))) le_sup_right)
  refine ⟨s, eq_of_le_of_rk_le (inf_le_inf_left _ ((split (Class.inf _ y z) p q a).trans (by gcongr <;> simp))) ?_⟩
  have r := rk_sup_add_inf (Y ⊓ P ⊔ Z ⊓ Q) (W ⊓ D)
  have r₁ := rk_sup_add_inf (Y ⊓ P) (Z ⊓ Q)
  have r₂ := Cut.excess_sup_of_indep₃ (On.indep_compl w d) (On.indep_compl (Class.sup _ y z) d)
  rw [s, inf_comm _ (W ⊓ D), (On.indep_compl w d).rk_inf, e.2.2] at r
  rw [(a.disjoint.mono inf_le_right inf_le_right).eq_bot, (On.indep_compl y p).rk_inf, (On.indep_compl z q).rk_inf, e.1, e.2.1, rk_bot] at r₁
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (sup_le l l'), e.2.2] at r₂
  rw [show W ⊓ D ⊓ (Y ⊓ Z) = Y ⊓ Z ⊓ D by order, (On.indep_compl (Class.inf _ y z) d).rk_inf, e.2.2]
  linarith [rk_sup_add_inf Y Z]

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {W W' Y Y' Z N A : ∀ n, (Ω n).Sub Unit} {u u' : I → ℝ} {y z : ℝ} {ξ ξ' η : 𝓕.Cl} {S : I → Set Site}

namespace HasClass

theorem exact (h : HasClass 𝓕 u W Y ξ) (l : Y ≤ W) {f : ∀ n, (Ω n).Map Unit Unit} (m : ∀ n, (𝓕.const n).HasMap (f n)) :
    ∃ α β, HasClass 𝓕 u (fun n => W n ⊓ (f n).ker) (fun n => Y n ⊓ (f n).ker) α ∧
      HasClass 𝓕 u (fun n => (f n).image (W n)) (fun n => (f n).image (Y n)) β ∧ α + β ≤ ξ := by
  have k (n) := (m n).preimage (𝓕.const n).bot
  obtain ⟨α, β, a, b, le⟩ := h.pieces (K := fun n => W n ⊓ (f n).ker) (fun n => (𝓕.const n).inf (h.const n) (k n)) fun _ => inf_le_left
  obtain ⟨Z, b, sub, e, r⟩ : ∃ Z, HasClass 𝓕 u W Z β ∧ Z ≤ W ∧ (∀ n, (f n).image (Y n) = (f n).image (Z n)) ∧
      ∀ n, exc (W n) (Z n) = exc ((f n).image (W n)) ((f n).image (Z n)) := by
    have sub (n) : Y n ⊔ W n ⊓ (f n).ker ≤ W n := sup_le (l n) inf_le_left
    refine ⟨_, b, sub, fun n => ?_, fun n => ?_⟩
    · simp [Lin.Map.image_sup, Lin.Map.image_inf_preimage]
    have := (f n).rk_exact (Y n ⊔ W n ⊓ (f n).ker)
    rw [le_antisymm (inf_le_inf_right _ (sub n)) (le_inf le_sup_right inf_le_right)] at this
    rw [Pi.sup_apply, excess_of_ge₂ (sub n), excess_of_ge₂ ((f n).image_mono (sub n))]; linarith [(f n).rk_exact (W n)]
  simp only [e]
  have ⟨s, c⟩ := isSubspace h.pos (fun n => (m n).image (h.const n)) (fun n => Class.HasMap.image ((𝓕.term n).le (m n)) (b.field n))
    (b.tendsto.congr fun n => by rw [r])
  obtain ⟨γ, g⟩ := s.hasClass fun i => ⟨_, fun Λ => (le_of_tendsto_of_tendsto' (s.tendsto_tiltHt i Λ.cast_nonneg) (b.tendsto_tiltHt i Λ.cast_nonneg) fun n => by
    have := h.pos n; have := 𝓕.unit_pos n
    rw [inf_of_le_right (sub n), inf_of_le_right ((f n).image_mono (sub n))]
    grw [tiltHt_image_le _ (m n) (b.field n) (by positivity)]).trans (b.tilt_le i Λ)⟩
  refine ⟨α, γ, a.congr (fun n => (𝓕.field n).inf (h.field n) ((𝓕.term n).le (k n))) (funext fun n => by simp only [Pi.inf_apply]; order), g,
    (add_le_add le_rfl ?_).trans le⟩
  rw [← g.eq, ← b.eq, c]
  obtain z | p := b.nonneg.eq_or_lt'
  · simp [z]
  refine smul_le_smul_of_nonneg_left (Covers.cls_le (covers_of_zero <| .of_forall fun n M _ Λ l => ?_) (b.rational p) (g.rational (c ▸ p))) p.le
  simp only [system, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, r, zero_mul, add_zero]
  exact div_le_div_of_nonneg_right (unnormalizedHull_image_le (m n) l ..) (mul_nonneg (exc_nonneg ..) M.rank_nonneg)

theorem mul_const (h : HasClass 𝓕 u W Y ξ) (s : IsSubspace 𝓕 u' W' ⊥) (o : Lies S W Y) (o' : ∀ n, On (S n)ᶜ (W' n)) :
    HasClass 𝓕 (u * u') (W ⊓ W') (Y ⊓ W') (corank 𝓕 u' W' ⊥ • ξ) := by
  simpa using (h.mul (s.hasClass_zero fun _ => Class.bot _) o fun n => ⟨o' n, Class.bot _⟩).congr (Y' := Y ⊓ W')
    (fun n => (𝓕.field n).inf (h.field n) ((𝓕.term n).le (s.const n))) (by rw [sup_bot_eq]; order)

theorem submodular (h : HasClass 𝓕 u W Y ξ) (h' : HasClass 𝓕 u W Z η) (l : Y ≤ W) (l' : Z ≤ W) :
    ∃ α β, HasClass 𝓕 u W (Y ⊓ Z) α ∧ HasClass 𝓕 u W (Y ⊔ Z) β ∧ α + β ≤ ξ + η := by
  choose S Q o q c using fun n => exists_diagonal (𝓕.term n).rich (W n) (Y n) (Z n)
  have s (j) := isSubspace (𝓕 := 𝓕) (u := fun _ => 1 / 2) (Y := ⊥) (w := 1) (by simp) (fun n => (q n j).1) (fun _ => Class.bot _) (by simp [(q _ j).2.2])
  have t := isSubspace (𝓕 := 𝓕) (u := fun _ => 1 / 2) (W := ⊤) (w := 1) (by simp) (fun _ => Class.top _) (fun n => (𝓕.term n).le (q n 2).1)
    (by norm_num [exc, (q _ 2).2.2])
  have d (n) := difference (o n).1 (o n).2.1 (o n).2.2 (q n 0).2.1 (q n 1).2.1 (q n 2).2.1 (l n) (l' n) (c n).1 (c n).2.1 (c n).2.2
    ⟨(q n 0).2.2, (q n 1).2.2, (q n 2).2.2⟩
  have sum := (h.mul_const (s 0).1 (fun n => ⟨(o n).1, (o n).2.1⟩) fun n => (q n 0).2.1).directSum
    (h'.mul_const (s 1).1 (fun n => ⟨(o n).1, (o n).2.2⟩) fun n => (q n 1).2.1) (inf_le_inf_right _ l) (inf_le_inf_right _ l')
    fun n => (c n).1.disjoint.mono inf_le_right inf_le_right
  rw [(s 0).2, (s 1).2, one_smul, one_smul, show W ⊓ (Q · 0) ⊔ W ⊓ (Q · 1) = W from funext fun n =>
    ((On.indep_compl (o n).1 (q n 0).2.1).inf_sup (On.indep_compl (o n).1 (q n 1).2.1)).symm.trans (by simp [(c n).1.sup_eq_top])] at sum
  obtain ⟨α, β, a, b, le⟩ := sum.pieces (K := W ⊓ (Q · 2)) (fun n => (𝓕.const n).inf (h.const n) (q n 2).1) inf_le_left
  have f (n) := Class.sup _ (h.field n) (h'.field n)
  have i := h.inf h'.toIsSubspace
  refine ⟨α, β, i.of_mul (S := S) ((s 2).1.hasClass_zero fun _ => Class.bot _) (s 2).2 (fun n => ⟨(o n).1, Class.inf _ (o n).2.1 (o n).2.2⟩)
    (fun n => ⟨(q n 2).2.1, Class.bot _⟩) ?_, (h.of_le (Y' := Y ⊔ Z) h.const f fun n => excess_mono₃ le_rfl le_sup_left).of_mul (S := S)
    (t.1.hasClass_zero fun n => (q n 2).1) t.2 (fun n => ⟨(o n).1, Class.sup _ (o n).2.1 (o n).2.2⟩) (fun n => ⟨Class.top _, (q n 2).2.1⟩) ?_, le⟩
  · rw [sup_bot_eq]; exact a.congr i.field (funext fun n => (d n).2)
  · rw [inf_top_eq]; exact b.congr (fun n => Class.sup _ (f n) (t.1.field n)) (funext fun n => by simp [(d n).1])

theorem chain {Y : ℕ → ∀ n, (Ω n).Sub Unit} {ξ : ℕ → 𝓕.Cl} {m : ℕ} (h : HasClass 𝓕 u W Z η) (y : ∀ j, HasClass 𝓕 u W (Y j) (ξ j)) (mono : Monotone Y)
    (l : ∀ j, Y j ≤ W) (lo : Y 0 ≤ Z) (hi : Z ≤ Y m) :
    ∃ π : ℕ → 𝓕.Cl, (∀ j, HasClass 𝓕 u W (Z ⊓ Y (j + 1) ⊔ Y j) (π j)) ∧ ξ 0 - η ≤ ∑ j ∈ .range m, (ξ j - π j) := by
  choose α _ a _ using fun j => h.submodular (y j) (hi.trans (l m)) (l j)
  choose β π b p le using fun j => (a (j + 1)).submodular (y j) (inf_le_of_right_le (l _)) (l j)
  refine ⟨π, p, ?_⟩
  rw [(y 0).unique (inf_of_le_right lo ▸ a 0), h.unique (inf_of_le_left hi ▸ a m), ← Finset.sum_range_sub']
  refine Finset.sum_le_sum fun j _ => ?_
  have b := b j
  rw [inf_assoc, inf_of_le_right (mono j.le_succ)] at b
  rw [(a j).unique b, sub_le_sub_iff, add_comm (ξ j)]; exact le j

theorem twist (h : HasClass 𝓕 u W Y ξ) (h' : HasClass 𝓕 u W Y' ξ') (s : IsSubspace 𝓕 u' N A) (e : corank 𝓕 u' N A = 1) (x : 𝓕.Rational (system N A))
    (o : Lies S W Y) (o' : Lies S W Y') (off : Lies Sᶜ N A) : ∃ α α', HasClass 𝓕 (u * u') (W ⊓ N) (Y ⊔ A) α ∧ HasClass 𝓕 (u * u') (W ⊓ N) (Y' ⊔ A) α' ∧
      corank 𝓕 (u * u') (W ⊓ N) (Y' ⊔ A) - corank 𝓕 (u * u') (W ⊓ N) (Y ⊔ A) = corank 𝓕 u W Y' - corank 𝓕 u W Y ∧
      α' - α = ξ' - ξ + (corank 𝓕 u W Y' - corank 𝓕 u W Y) • 𝓕.cls (system N A) := by
  have a : HasClass 𝓕 u' N A _ := ⟨s, fun _ => x, rfl⟩
  exact ⟨_, _, h.mul a o off, h'.mul a o' off, by simp [(h.toIsSubspace.mul s o off).2, (h'.toIsSubspace.mul s o' off).2, e], by rw [e]; module⟩

theorem semistable {G : ℚ → ∀ n, Sys (Ω n)} {t : ℚ} (h : HasClass 𝓕 (fun n => exc (N n) (A n)) N Y ξ) (l : A ≤ Y) (g : Ray 𝓕 G) (t0 : 0 < t)
    (e : G t = system N A) : 𝓕.cls (G t) - ξ ≤ (1 - corank 𝓕 (fun n => exc (N n) (A n)) N Y) • 𝓕.cls (G t) := by
  rw [sub_smul, one_smul, sub_le_sub_iff_left, ← h.eq]
  obtain z | p := h.nonneg.eq_or_lt'
  · simp [z]
  have x := e ▸ (g.even t0).over
  obtain ⟨c, c0, lt⟩ := exists_between p
  obtain ⟨X, -, le, -⟩ := (g.scale t0).divide (U := fun _ => ∅) (W := ⊤) (D := Y) ⟨x, .of_forall fun n => by simp [on_univ, Class.top, l n],
    ⟨c⁻¹, (h.tendsto.eventually_const_le lt).mono fun n b => by simpa [le_inv_mul_iff₀ c0] using (le_div_iff₀ (h.pos n)).1 b⟩,
    by simpa using h.rational p⟩ (by simpa [e] using Incl.refl x)
  exact smul_le_smul_of_nonneg_left (by simpa using le_of_add_le_of_nonneg_right le (Nef.cls X).nonneg) p.le

theorem tensor (h : HasClass 𝓕 u W Y ξ) (h' : HasClass 𝓕 u' W' Z η) (l : Y ≤ W) (l' : Z ≤ W') (o : Lies S W Y) (o' : Lies Sᶜ W' Z)
    (r : Tendsto (fun n => rk (Y n) / u n) 𝓕.𝒰 (𝓝 y)) (r' : Tendsto (fun n => rk (Z n) / u' n) 𝓕.𝒰 (𝓝 z)) :
    ∃ α, HasClass 𝓕 (u * u') (W ⊓ W') (Y ⊓ Z) α ∧ α ≤ y • η + z • ξ := by
  have s := isSubspace (Y := ⊥) h.pos h.const (fun _ => Class.bot _) ((h.tendsto.add r).congr fun n => by simp [excess_of_ge₂ (l n), sub_div])
  have s' := isSubspace (Y := ⊥) h'.pos h'.const (fun _ => Class.bot _) ((h'.tendsto.add r').congr fun n => by simp [excess_of_ge₂ (l' n), sub_div])
  have b := h'.mul_const s.1 o' fun n => by simpa using (o n).1
  rw [mul_comm, inf_comm] at b
  obtain ⟨α, β, a, b, le⟩ := (h.mul_const s'.1 o fun n => (o' n).1).submodular b (by order) (by order)
  have m := h.mul h' o o'
  refine ⟨α, by rwa [show Y ⊓ W' ⊓ (Z ⊓ W) = Y ⊓ Z by order] at a, le_of_add_le_add_right (le.trans_eq ?_)⟩
  rw [s.2, s'.2, b.unique (m.congr b.field ?_)]
  · module
  rw [inf_of_le_right (by order)]
  exact funext fun n => ((kernel_inf_sup (o n).1 (o n).2 (o' n).1 (o' n).2).trans (by simp [l n, l' n, inf_comm])).symm

end HasClass
end
end Maass.Varieties.Printed.Sheaves
