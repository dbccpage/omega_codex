import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.LimitModel
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.SymmetricSum

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology GaussianFoundations GaussianFoundations.Galois Maass Filter Equiv
open GaussianFoundations.Laurent (Op)
open RankTwoForms (ValuedField)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap stable stable_iff)
open RamanujanBound (moveOp)
open scoped Classical

variable {k K : Lin} {I κ : Type} {S T U : Set Site} {x y z : ℝ} {n : ℕ} [NeZero n]

structure Hidden (U : Set Site) where
  equiv : Site ⊕ Site × U ≃ Site

namespace Hidden

theorem nonempty (c : U.Countable) : Nonempty (Hidden U) := by
  refine (Cardinal.eq.1 ?_).map mk
  have l := Cardinal.aleph0_le_mk Site
  simpa using Cardinal.add_eq_left l (Cardinal.mul_le_of_le l le_rfl (c.le_aleph0.trans l))

variable (H : Hidden U) (g π : Perm Site)

def ord : Site ↪ Site := .trans .inl H.equiv.toEmbedding
def base (s : Site) : Site := (H.equiv.symm s).elim id Prod.fst
def both : Perm Site := H.equiv.permCongr (g.sumCongr (π.prodCongr (.refl _)))

def place (σ : U → Site) : Site ↪ Site := ⟨fun s => if m : s ∈ U then H.equiv (.inr (σ ⟨s, m⟩, ⟨s, m⟩)) else H.equiv (.inl s),
  Function.LeftInverse.injective (g := fun s => (H.equiv.symm s).elim id (·.2)) fun s => by dsimp only; split_ifs <;> simp⟩

theorem place_apply (σ) {s} (m : s ∈ U) : H.place σ s = H.equiv (.inr (σ ⟨s, m⟩, ⟨s, m⟩)) := dite_eq_left m
@[simp] theorem both_ord (s) : H.both g π (H.ord s) = H.ord (g s) := by simp [both, ord]
@[simp] theorem both_inr (p) : H.both g π (H.equiv (.inr p)) = H.equiv (.inr (π p.1, p.2)) := by simp [both]; rfl
@[simp] theorem base_ord (s) : H.base (H.ord s) = s := by simp [base, ord]
@[simp] theorem base_inr (p) : H.base (H.equiv (.inr p)) = p.1 := by simp [base]
theorem cases {p : Site → Prop} (a : ∀ s, p (H.ord s)) (b : ∀ s, p (H.equiv (.inr s))) : ∀ s, p s := H.equiv.surjective.forall.2 (Sum.forall.2 ⟨a, b⟩)
theorem both_mul (g' π') : H.both g π * H.both g' π' = H.both (g * g') (π * π') := Equiv.ext (H.cases (by simp) (by simp))

theorem both_moveOp [Sited K] (a : Op K) : H.both g π • moveOp H.ord a = moveOp H.ord (g • a) := by
  obtain ⟨S, c, o⟩ := exists_on a.graph
  obtain ⟨h, e⟩ := Site.exists_extend c H.ord.injective.injOn
  rw [moveOp_eq o e, moveOp_eq (b := g • a) (S := g '' S) (g := H.both g π * h * g⁻¹) (by simpa using On.image o g) (by simp +contextual [e])]
  simp [mul_smul]

theorem exists_swap [Tensor K] [Complete K] [Laurent.Products K] (c : S.Countable) (f : ∀ s ∈ S, g s = s) {A : Set (Op K)} (a : A.Countable) :
    ∃ θ : Op K, (IsUnit θ ∧ On Sᶜ θ.graph) ∧ ∀ x ∈ A, moveOp H.ord θ * x = H.both g 1 • x * moveOp H.ord θ := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 a
  obtain ⟨V, v, l, o⟩ := Site.exists_large ((Site.eventually_subset (c.image H.ord)).and (eventually_countable_forall.2 fun n =>
    (eventually_on (x n).graph).and (eventually_on (H.both g 1 • x n).graph)))
  obtain ⟨θ, u, off, e⟩ := Laurent.OpField.swaps (H.both g 1) (V \ H.ord '' Sᶜ) x (v.mono Set.sdiff_subset) (H.cases (by simp +contextual [f]) (by simp))
  obtain ⟨T, off, t, p⟩ := On.exists_countable (Op.lies_iff.1 off)
  obtain ⟨h, d⟩ := Site.exists_disjoint t (v.preimage H.ord.injective)
  have new {s} (m : s ∈ T) : H.ord (h s) ∉ V := Set.disjoint_right.1 d ⟨s, m, rfl⟩
  obtain ⟨γ, q⟩ := Site.exists_extend (v.union t) (f := fun s => if s ∈ V then s else H.ord (h s)) fun a p b q => by
    have := @new a; have := @new b; have := H.ord.injective.eq_iff (a := h a) (b := h b); have := h.injective.eq_iff (a := a) (b := b); grind
  have r : On (H.ord '' Sᶜ) (γ • θ).graph := On.mono (S := γ '' T) (by simpa using On.image p γ) <| Set.image_subset_iff.2 fun s (m : s ∈ T) => by
    rw [Set.mem_preimage, q s (.inr m)]; split_ifs with z
    exacts [by_contra fun n => off m ⟨z, n⟩, ⟨_, fun n => new m (l ⟨_, n, rfl⟩), rfl⟩]
  obtain ⟨θ', eq⟩ := exists_moveOp (On.mono r (Set.image_subset_range ..))
  have fix {x : Op K} (o : On V x.graph) : γ • x = x := Op.graph_inj.1 (by simpa [-Op.graph_inj] using On.fixed o fun s m => by simp [q s (.inl m), m])
  obtain ⟨W, w, l, o'⟩ := Site.exists_large ((Site.eventually_subset c).and (eventually_on θ'.graph))
  obtain ⟨h, z⟩ := Site.exists_extend w H.ord.injective.injOn
  have back : θ' = h⁻¹ • γ • θ := by rw [← eq, moveOp_eq o' z, inv_smul_smul]
  refine ⟨θ', back ▸ ⟨(u.map (MulSemiringAction.toRingHom _ _ γ)).map (MulSemiringAction.toRingHom _ _ h⁻¹), ?_⟩, fun _ m => ?_⟩
  · rw [Op.graph_smul]; refine On.mono (On.image r h⁻¹) ?_
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩ n
    exact m (H.ord.injective ((z _ (l n)).symm.trans (h.apply_symm_apply _)) ▸ n)
  obtain ⟨n, rfl⟩ := sub m
  simpa only [eq, smul_mul', fix (o n).1, fix (o n).2] using congr(γ • $(e n))

variable [Tensor K] [ValuedField K] {R : Factors n K κ} (H : Hidden (⋃ c, (R.get c).sites)) {l : Filter I} {w : κ → ℝ} {P : I → Family K (Site × κ)}

theorem place_mem (σ) {s c} (m : s ∈ (R.get c).sites) : H.place σ s = H.equiv (.inr (σ ⟨s, Set.mem_iUnion_of_mem c m⟩, ⟨s, Set.mem_iUnion_of_mem c m⟩)) :=
  H.place_apply ..

abbrev factors : Factors n K (Site × κ) := ⟨fun p => (R.get p.2).map (.move K (H.place fun _ => p.1)), fun p q z => Set.disjoint_left.2 <| by
  rintro _ ⟨s, a, rfl⟩ ⟨t, b, e⟩
  obtain ⟨k, rfl⟩ : q.1 = p.1 ∧ t = s := by simpa [H.place_mem _ a, H.place_mem _ b] using e
  exact Set.disjoint_left.1 (R.disjoint fun d => z (Prod.ext k.symm d)) a b, R.rat⟩

theorem off (c) : (H.factors.get c).sites ⊆ (Set.range H.ord)ᶜ := fun _ ⟨_, m, e⟩ => by simp [← e, H.place_mem _ m, ord]

def act (P : I → Family K (Site × κ)) : I → Family K (Site × κ) := fun i d => perm (H.both g π) (P i (d ∘ Prod.map (Prod.map π id) id))

theorem act_act (g' π') : H.act g π (H.act g' π' P) = H.act (g * g') (π * π') P := by ext : 2; simp only [act, ← perm_mul, both_mul]; rfl

theorem test_act (h : H.factors.Test l (w ·.2) T P x) : H.factors.Test l (w ·.2) (H.both g π '' T) (H.act g π P) x := by
  convert! h.move (R' := H.factors) (w' := (w ·.2)) (H.both g π).toEmbedding (π.prodCongr (.refl κ)).injective (fun _ => rfl)
    (fun c => ((R.get c.2).move_move fun s m => by simp [H.place_mem _ m]).symm) fun c z => (z (Equiv.surjective _ c)).elim using 2
  exact funext fun d => (TestsBoundedBy.move_eq (on_univ _) fun _ _ => rfl).symm

theorem act_congr (h : H.factors.Test l (w ·.2) T P x) (r : R.Regular l w) (sub : T ⊆ H.base ⁻¹' S) :
    ∃ A : Finset Site, ↑A ⊆ S ∧ ∀ g g' π π' : Perm Site, (∀ s ∈ S, g s = g' s) → (∀ s ∈ A, π s = π' s) → H.act g π P = H.act g' π' P := by
  obtain ⟨u, _, -, -, le, off, o⟩ := h
  refine ⟨Finset.univ.image (u · |>.1), ?_, fun g g' π π' a b => funext₂ fun i d => ?_⟩
  · simpa [Set.range_subset_iff] using fun i => (r.nonempty (u i).2).elim fun s m => by simpa [H.place_mem _ m] using sub (le i ⟨s, m, rfl⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff] at b
  simp only [act, Function.comp_def, Prod.map, b]
  refine On.congr (o ..) (H.cases (fun s m => by simp [a s (by simpa using sub m)]) fun ⟨s, t, k⟩ m => ?_)
  obtain ⟨c, z⟩ := Set.mem_iUnion.1 k
  obtain ⟨i, e⟩ : (s, c) ∈ Set.range u := by_contra fun n => Set.disjoint_left.1 (off _ n) m ⟨t, z, H.place_mem (fun _ => s) z⟩
  simpa [e] using b i

variable [Tensor k] [Complete k] [IsRich k] [Countable I] {𝒰 : Ultrafilter I} [GaussianFoundations.Unbounded (𝒰 : Filter I)] {j : SitedFieldEmbedding k K}

theorem regular (r : R.Regular l w) : H.factors.Regular l (w ·.2) := ⟨fun _ => (r.nonempty _).image _, fun c => by
  simpa using! (r.has c.2).map (.move K (H.place fun _ => c.1))⟩

theorem exists_idem [Complete K] (X : (FieldUltrapower 𝒰 K).Sub Unit) : ∃ a : Op (FieldUltrapower 𝒰 K), a * a = a ∧ a.range = X :=
  let ⟨_, _, c⟩ := (IsRich.out (k := FieldUltrapower 𝒰 K)).exists_isCompl (X := X) (le_baseConstantPart trivial); (Op.exists_proj c).imp fun _ h => ⟨h.1, h.2.1⟩

set_option maxHeartbeats 800000 in
def orders (M : Model j 𝒰 H.factors (w ·.2) H.ord) (r : R.Regular (𝒰 : Filter I) w) : Orders (FieldUltrapower 𝒰 K) M.N :=
  have late {T P x} (h : H.factors.Test (𝒰 : Filter I) (w ·.2) T P x) g π := (H.test_act g π h).lately (H.regular r)
  { κ := M.act
    test S := {F | ∃ T P x, H.factors.Test (𝒰 : Filter I) (w ·.2) T P x ∧ T ⊆ H.base ⁻¹' S ∧ F = fun g π => M.Ψ (H.act g π P)}
    mono _ _ l _ := fun ⟨T, P, x, h, s, e⟩ => ⟨T, P, x, h, s.trans (Set.preimage_mono l), e⟩
    copy g _ := fun ⟨_, _, _, h, s, e⟩ => ⟨_, _, _, H.test_act g g h,
      Set.image_subset_iff.2 fun t m => ⟨_, s m, H.cases (p := fun t => g (H.base t) = H.base (H.both g g t)) (by simp) (by simp) t⟩, by simp only [e, act_act]⟩
    fixed f _ := fun ⟨_, _, _, h, s, e⟩ => (H.act_congr h r s).elim fun _ k => e ▸ funext fun π => congrArg M.Ψ (k.2 _ 1 π π f (by simp))
    finite := fun ⟨_, _, _, h, s, e⟩ => (H.act_congr h r s).imp fun _ k => ⟨k.1, e ▸ fun g _ _ f => congrArg M.Ψ (k.2 g g _ _ (by simp) f)⟩
    top S := have h : H.factors.Test (𝒰 : Filter I) (w ·.2) ∅ (fun _ _ => ⊤) 1 := Factors.test_const (by simp) (by simp) (by simp) fun _ => Class.top _
      ⟨_, _, _, h, by simp, funext₂ fun g π => (eq_of_le_of_rk_le le_top (by simp [M.rk_eq (late h g π)])).symm⟩
    stable := by
      rintro S _ a ⟨T, P, x, h, s, rfl⟩ o π
      refine stable_iff.2 (M.image_le (late h ..) (late h ..) fun d => stable_iff.1 fun _ => Op.apply_mem (On.indep
        (on_ultralimit (.of_forall ((H.test_act 1 π h).lies · d))) (by simpa [moveOp] using SteinbergRankThree.Bundles.DeFinettiTheory.on_move_image H.ord o) ?_))
      refine Set.disjoint_right.2 fun _ ⟨t, n, e⟩ ⟨t', m, d⟩ => n ?_
      simpa [(H.both 1 π).injective (d.trans (e.symm.trans (H.both_ord 1 π t).symm))] using s m
    rk_eq := fun ⟨_, _, _, h, _, e⟩ π => e ▸ (M.rk_eq (late h ..)).trans (M.rk_eq (late h ..)).symm
    apart d := by
      rintro _ ⟨_, P, _, h, s, rfl⟩ _ ⟨_, Q, _, k, t, rfl⟩
      obtain ⟨a, b⟩ := h.apart k (H.regular r) ((d.preimage _).mono s t)
      have i g π : H.act g π (P ⊓ Q) = H.act g π P ⊓ H.act g π Q := funext₂ fun _ _ => Hom.map_inf ..
      have u g π : H.act g π (P ⊔ Q) = H.act g π P ⊔ H.act g π Q := funext₂ fun _ _ => Hom.map_sup ..
      have e g π := M.pair (late h g π) (late k g π) (i g π ▸ late a g π)
      simp only [← i, ← u] at e
      exact ⟨⟨_, _, _, a, Set.union_subset_union s t, funext₂ fun _ _ => (e ..).1.symm⟩, ⟨_, _, _, b, Set.union_subset_union s t, funext₂ fun _ _ => (e ..).2.symm⟩,
        by simp only [← (e ..).1, M.rk_eq (late a ..), M.rk_eq (late h ..), M.rk_eq (late k ..)]⟩
    inner g S c f := by
      choose θ ok e using fun s : Finset {A : Set (Op (FieldUltrapower 𝒰 K)) // A.Countable} => H.exists_swap g c f (s.countable_toSet.biUnion fun A _ => A.2)
      have ev {A : Set _} (a : A.Countable) : ∀ᶠ θ in atTop.map θ, IsUnit θ ∧ ∀ x ∈ A, moveOp H.ord θ * x = H.both g 1 • x * moveOp H.ord θ :=
        eventually_map.2 ((eventually_ge_atTop {⟨A, a⟩}).mono fun s l => ⟨(ok s).1, fun x m => e s x (Set.mem_biUnion (x := ⟨A, a⟩) (l (by simp)) m)⟩)
      refine ⟨atTop.map θ, frequently_map.2 (.of_forall ok), fun a => (ev (Set.countable_singleton (moveOp H.ord a))).mono fun θ h =>
        SteinbergRankThree.Bundles.DeFinettiTheory.map_injective (TestsBoundedBy.move H.ord) (show moveOp _ _ = moveOp _ _ by simpa only [map_mul, both_moveOp] using h.2 _ rfl), ?_⟩
      rintro _ _ ⟨_, P, _, h, -, rfl⟩
      choose a _ range using fun X : I → K.Sub Unit => exists_idem (ulim 𝒰 X)
      refine (ev (h.countable_range.image a)).mono fun θ ⟨u, e⟩ π => eq_of_le_of_rk_le (M.image_le (late h ..) (late h ..) fun d => ?_)
        (by simp only [rk_image_unit (u.map M.act), M.rk_eq (late h ..), le_rfl])
      have v (g : Perm Site) X : ulim 𝒰 (fun i => perm g (X i)) = (toMap (g • a X)).image ⊤ := by
        rw [ultralimit_perm, ← range]; exact .trans (by simp [Op.range]) (range_toMap _).symm
      have := congr(H.both 1 π • $(e _ ⟨_, ⟨d ∘ Prod.map (Prod.map π id) id, rfl⟩, rfl⟩))
      simp only [smul_mul', both_moveOp, one_smul, smul_smul, both_mul, one_mul, mul_one] at this
      simp only [act, v, ← image_mul]
      exact (congrArg (fun r => (toMap r).image ⊤) this).trans_le (image_mul .. ▸ Lin.Map.image_mono _ le_top) }

end Hidden

variable [Tensor K] [ValuedField K] [Tensor k] [Complete k] [IsRich k] [Countable I] (j : SitedFieldEmbedding k K) (𝒰 : Ultrafilter I) [GaussianFoundations.Unbounded (𝒰 : Filter I)]
  (R : Factors n K κ) (w : κ → ℝ)

structure Lift where
  F : Lin
  [tensor : Tensor F]
  [complete : Complete F]
  [rich : IsRich F]
  emb : SitedFieldEmbedding (FieldUltrapower 𝒰 K) F
  absolute : Absolute (emb.comp ((udiag 𝒰 K).comp j))
  Φ : (I → Family K κ) → F.Sub Unit
  rk_eq {S : Set Site} {P : I → Family K κ} {x : ℝ} : R.Test (𝒰 : Filter I) w S P x → rk (Φ P) = x
  lies {S : Set Site} {P : I → Family K κ} {x : ℝ} : R.Test (𝒰 : Filter I) w S P x → On S (Φ P)
  pair {S T U V : Set Site} {P Q : I → Family K κ} {x y z t : ℝ} : R.Test (𝒰 : Filter I) w S P x → R.Test (𝒰 : Filter I) w T Q y → R.Test (𝒰 : Filter I) w U (P ⊓ Q) z → R.Test (𝒰 : Filter I) w V (P ⊔ Q) t →
    Φ (P ⊓ Q) = Φ P ⊓ Φ Q ∧ Φ (P ⊔ Q) = Φ P ⊔ Φ Q
  const {X : I → K.Sub Unit} : (∀ i, On (⋃ c, (R.get c).sites)ᶜ (X i)) → Φ (fun i _ => X i) = emb (ulim 𝒰 X)

attribute [instance] Lift.tensor Lift.complete Lift.rich

variable {j 𝒰 R w}

set_option maxHeartbeats 600000 in
theorem nonempty_lift [Countable κ] (flat : ValuedFlat j ⊤) (triv : IsTrivialValuationOn j) (r : R.Regular (𝒰 : Filter I) w) (pos : ∀ c, 0 < w c) : Nonempty (Lift j 𝒰 R w) := by
  obtain ⟨H⟩ := Hidden.nonempty (Set.countable_iUnion fun c => (R.get c).countable)
  obtain ⟨M⟩ := nonempty_model flat triv (H.regular r) (fun _ => pos _) H.off
  have late {T P x} (h : H.factors.Test (𝒰 : Filter I) (w ·.2) T P x) π := (H.test_act 1 π h).lately (H.regular r)
  obtain ⟨F, _, _, _, e, Φ, abs, spec⟩ := (H.orders M r).exists_field (rat_of_emb j R.rat.some).some ((udiag 𝒰 K).comp j) <|
    M.solvesCountableSystemsLimit.map (.id _) (fun _ _ => id) fun T _ _ h => ⟨h.1, by
      rintro _ ⟨_, _, _, k, s, rfl⟩ π
      refine h.2 _ _ (late k π) fun i d => On.mono ((H.test_act 1 π k).lies i d) fun _ ⟨t', m, d⟩ ⟨t, n, e⟩ => s m ?_
      simpa [(H.both 1 π).injective (d.trans (e.symm.trans (H.both_ord 1 π t).symm))]⟩
  choose key mem using r.nonempty
  choose owner owns using fun s : ⋃ c, (R.get c).sites => Set.mem_iUnion.1 s.2
  let u := H.place (key <| owner ·)
  let up (P : I → Family K κ) (i) := (P i).move u fun c => (key c, c)
  have place {s c} (m : s ∈ (R.get c).sites) : u s = H.place (fun _ => key c) s := by
    rw [H.place_mem _ m, H.place_mem _ m, R.disjoint.eq (Set.not_disjoint_iff.2 ⟨s, owns ⟨s, _⟩, m⟩)]
  have ord {s} (m : s ∉ ⋃ c, (R.get c).sites) : u s = H.ord s := dite_eq_right m
  have test {S P x} (h : R.Test (𝒰 : Filter I) w S P x) : H.factors.Test (𝒰 : Filter I) (w ·.2) (u '' S) (up P) x := by
    refine h.move u (fun _ _ => congrArg Prod.snd) (fun _ => rfl) (fun c => ((R.get c).move_move (e := u) (f := .refl _) fun _ => place).symm.trans
      ((R.get c).move_move (g := u) fun _ _ => rfl)) fun ⟨s, c⟩ z => Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', m, e⟩
    by_cases k : t ∈ ⋃ c, (R.get c).sites; swap; exact H.off (s, c) ⟨t', m, e⟩ ⟨t, (ord k).symm⟩
    obtain rfl : t' = t := by simp [u, H.place_mem _ m, H.place_apply _ k] at e; exact e.2
    rw [place m] at e; exact z ⟨c, by simpa [H.place_mem _ m] using e.symm⟩
  have mem {S P x} (h : R.Test (𝒰 : Filter I) w S P x) : (fun g π => M.Ψ (H.act g π (up P))) ∈ (H.orders M r).test S :=
    ⟨_, _, _, test h, Set.image_subset_iff.2 fun s m => by
      by_cases k : s ∈ ⋃ c, (R.get c).sites
      exacts [by simpa [u, H.place_apply _ k] using h.subset m (owns ⟨s, k⟩) (mem _), by simpa [ord k]], rfl⟩
  refine ⟨F, e, abs, fun P => Φ fun π => M.Ψ (H.act 1 π (up P)), fun h => (spec _ h.countable _ (mem h)).1.trans (M.rk_eq (late (test h) 1)),
    fun h => ⟨_, le_rfl, h.countable, fun g f => ((spec _ h.countable _ (mem h)).2.1 g).symm.trans (congrArg Φ (funext fun π => ?_))⟩,
    fun {S T U V P Q x y z t} h k l m => ?_, fun {X} o => ?_⟩
  · obtain ⟨A, s, e⟩ := (H.orders M r).finite (mem h)
    exact (e g (π * g) π fun t m => congrArg π (f t (s m))).trans (congrFun ((H.orders M r).fixed f _ (mem h)) π)
  · have i g π : H.act g π (up (P ⊓ Q)) = H.act g π (up P) ⊓ H.act g π (up Q) := funext₂ fun _ _ => by simp [Hidden.act, up, Family.move]
    have s g π : H.act g π (up (P ⊔ Q)) = H.act g π (up P) ⊔ H.act g π (up Q) := funext₂ fun _ _ => by simp [Hidden.act, up, Family.move]
    have late {S P x} (h : R.Test (𝒰 : Filter I) w S P x) g π := (H.test_act g π (test h)).lately (H.regular r)
    have e g π := M.pair (late h g π) (late k g π) (i g π ▸ late l g π)
    have big {W P x} (h : R.Test (𝒰 : Filter I) w W P x) (l : W ⊆ S ∪ T ∪ U ∪ V) := (H.orders M r).mono l (mem h)
    have a := big l (le_sup_right.trans le_sup_left); have b := big m le_sup_right
    simp only [i, s, e] at a b ⊢
    exact (spec _ (((h.countable.union k.countable).union l.countable).union m.countable) _ (big h fun _ m => .inl (.inl (.inl m)))).2.2.2 _ (big k fun _ m => .inl (.inl (.inr m))) a b
  choose S l c o using fun i => On.exists_countable (o i)
  have h : R.Test (𝒰 : Filter I) w (⋃ i, S i) (fun i _ => X i) _ := Factors.test_const (tendsto_rk_ultralimit 𝒰 X) (Set.countable_iUnion c)
    (fun c => (Set.subset_compl_iff_disjoint_right.1 (Set.iUnion_subset l)).mono_right (Set.subset_iUnion (R.get · |>.sites) c)) fun i => On.mono (o i) (Set.subset_iUnion ..)
  obtain ⟨a, i, range⟩ := Hidden.exists_idem (ulim 𝒰 X)
  refine range ▸ (spec _ h.countable _ (mem h)).2.2.1 a i fun π => .symm (eq_of_le_of_rk_le ?_ ?_)
  · have top := (Factors.test_const (R := H.factors) (l := (𝒰 : Filter I)) (w := (w ·.2)) (S := ∅) (X := fun _ => ⊤) (x := 1) (by simp) (by simp) (by simp) fun _ => Class.top _).lately (H.regular r)
    refine le_of_eq_of_le (congrArg _ (eq_of_le_of_rk_le le_top ((rk_le_one _).trans (M.rk_eq top).ge)).symm) (M.image_le (a := a) top (late (test h) π) fun d => ?_)
    obtain ⟨g, q⟩ := Site.exists_extend h.countable H.ord.injective.injOn
    have v i : H.act 1 π (up fun i _ => X i) i d = perm g (X i) := ((TestsBoundedBy.move_eq (e := (H.both 1 π).toEmbedding) (on_univ _) fun _ _ => rfl).symm.trans
      (move_move (h.lies i 0) fun s m => by simp [ord (Set.iUnion_subset l m)])).trans (TestsBoundedBy.move_eq (h.lies i 0) q)
    simp only [v, ultralimit_perm, ultralimit_top₂]
    rw [← TestsBoundedBy.move_eq (on_ultralimit (.of_forall (h.lies · 0))) q, ← range]; exact (range_toMap _).trans_le (by simp [moveOp, Op.range])
  exact (M.rk_eq (late (test h) π)).trans_le (range ▸ ((congrArg rk (range_toMap _)).trans (RamanujanBound.norm_action M.act a)).ge)

end SteinbergForms.Lifting.Field
