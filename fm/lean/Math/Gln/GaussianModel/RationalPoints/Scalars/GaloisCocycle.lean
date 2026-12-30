import Gln.GaussianModel.RationalPoints.Scalars.Field
import Gln.GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Points.Cocycle
open Lin.Sub Lin.Map Galois Module
variable {k E : Type} [Field k] [Field E] [Algebra k E] {L : Lin}

section
variable [Ranked L] {T : Type} [Finite T] [MeasurableSpace T] [DiscreteMeasurableSpace T] (u : Label L T)

theorem label_induction {p : L.Sub Unit → Prop} (bot : p ⊥) (sup : ∀ {X Y}, p X → p Y → p (X ⊔ Y)) {V} (h : ∀ t ∈ V, p (u {t})) : p (u V) := by
  induction V, V.toFinite using Set.Finite.induction_on with
  | empty => simpa
  | insert _ _ ih => rw [Set.insert_eq, u.union .of_discrete .of_discrete]; exact sup (h _ (.inl rfl)) (ih fun t m => h t (.inr m))

theorem label_le {V X} (h : ∀ t ∈ V, u {t} ≤ X) : u V ≤ X := label_induction u (p := (· ≤ X)) bot_le sup_le h

theorem label_ext {f g : L.Map Unit Unit} (h : ∀ t, ∀ x ∈ u {t}, f x = g x) : f = g := Lin.Map.ext fun x => by
  simpa [sub_eq_zero] using label_le u (V := .univ) (X := (f - g).ker) (fun t _ x m => by simp [h t x m]) (x := x) (by simp)

theorem mem_map_single {U : Type} [MeasurableSpace U] [DiscreteMeasurableSpace U] {f : T → U} {m t x} (h : x ∈ u {t}) : x ∈ u.map f m {f t} := by
  rw [u.map_apply .of_discrete]; exact u.mono .of_discrete (by simp) h

theorem exists_cases (P : Class L) (m : u.In P) (f : T → L.Map Unit Unit) (h : ∀ t, P.HasMap (f t)) : ∃ s, P.HasMap s ∧ ∀ t, u {t} ≤ (s - f t).ker := by
  have := Fintype.ofFinite T
  have proj t : ∃ π : L.Map Unit Unit, P.HasMap π ∧ ∀ x y, π x = y ↔ y ∈ u {t} ∧ x - y ∈ u {t}ᶜ := by
    have c := u.isCompl (V := {t}) .of_discrete
    refine ⟨.ofGraph ((u {t}).comap .snd ⊓ (u {t}ᶜ).comap (.fst - .snd)) (top_unique fun x _ => ?_) (le_bot_iff.1 fun x z => ?_), ?_, fun x y => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := x)))
      exact mem_map_fst.2 ⟨a, by simp [Lin.Sub.Rel, ha, hb, Pi.sub_def]⟩
    · exact c.inf_eq_bot.le (by simpa [← Pi.zero_def] using z)
    · rw [Class.HasMap, graph_ofGraph]; exact P.inf (P.comap (m _)) (P.comap (m _))
    · rw [← rel_graph, graph_ofGraph]; simp [Lin.Sub.Rel]
  choose π p e using proj
  refine ⟨∑ t, f t * π t, .sum fun t _ => (h t).comp (p t), fun t x z => ?_⟩
  rw [mem_preimage, Lin.Map.sub_apply, Lin.Map.sum_apply, Finset.sum_eq_single_of_mem t (by simp) fun s _ n => ?_]
  · simp [(e t x x).2 (by simpa)]
  · simp [(e s x 0).2 (by simpa using u.mono (V' := {s}ᶜ) .of_discrete (by simpa) z)]

end

variable [Module k L.M]

section
variable [Linear k L] [FiniteDimensional k E] (ρ ρ' : E →ₐ[k] L.Map Unit Unit) {x : Unit → L.M}

def agree : L.Sub Unit := inter fun i => (ρ (finBasis k E i) - ρ' (finBasis k E i)).ker

variable {ρ ρ'} in
theorem mem_agree : x ∈ agree ρ ρ' ↔ ∀ a, ρ a x = ρ' a x := by
  simp only [agree, mem_inter, mem_preimage, Lin.Map.sub_apply, mem_bot, sub_eq_zero]
  exact ⟨fun h a => by rw [← (finBasis k E).sum_repr a]; simp [-Basis.sum_repr, h], fun h _ => h _⟩

variable {ρ ρ'} in
theorem apply_mem_agree {f} (c : ∀ a, Commute (ρ a) f) (c' : ∀ a, Commute (ρ' a) f) (h : x ∈ agree ρ ρ') : f x ∈ agree ρ ρ' :=
  mem_agree.2 fun a => by rw [← mul_apply, c a, ← mul_apply, c' a, mul_apply, mem_agree.1 h, mul_apply]

variable [IsGalois k E]

def glue : L.Map Unit Unit := ∑ i, ρ (finBasis k E i) * ρ' ((finBasis k E).traceDual i)

private theorem expand (a : E) : a = ∑ i, Algebra.trace k E (a * finBasis k E i) • (finBasis k E).traceDual i := by
  simpa using ((finBasis k E).traceDual.sum_repr a).symm

theorem mul_glue (a : E) : ρ a * glue ρ ρ' = glue ρ ρ' * ρ' a := by
  have e (a : E) : a = ∑ i, Algebra.trace k E (a * (finBasis k E).traceDual i) • finBasis k E i := by
    have := (finBasis k E).traceDual.traceDual.sum_repr a
    simp only [Basis.traceDual_repr_apply] at this; simpa using this.symm
  simp only [glue, Finset.mul_sum, Finset.sum_mul, ← mul_assoc (ρ a), mul_assoc _ _ (ρ' a), ← map_mul]
  conv_lhs => enter [2, i]; rw [e (a * _)]
  conv_rhs => enter [2, i]; rw [expand (k := k) (_ * a)]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]; congr! 4; ring

theorem sum_glue : ∑ σ : Gal(E/k), glue (ρ.comp σ) ρ' = 1 := by
  simp only [glue, AlgHom.comp_apply]
  rw [Finset.sum_comm, ← _root_.map_one ρ', expand (k := k) (1 : E)]
  simp only [← Finset.sum_mul, ← map_sum ρ, AlgEquiv.coe_toAlgHom, ← trace_eq_sum_automorphisms]
  simp [Algebra.smul_def]

variable {ρ ρ'}

theorem commute_glue {f} (c : ∀ a, Commute f (ρ a)) (c' : ∀ a, Commute f (ρ' a)) : Commute f (glue ρ ρ') :=
  .sum_right _ _ _ fun _ _ => (c _).mul_right (c' _)

variable (c : ∀ a b, Commute (ρ a) (ρ' b))
include c

theorem glue_mem (σ : Gal(E/k)) (x) : glue (ρ.comp σ) ρ' x ∈ agree (ρ.comp σ) ρ' := mem_agree.2 fun a => by
  rw [← mul_apply, mul_glue, ← commute_glue (ρ := ρ.comp σ) (fun _ => (c _ a).symm) fun _ => (Commute.all ..).map ρ']; rfl

theorem glue_mem_agree {ρ₂ ρ₃ : E →ₐ[k] L.Map Unit Unit} (σ : Gal(E/k)) (h : x ∈ agree ρ₂ ρ₃)
    (c₂ : ∀ a b, Commute (ρ₂ a) (ρ b) ∧ Commute (ρ₂ a) (ρ' b)) (c₃ : ∀ a b, Commute (ρ₃ a) (ρ b) ∧ Commute (ρ₃ a) (ρ' b)) :
    glue (ρ.comp σ) ρ' x ∈ agree ρ₂ ρ₃ ⊓ agree (ρ.comp σ) ρ' :=
  ⟨apply_mem_agree (fun _ => commute_glue (fun _ => (c₂ ..).1) fun _ => (c₂ ..).2) (fun _ => commute_glue (fun _ => (c₃ ..).1) fun _ => (c₃ ..).2) h,
    glue_mem c σ x⟩

variable [Ranked L] [MeasurableSpace Gal(E/k)] [BorelSpace Gal(E/k)]

theorem exists_label : ∃ u : Label L Gal(E/k), ∀ σ : Gal(E/k), u {σ} = agree (ρ.comp σ) ρ' := by
  have s x : ∑ σ : Gal(E/k), glue (ρ.comp σ) ρ' x = x := by rw [← Lin.Map.sum_apply, sum_glue]; rfl
  have z {σ τ : Gal(E/k)} {x} (m : x ∈ agree (ρ.comp τ) ρ') (n : σ ≠ τ) : glue (ρ.comp σ) ρ' x = 0 := by
    obtain ⟨a, n⟩ := DFunLike.ne_iff.1 n
    obtain ⟨p, q⟩ := glue_mem_agree c σ m (fun _ _ => ⟨(Commute.all ..).map ρ, c ..⟩) fun _ _ => ⟨(c ..).symm, (Commute.all ..).map ρ'⟩
    refine (Lin.Map.isUnit_iff.1 ((sub_ne_zero.2 n).isUnit.map ρ)).1 ?_
    simpa [sub_eq_zero] using (mem_agree.1 q a).trans (mem_agree.1 p a).symm
  refine Label.exists_of_finite _ (top_unique fun x _ => mem_finsetSup.2 ⟨_, (glue_mem c · x), s x⟩) ?_
  have r := (tuple fun σ : Gal(E/k) => glue (ρ.comp σ) ρ').rk_image_eq ⊤ fun x y e => by
    rw [← s x, ← s y]; exact Finset.sum_congr rfl fun σ _ => funext fun i => congrFun e (σ, i)
  rw [← rk_pi]; convert r
  · refine le_antisymm (fun x m => mem_image.2 ⟨∑ τ : Gal(E/k), fun i => x (τ, i), mem_top, funext fun p => ?_⟩) (image_le_iff.2 fun x _ => by simp [glue_mem c])
    have e := s fun i => x (p.1, i)
    rw [Finset.sum_eq_single_of_mem p.1 (by simp) fun _ _ => z (mem_pi.1 m _)] at e
    simp only [tuple_apply]
    rw [map_sum, Finset.sum_eq_single_of_mem p.1 (by simp) fun _ _ n => z (mem_pi.1 m _) n.symm, e]
  · simp

theorem isMul [Complete L] {ρ'' : E →ₐ[k] L.Map Unit Unit} (c' : ∀ a b, Commute (ρ' a) (ρ'' b)) (c'' : ∀ a b, Commute (ρ a) (ρ'' b))
    {u v w : Label L Gal(E/k)} (hu : ∀ σ : Gal(E/k), u {σ} = agree (ρ.comp σ) ρ') (hv : ∀ σ : Gal(E/k), v {σ} = agree (ρ'.comp σ) ρ'')
    (hw : ∀ σ : Gal(E/k), w {σ} = agree (ρ.comp σ) ρ'') : u.IsMul v w := by
  have m : u.Commute v := fun _ => label_induction v (p := fun X => u.Inv X) u.Inv.bot u.Inv.sup fun τ _ => Label.inv_iff.2 fun V _ x h => by
    rw [← one_apply x, ← sum_glue ρ ρ', Lin.Map.sum_apply]
    refine sum_mem fun σ _ => ?_
    have m := glue_mem_agree c σ ((hv τ).le h) (fun _ _ => ⟨(c ..).symm, (Commute.all ..).map ρ'⟩) fun _ _ => ⟨(c'' ..).symm, (c' ..).symm⟩
    rw [← hu, ← hv] at m
    by_cases s : σ ∈ V
    · exact le_sup_left (α := L.Sub Unit) ⟨m.1, mem_pow.2 fun _ => u.mono .of_discrete (by simpa) m.2⟩
    · exact le_sup_right (α := L.Sub Unit) ⟨m.1, mem_pow.2 fun _ => u.mono .of_discrete (by simpa) m.2⟩
  obtain ⟨j, rfl, rfl⟩ := m.exists_joint
  have l V : j.map (fun p => p.1 * p.2) (by fun_prop) V ≤ w V := by
    rw [j.map_apply .of_discrete]
    refine label_le j fun p m x h => w.mono .of_discrete (Set.singleton_subset_iff.2 m) ((hw _).ge (mem_agree.2 fun a => ?_))
    exact (mem_agree.1 ((hu _).le (mem_map_single j h)) _).trans (mem_agree.1 ((hv _).le (mem_map_single j h)) a)
  exact ⟨j, rfl, rfl, Label.ext fun V v => eq_of_le_of_inf_le_of_le_sup (z := w Vᶜ) (l V) ((w.isCompl v).inf_eq_bot ▸ bot_le)
    (le_top.trans ((Label.isCompl _ v).codisjoint.mono_right (l _)).top_le)⟩

end

variable [World L] [Scalars k L] [FiniteDimensional k E]

variable (k E L) in
theorem exists_action : ∃ ρ : E →ₐ[k] L.Map Unit Unit, ∀ a, Neutral.HasMap (ρ a) := by
  have : Nonempty (Fin (finrank k E)) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨Φ, p, n⟩ := World.exists_packing (L := L) (Fin (finrank k E))
  let U : L.Map Unit _ := .ofGraph Φ.relSymm (top_unique fun y _ => mem_map_fst.2 ((p.packs.target y).imp fun _ => rel_relSymm.2))
    (le_bot_iff.1 fun x m => (p.packs.zero_iff (y := 0) (rel_relSymm.1 (by simpa [Lin.Sub.Rel] using m))).2 rfl)
  have u {x y} : U y = x ↔ Φ.Rel x y := by rw [← rel_graph, graph_ofGraph, rel_relSymm]
  have i {f g : L.Map Unit Unit} (h : ∀ x, U (f x) = U (g x)) : f = g := Lin.Map.ext fun x => (p.packs.eq_iff (u.1 rfl) (u.1 rfl)).1 (h x)
  have h a : ∃ f : L.Map Unit Unit, Neutral.HasMap f ∧ ∀ x, U (f x) = act (Algebra.leftMulMatrix (finBasis k E) a) (U x) := by
    generalize Algebra.leftMulMatrix (finBasis k E) a = A
    refine ⟨.ofGraph (Φ.relComp ((ofMatrix A).comp U).graph) (top_unique fun x _ => mem_map_fst.2 ?_) (le_bot_iff.1 fun x m => ?_), ?_, fun x => ?_⟩
    · exact ((p.packs.source _).2 (pow_le_scalarComap A _ ((p.packs.source _).1 ⟨x, u.1 rfl⟩))).imp fun _ h => rel_relComp.2 ⟨_, rel_graph.2 rfl, h⟩
    · rw [← relImage_bot] at m; exact (p.packs.zero_iff (show Φ.Rel 0 x by simpa using m)).1 rfl
    · rw [Class.HasMap, graph_ofGraph]
      exact Neutral.relComp n ((Neutral.hasMap_ofMatrix A).comp (by rw [Class.HasMap, graph_ofGraph]; exact Neutral.comap n))
    · generalize e : ofGraph (L := L) (ι := Unit) (κ := Unit) _ _ _ x = y
      rw [← rel_graph, graph_ofGraph] at e; simpa [u] using e
  choose f n e using h
  exact ⟨.mk' (.mk' ⟨⟨f, i (by simp [e])⟩, fun _ _ => i (by simp [e, act_mul])⟩ fun _ _ => i (by simp [e])) fun _ _ => i (by simp [e, RingHom.mk']), n⟩

variable (k E L) in
theorem exists_root [IsGalois k E] [MeasurableSpace Gal(E/k)] [BorelSpace Gal(E/k)]
    (solves : ∀ (c : Label L Gal(E/k)) S g, c.In Neutral → c.IsCocycle S g → ∃ u : Label L _, u.In Neutral ∧ u.Solves c S g)
    {p : Polynomial k} {α : E} (root : p.aeval α = 0) : ∃ s, p.eval₂ (ScalarField.of k L) s = 0 := by
  obtain ⟨ρ, n⟩ := exists_action k E L
  obtain ⟨S, s, o⟩ := exists_on_family fun i => (ρ (finBasis k E i)).graph
  replace o a : (On S).HasMap (ρ a) := by
    rw [← (finBasis k E).sum_repr a, map_sum]; exact .sum fun i _ => map_smul ρ _ _ ▸ Class.HasMap.smul (o i) _
  obtain ⟨g, d⟩ := Site.exists_disjoint s s
  let copy (g : Equiv.Perm Site) := ((perm g).onAlg k Unit).comp ρ
  have o' a : (On (g '' S)).HasMap (copy g a) := by simpa [copy, Class.HasMap] using On.image (o a) g
  have same {g h} (e : ∀ s ∈ S, g s = h s) : copy g = copy h := AlgHom.ext fun a => graph_injective (by simpa [copy] using On.congr (o a) e)
  have one : copy 1 = ρ := AlgHom.ext fun a => graph_injective ((Hom.map_graph _).symm.trans (perm_one _))
  have mul h a : (perm h).onMap (copy g a) = copy (h * g) a := graph_injective (by simpa [copy] using (perm_mul h g (ρ a).graph).symm)
  have co a b : Commute (ρ a) (copy g b) := commute_of_indep (On.indep (o a) (o' b) d)
  have co' h a b : Commute (copy h a) (copy (h * g) b) := mul h b ▸ (co a b).map ((perm h).onEnd Unit)
  obtain ⟨c, e⟩ := exists_label co
  have e' h (σ : Gal(E/k)) : c.image (perm h) {σ} = agree ((copy h).comp σ) (copy (h * g)) := by simp [e, agree, mul]; rfl
  have mem (P : Class L) (h : ∀ a, P.HasMap (ρ a)) (h' : ∀ a, P.HasMap (copy g a)) : c.In P := fun _ =>
    label_induction c (p := fun X => P X) P.bot P.sup fun σ _ => e σ ▸ P.inter fun _ => ((h _).sub (h' _)).preimage P.bot
  obtain ⟨u, nu, ou, w, rfl, w₂, w₁⟩ := solves c S g (mem _ n fun a => by simpa [copy, Class.HasMap] using (neutral_perm g).2 (n a))
    ⟨s, d, mem _ (fun a => On.inl (o a)) fun a => On.inr (o' a), fun h l m => by
      have a : copy h = copy g := same fun s h => (m s h).1
      have b : copy l = ρ := (same fun s h => (m s h).2.1).trans one
      have c : copy (h * g) = copy (l * g) := same fun s h => (m s h).2.2
      exact isMul co (a ▸ c ▸ co' h) (b ▸ co' l) e (a ▸ c ▸ e' h) (b ▸ e' l)⟩
  obtain ⟨f, m, l⟩ := exists_cases u (Neutral ⊓ On S) (fun V => ⟨nu V, ou V⟩) (fun τ => ρ (τ α)) fun _ => ⟨n _, o _⟩
  have f₁ {τ x} (h : x ∈ u {τ}) : f x = ρ (τ α) x := by simpa [sub_eq_zero] using l τ h
  have f₂ {τ x} (h : x ∈ u.image (perm g) {τ}) : (perm g).onMap f x = copy g (τ α) x := by simpa [sub_eq_zero, copy] using (perm g).mono (l τ) h
  have fixed : (perm g).onMap f = f := label_ext w fun p x h => by
    rw [f₁ (w₁ ▸ mem_map_single w h), f₂ (w₂ ▸ mem_map_single w h)]; exact (mem_agree.1 ((e _).le (mem_map_single w h)) _).symm
  obtain ⟨a, rfl⟩ := ScalarField.exists_toMap m.1 (On.of_copy (On.inr m.2) (by simp) d (by simp [fixed]))
  refine ⟨a, Subtype.ext (label_ext u (f := ScalarField.toMap _) (g := 0) fun τ x h => ?_)⟩
  have (p : Polynomial k) : p.eval₂ (ScalarField.of k L) a • x = ρ (τ (p.aeval α)) x := by
    induction p using Polynomial.induction_on with
    | C b => simp; rfl
    | add p q h h' => simp [add_smul, h, h']
    | monomial n b ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X, map_mul, map_mul τ, map_mul ρ, mul_apply, Polynomial.aeval_X, ← f₁ h,
        ScalarField.toMap_apply, map_ksmul, ← ih, mul_comm, mul_smul]
  simpa [root, ScalarField.toMap_apply] using this p

end GaussianFoundations.Points.Cocycle
