import Gln.GaussianModel.Ramanujan.HodgeSign.StringDatum
import Gln.GaussianModel.Ramanujan.Cycles.Product.ExternalProduct

namespace RamanujanBound.Sign

open Function Variety Covering Test TensorProduct

variable {k : Type} [Field k] {X Y W X' Y' W' : Variety k} {Γ Γ' M M' N : Type} [Group Γ] [Group Γ'] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N] [Module ℂ N] {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ' M'}
  {τ : Representation ℂ (Γ × Γ') N}

theorem prod_deg (g : W.G) (g' : W'.G) : (W.fst W').deg g + (W.snd W').deg g' = (g, g') := Prod.ext (add_zero g) (zero_add g')

theorem mem_cone_prod {x : (W.prod W').Point} {g g'} (h : g ∈ ((W.fst W').pt x).cone) (h' : g' ∈ ((W.snd W').pt x).cone) :
    (g, g') ∈ x.cone := prod_deg g g' ▸ add_mem (Map.mem_cone _ h) (Map.mem_cone _ h')

theorem generated_prod {g g'} (h : W.Generated g) (h' : W'.Generated g') : (W.prod W').Generated (g, g') := fun _ => mem_cone_prod (h _) (h' _)

theorem AmpleAt.prod {x : (W.prod W').Point} {g g'} (h : AmpleAt g ((W.fst W').pt x)) (h' : AmpleAt g' ((W.snd W').pt x)) (free : W.Generated g)
    (free' : W'.Generated g') : AmpleAt (W := W.prod W') (g, g') x := fun a =>
  have ⟨m, hm⟩ := h a.1
  have ⟨n, hn⟩ := h' a.2
  ⟨m + n, mem_cone_prod (g := a.1 + (m + n) • g) (g' := a.2 + (m + n) • g') (by convert add_mem hm (nsmul_mem (free _) n) using 1; module)
    (by convert add_mem hn (nsmul_mem (free' _) m) using 1; module)⟩

instance [IsAlgClosed k] [IsDomain W.A] [IsDomain W'.A] : IsDomain (W.prod W').A := Dim.isDomain_tensor k W.A W'.A

theorem tmul_notMem {I : Ideal W.A} {I' : Ideal W'.A} [IsAlgClosed k] [I.IsPrime] [I'.IsPrime] :
    (∀ a ∉ I, (W.fst W').ring a ∉ I.map (W.fst W').ring ⊔ I'.map (W.snd W').ring) ∧
      ∀ a ∉ I', (W.snd W').ring a ∉ I.map (W.fst W').ring ⊔ I'.map (W.snd W').ring := by
  let φ : (W.prod W').A →ₐ[k] _ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I')
  have l a : φ ((W.fst W').ring a) = 0 ↔ a ∈ I := (map_eq_zero_iff _
    (Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k (W'.A ⧸ I')).injective)).trans Ideal.Quotient.eq_zero_iff_mem
  have r a : φ ((W.snd W').ring a) = 0 ↔ a ∈ I' := (map_eq_zero_iff _
    (Algebra.TensorProduct.includeRight_injective (algebraMap k (W.A ⧸ I)).injective)).trans Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (W.fst W').ring ⊔ I'.map (W.snd W').ring ≤ RingHom.ker φ :=
    sup_le (Ideal.map_le_iff_le_comap.2 fun a => (l a).2) (Ideal.map_le_iff_le_comap.2 fun a => (r a).2)
  exact ⟨fun a n m => n ((l a).1 (le m)), fun a n m => n ((r a).1 (le m))⟩

noncomputable abbrev both (B : W.Params) (B' : W'.Params) : (W.prod W').Params := (B.comap (W.fst W')).sum (B'.comap (W.snd W'))

variable {C : W.Covering Γ} {C' : W'.Covering Γ'} {D : Y.Covering Γ} {D' : Y'.Covering Γ'}

theorem prod_fst (f : D.Hom C) (f' : D'.Hom C') [f.Linear] [f'.Linear] (a) : (f.prod f').ring ((W.fst W').ring a) = (Y.fst Y').ring (f.ring a) :=
  (Hom.prod_ring_tmul f f' a 1).trans (by rw [map_one]; rfl)

theorem prod_snd (f : D.Hom C) (f' : D'.Hom C') [f.Linear] [f'.Linear] (a) : (f.prod f').ring ((W.snd W').ring a) = (Y.snd Y').ring (f'.ring a) :=
  (Hom.prod_ring_tmul f f' 1 a).trans (by rw [map_one]; rfl)

theorem immersion_prod {f : D.Hom C} {f' : D'.Hom C'} [f.Linear] [f'.Linear] : f.Immersion → f'.Immersion → (f.prod f').Immersion := by
  rintro ⟨e, d, h⟩ ⟨e', d', h'⟩
  refine ⟨e.prodMap e', fun g => (Hom.prod_deg f f' _).trans (Prod.ext (d _) (d' _)), fun g => ?_⟩
  refine (Submodule.map₂_le (r := ((W.prod W').deg (e g.1, e' g.2)).map (f.prod f').alg.toLinearMap)).2 fun b hb b' hb' => ?_
  obtain ⟨a, m, rfl⟩ := h _ b hb
  obtain ⟨a', m', rfl⟩ := h' _ b' hb'
  exact ⟨a ⊗ₜ a', Submodule.apply_mem_map₂ _ m m', Hom.prod_ring_tmul f f' a a'⟩

variable [W.Projective] [W'.Projective] [Y.Projective] [Y'.Projective]

theorem map_theta (B : X.Params) (f : Map W X) (f' : Map W' X) (φ : C.Test ρ → C'.Test ρ')
    (h : ∀ g t, φ (chern (f.deg g) t) = chern (f'.deg g) (φ t)) (t) : φ ((B.comap f).theta t) = (B.comap f').theta (φ t) := by
  simp only [Params.theta, Params.forms_comap]
  induction B.forms with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, Map.form_deg, h, ih]

variable (β : External ρ ρ' τ) {B : W.Params} {B' : W'.Params} {A : W.G} {A' : W'.G} {ξ : C.Test ρ} {ξ' : C'.Test ρ'}

theorem theta_box (t : C.Test ρ) (t' : C'.Test ρ') : (both B B').theta (β.box t t') = β.box (B.theta t) (B'.theta t') := by
  rw [Params.theta_sum, ← map_theta B' (.id W') (W.snd W') (β.box t) fun g t' => ((β.chern_box t t' 0 g).trans (by simp)).symm,
    ← map_theta B (.id W) (W.fst W') (β.box · ((B'.comap (.id W')).theta t')) fun g t => ((β.chern_box t _ g 0).trans (by simp)).symm]
  rfl

theorem theta_box_comap (f : D.Hom C) (f' : D'.Hom C') [f.Linear] [f'.Linear] (t : D.Test ρ) (t' : D'.Test ρ') :
    ((both B B').comap (f.prod f').toMap).theta (β.box t t') = β.box ((B.comap f.toMap).theta t) ((B'.comap f'.toMap).theta t') := by
  rw [← theta_box]
  simp only [Params.theta, Params.forms, List.map_map]
  congr 3
  ext (v | v) : 1 <;> exact congrArg chern ((Hom.prod_deg f f' _).trans (Prod.ext (by first | rfl | exact map_zero _) (by first | rfl | exact map_zero _)))

variable [C.Smooth] [C'.Smooth]

theorem Carries.left {y θ} (h : Carries B A ξ y θ) (prim : B'.theta (chern A' ξ') = 0) :
    Carries (both B B') (A, A') (β.box ξ ξ') ((W.fst W').form y) (β.box θ ξ') := by
  obtain ⟨Y, _, D, _, f, δ, div, ker, rfl, e⟩ := h
  have := div.toOnto
  refine ⟨Y.prod W', inferInstance, D.prod C', inferInstance, f.prod (.id C'), β.box δ ξ', div.prod_id, ?_, β.gysin_box_left f ξ' y.deg δ, ?_⟩
  · rw [Hom.ker_prod, ker, show RingHom.ker (Hom.id C').ring = ⊥ from rfl, Ideal.map_bot, sup_bot_eq, Ideal.map_span, Set.image_singleton]; rfl
  · rw [Hom.prod_deg, β.chern_box, β.pull_box, map_add, Hom.pull_id]
    simp only [theta_box_comap, e]
    rw [show (B'.comap (Hom.id C').toMap).theta (chern ((Hom.id C').deg A') ξ') = 0 from prim]; simp

theorem Carries.right {y θ} (h : Carries B' A' ξ' y θ) (prim : B.theta (chern A ξ) = 0) :
    Carries (both B B') (A, A') (β.box ξ ξ') ((W.snd W').form y) (β.box ξ θ) := by
  obtain ⟨Y, _, D, _, f, δ, div, ker, rfl, e⟩ := h
  have := div.toOnto
  refine ⟨W.prod Y, inferInstance, C.prod D, inferInstance, (Hom.id C).prod f, β.box ξ δ, div.id_prod, ?_, β.gysin_box_right f ξ y.deg δ, ?_⟩
  · rw [Hom.ker_prod, ker, show RingHom.ker (Hom.id C).ring = ⊥ from rfl, Ideal.map_bot, bot_sup_eq, Ideal.map_span, Set.image_singleton]; rfl
  · rw [Hom.prod_deg, β.chern_box, β.pull_box, map_add, Hom.pull_id]
    simp only [theta_box_comap, e]
    rw [show (B.comap (Hom.id C).toMap).theta (chern ((Hom.id C).deg A) ξ) = 0 from prim]; simp

variable [IsGround k]

theorem Probe.prod {g g'} (h : Probe B A ξ g) (h' : Probe B' A' ξ' g') (free : W.Generated A) (free' : W'.Generated A') :
    Probe (both B B') (A, A') (β.box ξ ξ') (β.map g g') := by
  obtain ⟨Y, _, _, _, E, _, ι, _, imm, all, eqn, dim, ample, value⟩ := h
  obtain ⟨Y', _, _, _, E', _, ι', _, imm', all', eqn', dim', ample', value'⟩ := h'
  have z y : y ∈ (E.prod E').Z := mem_prod_Z.2 ⟨all _, all' _⟩
  refine ⟨Y.prod Y', inferInstance, inferInstance, inferInstance, E.prod E', inferInstance, ι.prod ι', inferInstance, immersion_prod imm imm', z,
    Sum.rec (fun v => (prod_fst ι ι' _).trans (by rw [eqn, map_zero])) fun v => (prod_snd ι ι' _).trans (by rw [eqn', map_zero]), ?_,
    fun y => .prod (Hom.fst_pt_prod ι ι' y ▸ ample _) (Hom.snd_pt_prod ι ι' y ▸ ample' _) free free', ?_⟩
  · have := Nonempty.intro (ι.pt Y.generic)
    have := Nonempty.intro (ι'.pt Y'.generic)
    rw [dim_prod, dim_prod, show Fintype.card (both B B').τ = _ from Fintype.card_sum]
    exact le_trans (le_of_eq (by ring)) (add_le_add dim dim')
  · rw [β.pull_box, value, value', ← β.box_point (z _), Map.pt_generic _ fun y => (exists_pt_prod _ _ y Y'.generic).imp fun _ => And.left,
      Map.pt_generic _ fun y => (exists_pt_prod _ _ Y.generic y).imp fun _ => And.right]

noncomputable def Datum.prod [IsDomain X.A] [IsDomain X'.A] {C : X.Covering Γ} {C' : X'.Covering Γ'} {l l' g g'} (S : Datum C ρ l g)
    (S' : Datum C' ρ' l' g') : Datum (C.prod C') τ (l + l') (β.map g g') where
  W := S.W.prod S'.W
  C := S.C.prod S'.C
  f := S.f.prod S'.f
  B := both S.B S'.B
  free := by convert S.free.prod S'.free; exact AlgHom.coe_ringHom_injective (Hom.prod_ring S.f S'.f)
  J := S.J ⊕ S'.J
  y := Sum.elim (fun j => (S.W.fst S'.W).form (S.y j)) fun j => (S.W.snd S'.W).form (S'.y j)
  notMem := by
    have := S.free.isPrime
    have := S'.free.isPrime
    rw [Params.ideal_sum, Params.ideal_comap, Params.ideal_comap]
    exact Sum.rec (fun j => tmul_notMem.1 _ (S.notMem j)) fun j => tmul_notMem.2 _ (S'.notMem j)
  A := (S.A, S'.A)
  sum_deg := by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Map.form_deg, ← map_sum, S.sum_deg, S'.sum_deg, prod_deg]
  generated := generated_prod S.generated S'.generated
  ξ := β.box S.ξ S'.ξ
  primitive := by simp [β.chern_box, theta_box, S.primitive, S'.primitive]
  θ := Sum.elim (fun j => β.box (S.θ j) S'.ξ) fun j => β.box S.ξ (S'.θ j)
  carries := Sum.rec (fun j => (S.carries j).left β S'.primitive) fun j => (S'.carries j).right β S.primitive
  sum := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_sum, ← LinearMap.sum_apply, map_add, theta_box, S.sum, S'.sum, map_smul,
      LinearMap.smul_apply, add_smul]
  probe := S.probe.prod β S'.probe S.generated S'.generated

end RamanujanBound.Sign
